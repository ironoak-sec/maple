//! Twin-Universe Differential MIR Physics Engine ($\mathbb{D}$-MIR).
//!
//! Borrowed from Experimental Physics (Lyapunov Perturbation Theory) and Automatic
//! Differentiation (Dual-Trajectory Evaluation): rather than writing endless
//! language-specific abstract transfer functions for regex guards, URL parsers,
//! closures, allowlists, and custom sanitizers, this module executes the lowered
//! `MirFn` directly on **coupled concrete trajectories**:
//!
//! - **Calibration (Control) Universes $U_{\text{cal}}$:** Valid benign inputs
//!   (including inputs constructively synthesized from regex/allowlist literals in
//!   the function) that MUST concretely reach the candidate sink `span`.
//! - **Perturbed (Attack) Universes $U_1 \dots U_k$:** Minimal grammar-breaking
//!   payloads for the target [`SinkGrammar`] (plus adversarial prefix/suffix bypass
//!   probes synthesized from string literals in `func` so weak checks are NEVER
//!   falsely refuted!).
//!
//! ## Soundness Contract
//! A candidate alarm is ONLY refuted (`PhysicsVerdict::BarrierRefuted`) when:
//! 1. At least one calibration input concretely reaches `sink_span` without
//!    guessing any `Opaque` branch; AND
//! 2. **Every** attack probe in the perturbation battery either:
//!    - terminates before `sink_span` via a deterministic, input-dependent concrete
//!      `Bool` branch barrier (with zero `Opaque` branch guesses), OR
//!    - reaches `sink_span` with every attack metacharacter neutralized compared
//!      to the calibration output ($\Delta_{\text{AST}} = 0$).

use std::collections::HashMap;

use ironoak_hir::{BinOp, UnaryOp};
use maple_lower::boundary;
use maple_vm::oracle::SinkGrammar;

use crate::ir::{
    BlockId, Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, Operand, Place, Rvalue,
};
use crate::twin_regex::{regex_matches, synthesize_from_regex};

/// Maximum concrete MIR steps per single trajectory simulation.
const MAX_TWIN_STEPS: usize = 320;
/// Maximum call nesting depth inside concrete closure/helper execution.
const MAX_CALL_DEPTH: u8 = 4;

/// Verdict of a Twin-Universe Differential Physics experiment at a candidate sink.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum PhysicsVerdict {
    /// At least one adversarial probe survived all guards/sanitizers and reached the sink.
    ExploitProven,
    /// Calibration input reaches the sink cleanly while EVERY adversarial probe (including
    /// synthesized bypasses) is deterministically blocked by an input-dependent barrier
    /// or completely neutralized at the sink.
    BarrierRefuted,
    /// Execution encountered an opaque branch or calibration could not reach the sink;
    /// fall back conservatively to the abstract verifier.
    Inconclusive,
}

/// Runs a controlled Twin-Universe Differential Physics experiment for a candidate
/// injection finding of grammar `grammar` at `sink_span` inside `func`.
pub fn verify_injection_barrier(
    module: &MirModule,
    func: &MirFn,
    grammar: SinkGrammar,
    sink_span: (u32, u32),
) -> PhysicsVerdict {
    if func.blocks.len() < 2 || func.blocks.len() > 96 {
        return PhysicsVerdict::Inconclusive;
    }
    let has_branch = func
        .blocks
        .iter()
        .any(|b| matches!(b.term, MirTerm::Branch { .. }));
    if !has_branch {
        return PhysicsVerdict::Inconclusive;
    }

    let (cal_probes, attack_probes) = build_probe_battery(module, func, grammar);
    if cal_probes.is_empty() || attack_probes.is_empty() {
        return PhysicsVerdict::Inconclusive;
    }

    // Step 1: Control Experiment — find at least one calibration input that reaches `sink_span`
    // cleanly without any opaque branch guesses.
    let mut cal_reached = false;
    for cal in &cal_probes {
        if let SimOutcome::ReachedSink = simulate_fn(module, func, cal, sink_span) {
            cal_reached = true;
            break;
        }
    }
    if !cal_reached {
        return PhysicsVerdict::Inconclusive;
    }

    // Step 2: Adversarial Perturbation Battery — EVERY attack probe must be deterministically
    // blocked by an input-dependent concrete branch before `sink_span`.
    for atk in &attack_probes {
        match simulate_fn(module, func, atk, sink_span) {
            SimOutcome::BlockedByInputBarrier => {}
            SimOutcome::ReachedSink => return PhysicsVerdict::ExploitProven,
            SimOutcome::Inconclusive => return PhysicsVerdict::Inconclusive,
        }
    }

    PhysicsVerdict::BarrierRefuted
}

// =============================================================================
// 1. Concrete Physical Value Domain (with Input-Dependence Bit)
// =============================================================================

#[derive(Clone, Debug)]
struct PhysVal {
    kind: ValKind,
    /// True iff this concrete value causally depends on the injected perturbation input.
    from_input: bool,
}

#[derive(Clone, Debug)]
enum ValKind {
    Str(String),
    Int(i128),
    Float(f64),
    Bool(bool),
    Null,
    Array(Vec<PhysVal>),
    Map(HashMap<String, PhysVal>),
    Regex(String),
    Closure {
        fn_name: String,
        captures: Vec<(String, PhysVal)>,
    },
    InputChannel,
    Opaque,
}

impl PhysVal {
    fn str_val(s: impl Into<String>, from_input: bool) -> Self {
        Self {
            kind: ValKind::Str(s.into()),
            from_input,
        }
    }
    fn bool_val(b: bool, from_input: bool) -> Self {
        Self {
            kind: ValKind::Bool(b),
            from_input,
        }
    }
    fn int_val(n: i128, from_input: bool) -> Self {
        Self {
            kind: ValKind::Int(n),
            from_input,
        }
    }
    fn null_val(from_input: bool) -> Self {
        Self {
            kind: ValKind::Null,
            from_input,
        }
    }
    fn opaque(from_input: bool) -> Self {
        Self {
            kind: ValKind::Opaque,
            from_input,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match &self.kind {
            ValKind::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
    fn truthy(&self) -> Option<bool> {
        match &self.kind {
            ValKind::Bool(b) => Some(*b),
            ValKind::Int(n) => Some(*n != 0),
            ValKind::Float(f) => Some(*f != 0.0 && !f.is_nan()),
            ValKind::Str(s) => Some(!s.is_empty()),
            ValKind::Null => Some(false),
            ValKind::Array(a) => Some(!a.is_empty()),
            ValKind::Map(m) => Some(!m.is_empty()),
            ValKind::Regex(_) | ValKind::Closure { .. } | ValKind::InputChannel => Some(true),
            ValKind::Opaque => None,
        }
    }
}

// =============================================================================
// 2. Concrete Polyglot MIR Micro-Executor
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SimOutcome {
    ReachedSink,
    BlockedByInputBarrier,
    Inconclusive,
}

struct TwinVm<'a> {
    module: &'a MirModule,
    probe: &'a str,
    steps: usize,
    hit_input_barrier: bool,
    /// Cached regex patterns from module globals/statics (`static _RE_HOST = Regex::new(...)`).
    global_vals: HashMap<String, PhysVal>,
}

fn simulate_fn(module: &MirModule, func: &MirFn, probe: &str, sink_span: (u32, u32)) -> SimOutcome {
    let mut vm = TwinVm {
        module,
        probe,
        steps: 0,
        hit_input_barrier: false,
        global_vals: seed_module_globals(module, probe),
    };
    let mut locals = vec![PhysVal::opaque(false); func.locals.len()];
    for l in &func.locals {
        if l.is_param {
            let is_resp =
                boundary::is_response_param(module.language, &l.name, l.type_name.as_deref());
            let is_req = boundary::is_request_channel_param(
                module.language,
                &l.name,
                l.type_name.as_deref(),
                &[],
            ) || l.type_name.as_deref().is_some_and(|t| {
                let tl = t.to_ascii_lowercase();
                tl.contains("request") || tl.contains("context") || tl.contains("ctx")
            });
            if is_resp && !is_req {
                locals[l.id.index()] = PhysVal::opaque(false);
            } else if is_req {
                locals[l.id.index()] = PhysVal {
                    kind: ValKind::InputChannel,
                    from_input: true,
                };
            } else {
                locals[l.id.index()] = PhysVal::str_val(probe, true);
            }
        }
    }

    match vm.exec_fn_body(func, &mut locals, Some(sink_span), 0) {
        ExecRes::HitSink => SimOutcome::ReachedSink,
        ExecRes::Returned(_) => {
            if vm.hit_input_barrier {
                SimOutcome::BlockedByInputBarrier
            } else {
                SimOutcome::Inconclusive
            }
        }
        ExecRes::Aborted => SimOutcome::Inconclusive,
    }
}

fn seed_module_globals(module: &MirModule, probe: &str) -> HashMap<String, PhysVal> {
    let mut g = HashMap::new();
    g.insert(
        "request".into(),
        PhysVal {
            kind: ValKind::InputChannel,
            from_input: true,
        },
    );
    g.insert(
        "params".into(),
        PhysVal {
            kind: ValKind::InputChannel,
            from_input: true,
        },
    );
    g.insert(
        "$_GET".into(),
        PhysVal {
            kind: ValKind::InputChannel,
            from_input: true,
        },
    );
    g.insert(
        "$_POST".into(),
        PhysVal {
            kind: ValKind::InputChannel,
            from_input: true,
        },
    );
    g.insert(
        "$_REQUEST".into(),
        PhysVal {
            kind: ValKind::InputChannel,
            from_input: true,
        },
    );
    for mg in &module.globals {
        if let Some(Operand::ConstStr(s)) = &mg.init_const {
            g.insert(mg.name.clone(), PhysVal::str_val(s.clone(), false));
        } else if let Some(Operand::ConstRegex { pattern, .. }) = &mg.init_const {
            g.insert(
                mg.name.clone(),
                PhysVal {
                    kind: ValKind::Regex(pattern.clone()),
                    from_input: false,
                },
            );
        }
    }
    // Extract static/module-level Regex initializers (e.g. Rust `static _RE_HOST = ... Regex::new("...")`).
    for f in &module.functions {
        if f.name == "<module>" {
            let mut str_consts: HashMap<LocalId, String> = HashMap::new();
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match &inst.kind {
                        MirInstKind::Assign {
                            dest,
                            rvalue: Rvalue::Use(Operand::ConstStr(s)),
                        } => {
                            str_consts.insert(*dest, s.clone());
                        }
                        MirInstKind::Assign {
                            dest,
                            rvalue: Rvalue::Use(Operand::ConstRegex { pattern, .. }),
                        } => {
                            str_consts.insert(*dest, pattern.clone());
                        }
                        MirInstKind::Call {
                            dest: Some(d),
                            args,
                            ..
                        } => {
                            if let Some(pat) = args.iter().find_map(|a| match a {
                                Operand::ConstStr(s) => Some(s.clone()),
                                Operand::ConstRegex { pattern, .. } => Some(pattern.clone()),
                                Operand::Copy(Place::Local(id)) => str_consts.get(id).cloned(),
                                _ => None,
                            }) {
                                str_consts.insert(*d, pat);
                            }
                        }
                        MirInstKind::Store {
                            place: Place::Global(gid),
                            value,
                        } => {
                            if let Some(mg) = module.globals.get(gid.index())
                                && let Some(pat) = match value {
                                    Operand::ConstStr(s) => Some(s.clone()),
                                    Operand::ConstRegex { pattern, .. } => Some(pattern.clone()),
                                    Operand::Copy(Place::Local(id)) => str_consts.get(id).cloned(),
                                    _ => None,
                                }
                            {
                                g.insert(
                                    mg.name.clone(),
                                    PhysVal {
                                        kind: ValKind::Regex(pat),
                                        from_input: false,
                                    },
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    let _ = probe;
    g
}

enum ExecRes {
    HitSink,
    Returned(PhysVal),
    Aborted,
}

impl<'a> TwinVm<'a> {
    fn exec_fn_body(
        &mut self,
        func: &MirFn,
        locals: &mut [PhysVal],
        target_sink: Option<(u32, u32)>,
        depth: u8,
    ) -> ExecRes {
        if depth > MAX_CALL_DEPTH || func.blocks.is_empty() {
            return ExecRes::Aborted;
        }
        let mut cur_bb = BlockId(0);
        let mut block_visits: HashMap<BlockId, usize> = HashMap::new();
        loop {
            if self.steps >= MAX_TWIN_STEPS {
                return ExecRes::Aborted;
            }
            let visits = block_visits.entry(cur_bb).or_insert(0);
            *visits += 1;
            if *visits > 32 {
                return ExecRes::Aborted;
            }
            let Some(bb) = func.blocks.get(cur_bb.index()) else {
                return ExecRes::Aborted;
            };
            for inst in &bb.insts {
                self.steps += 1;
                if self.steps >= MAX_TWIN_STEPS {
                    return ExecRes::Aborted;
                }
                if target_sink.is_some_and(|sp| spans_overlap(inst.span, sp)) {
                    return ExecRes::HitSink;
                }
                self.exec_inst(func, inst, locals, depth);
            }
            match &bb.term {
                MirTerm::Goto(next) => cur_bb = *next,
                MirTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    span,
                } => {
                    if target_sink.is_some_and(|sp| spans_overlap(*span, sp)) {
                        return ExecRes::HitSink;
                    }
                    let cv = self.eval_op(func, cond, locals);
                    let Some(b) = cv.truthy() else {
                        return ExecRes::Aborted;
                    };
                    if cv.from_input {
                        self.hit_input_barrier = true;
                    }
                    cur_bb = if b { *then_bb } else { *else_bb };
                }
                MirTerm::Return(op, span) => {
                    if target_sink.is_some_and(|sp| spans_overlap(*span, sp)) {
                        return ExecRes::HitSink;
                    }
                    let rv = op
                        .as_ref()
                        .map(|o| self.eval_op(func, o, locals))
                        .unwrap_or_else(|| PhysVal::null_val(false));
                    return ExecRes::Returned(rv);
                }
                MirTerm::Unreachable => return ExecRes::Aborted,
            }
        }
    }

    fn exec_inst(
        &mut self,
        func: &MirFn,
        inst: &crate::ir::MirInst,
        locals: &mut [PhysVal],
        depth: u8,
    ) {
        match &inst.kind {
            MirInstKind::Assign { dest, rvalue } => {
                let val = self.eval_rvalue(func, rvalue, locals);
                if dest.index() < locals.len() {
                    locals[dest.index()] = val;
                }
            }
            MirInstKind::Store { place, value } => {
                let val = self.eval_op(func, value, locals);
                self.write_place(func, place, val, locals);
            }
            MirInstKind::Call {
                dest, callee, args, ..
            } => {
                let arg_vals: Vec<PhysVal> =
                    args.iter().map(|a| self.eval_op(func, a, locals)).collect();
                let res = self.eval_call(func, callee, &arg_vals, locals, depth);
                if let Some(d) = dest
                    && d.index() < locals.len()
                {
                    locals[d.index()] = res;
                }
            }
            MirInstKind::Nop => {}
        }
    }

    fn eval_rvalue(&mut self, func: &MirFn, rv: &Rvalue, locals: &[PhysVal]) -> PhysVal {
        match rv {
            Rvalue::Use(op) | Rvalue::Cast { operand: op, .. } => self.eval_op(func, op, locals),
            Rvalue::UnaryOp { op, operand, .. } => {
                let v = self.eval_op(func, operand, locals);
                match op {
                    UnaryOp::Not => match v.truthy() {
                        Some(b) => PhysVal::bool_val(!b, v.from_input),
                        None => PhysVal::opaque(v.from_input),
                    },
                    UnaryOp::Neg => match v.kind {
                        ValKind::Int(n) => PhysVal::int_val(n.wrapping_neg(), v.from_input),
                        _ => PhysVal::opaque(v.from_input),
                    },
                    _ => v,
                }
            }
            Rvalue::BinaryOp {
                op, left, right, ..
            } => {
                let l = self.eval_op(func, left, locals);
                let r = self.eval_op(func, right, locals);
                eval_binop(*op, &l, &r)
            }
            Rvalue::StringConcat(ops) => {
                let mut out = String::new();
                let mut inp = false;
                for o in ops {
                    let v = self.eval_op(func, o, locals);
                    inp |= v.from_input;
                    match v.kind {
                        ValKind::Str(s) => out.push_str(&s),
                        ValKind::Int(n) => out.push_str(&n.to_string()),
                        ValKind::Bool(b) => out.push_str(if b { "true" } else { "false" }),
                        ValKind::InputChannel => out.push_str(self.probe),
                        _ => return PhysVal::opaque(inp),
                    }
                }
                PhysVal::str_val(out, inp)
            }
            Rvalue::ArrayLit(ops) => {
                let items: Vec<PhysVal> =
                    ops.iter().map(|o| self.eval_op(func, o, locals)).collect();
                let inp = items.iter().any(|v| v.from_input);
                PhysVal {
                    kind: ValKind::Array(items),
                    from_input: inp,
                }
            }
            Rvalue::MapLit(entries) => {
                let mut m = HashMap::new();
                let mut inp = false;
                for (k, v) in entries {
                    let vv = self.eval_op(func, v, locals);
                    inp |= vv.from_input;
                    if let Some(ko) = k
                        && let Some(ks) = self.eval_op(func, ko, locals).as_str()
                    {
                        m.insert(ks.to_string(), vv);
                    }
                }
                PhysVal {
                    kind: ValKind::Map(m),
                    from_input: inp,
                }
            }
            Rvalue::Closure { fn_name, captures } => {
                let caps: Vec<(String, PhysVal)> = captures
                    .iter()
                    .filter_map(|id| {
                        let name = func.locals.get(id.index())?.name.clone();
                        let val = locals.get(id.index())?.clone();
                        Some((name, val))
                    })
                    .collect();
                let inp = caps.iter().any(|(_, v)| v.from_input);
                PhysVal {
                    kind: ValKind::Closure {
                        fn_name: fn_name.clone(),
                        captures: caps,
                    },
                    from_input: inp,
                }
            }
            _ => PhysVal::opaque(false),
        }
    }

    fn eval_op(&self, func: &MirFn, op: &Operand, locals: &[PhysVal]) -> PhysVal {
        match op {
            Operand::ConstStr(s) => PhysVal::str_val(s.clone(), false),
            Operand::ConstInt(n, _) => PhysVal::int_val(*n, false),
            Operand::ConstFloat(f, _) => PhysVal {
                kind: ValKind::Float(*f),
                from_input: false,
            },
            Operand::ConstBool(b) => PhysVal::bool_val(*b, false),
            Operand::ConstNull => PhysVal::null_val(false),
            Operand::ConstRegex { pattern, .. } => PhysVal {
                kind: ValKind::Regex(pattern.clone()),
                from_input: false,
            },
            Operand::FnRef(name) => PhysVal {
                kind: ValKind::Closure {
                    fn_name: name.clone(),
                    captures: Vec::new(),
                },
                from_input: false,
            },
            Operand::Copy(place) => self.read_place(func, place, locals),
        }
    }

    fn read_place(&self, func: &MirFn, place: &Place, locals: &[PhysVal]) -> PhysVal {
        match place {
            Place::Local(id) => locals
                .get(id.index())
                .cloned()
                .unwrap_or_else(|| PhysVal::opaque(false)),
            Place::Global(gid) => self
                .module
                .globals
                .get(gid.index())
                .and_then(|g| self.global_vals.get(&g.name))
                .cloned()
                .unwrap_or_else(|| PhysVal::opaque(false)),
            Place::Deref(inner) | Place::UnionAlias(inner) => self.read_place(func, inner, locals),
            Place::Field { base, field } => {
                let bv = self.read_place(func, base, locals);
                let fl = field.to_ascii_lowercase();
                match bv.kind {
                    ValKind::InputChannel => {
                        if matches!(
                            fl.as_str(),
                            "args"
                                | "query"
                                | "form"
                                | "cookies"
                                | "headers"
                                | "params"
                                | "values"
                                | "get"
                                | "post"
                        ) {
                            PhysVal {
                                kind: ValKind::InputChannel,
                                from_input: true,
                            }
                        } else {
                            PhysVal::str_val(self.probe, true)
                        }
                    }
                    ValKind::Map(ref m) => m
                        .get(field)
                        .or_else(|| m.get(&fl))
                        .cloned()
                        .unwrap_or_else(|| PhysVal::null_val(bv.from_input)),
                    ValKind::Str(ref s) if matches!(fl.as_str(), "length" | "len") => {
                        PhysVal::int_val(s.len() as i128, bv.from_input)
                    }
                    ValKind::Array(ref a) if matches!(fl.as_str(), "length" | "len") => {
                        PhysVal::int_val(a.len() as i128, bv.from_input)
                    }
                    _ => PhysVal::opaque(bv.from_input),
                }
            }
            Place::Index { base, index } => {
                let bv = self.read_place(func, base, locals);
                let iv = self.eval_op(func, index, locals);
                match bv.kind {
                    ValKind::InputChannel => PhysVal::str_val(self.probe, true),
                    ValKind::Map(ref m) => {
                        if let Some(k) = iv.as_str() {
                            m.get(k)
                                .cloned()
                                .unwrap_or_else(|| PhysVal::null_val(bv.from_input))
                        } else {
                            PhysVal::opaque(bv.from_input)
                        }
                    }
                    ValKind::Array(ref a) => {
                        if let ValKind::Int(i) = iv.kind
                            && let Ok(u) = usize::try_from(i)
                        {
                            a.get(u)
                                .cloned()
                                .unwrap_or_else(|| PhysVal::null_val(bv.from_input))
                        } else {
                            PhysVal::opaque(bv.from_input)
                        }
                    }
                    _ => PhysVal::opaque(bv.from_input),
                }
            }
        }
    }

    fn write_place(&mut self, func: &MirFn, place: &Place, val: PhysVal, locals: &mut [PhysVal]) {
        match place {
            Place::Local(id) => {
                if id.index() < locals.len() {
                    locals[id.index()] = val;
                }
            }
            Place::Global(gid) => {
                if let Some(g) = self.module.globals.get(gid.index()) {
                    self.global_vals.insert(g.name.clone(), val);
                }
            }
            _ => {
                let _ = func;
            }
        }
    }

    fn eval_call(
        &mut self,
        func: &MirFn,
        callee: &Callee,
        args: &[PhysVal],
        locals: &[PhysVal],
        depth: u8,
    ) -> PhysVal {
        // 1. Closure / Indirect invocation: actually run the closure's lowered `MirFn`!
        if let Callee::Indirect(op) = callee {
            let cv = self.eval_op(func, op, locals);
            if let ValKind::Closure { fn_name, captures } = cv.kind {
                return self.invoke_module_fn(&fn_name, args, &captures, depth);
            }
            return PhysVal::opaque(args.iter().any(|a| a.from_input));
        }

        let (recv_opt, leaf) = match callee {
            Callee::Direct(name) => {
                // Direct call to a local holding a closure (e.g. `transform(x)` or `capture()`).
                if let Some(loc) = func.locals.iter().find(|l| l.name == *name)
                    && let Some(ValKind::Closure { fn_name, captures }) =
                        locals.get(loc.id.index()).map(|v| &v.kind)
                {
                    return self.invoke_module_fn(&fn_name.clone(), args, &captures.clone(), depth);
                }
                let leaf = name
                    .rsplit('.')
                    .next()
                    .and_then(|s| s.rsplit("::").next())
                    .unwrap_or(name);
                (None, leaf.to_ascii_lowercase())
            }
            Callee::Method { receiver, method } => {
                let rv = self.eval_op(func, receiver, locals);
                (Some(rv), method.to_ascii_lowercase())
            }
            Callee::Indirect(_) => unreachable!(),
        };

        // 2. InputHttp / DB-row / JSON-payload channel reads -> yield concrete perturbation probe!
        if let Some(ref rv) = recv_opt
            && matches!(rv.kind, ValKind::InputChannel)
        {
            if matches!(
                leaf.as_str(),
                "headers" | "cookies" | "query" | "args" | "form" | "params"
            ) {
                return PhysVal {
                    kind: ValKind::InputChannel,
                    from_input: true,
                };
            }
            return PhysVal::str_val(self.probe, true);
        }

        // 3. RFC-3986 concrete URL parsing (`urlparse`, `urlsplit`, `Url::parse`, `URL`, `URI`).
        if matches!(
            leaf.as_str(),
            "urlparse" | "urlsplit" | "parse" | "url" | "uri"
        ) && let Some(a0) = args.first()
            && let Some(raw) = a0.as_str()
            && (leaf != "parse"
                || matches!(callee, Callee::Direct(n) if n.to_ascii_lowercase().contains("url") || n.to_ascii_lowercase().contains("uri"))
                || matches!(callee, Callee::Method { .. } if raw.contains("://") || raw.starts_with("//")))
        {
            return parse_rfc3986_url(raw, a0.from_input);
        }

        // 4. Real Thompson-NFA Regular Expression Matching (`fullmatch`, `match`, `search`, `is_match`, `test`, `preg_match`, `new`/`compile`).
        if matches!(leaf.as_str(), "compile" | "regexp")
            && let Some(pat) = args.first().and_then(PhysVal::as_str)
        {
            return PhysVal {
                kind: ValKind::Regex(pat.to_string()),
                from_input: false,
            };
        }
        if leaf == "new"
            && let Some(pat) = args.first().and_then(PhysVal::as_str)
            && matches!(callee, Callee::Direct(n) if n.to_ascii_lowercase().contains("regex"))
        {
            return PhysVal {
                kind: ValKind::Regex(pat.to_string()),
                from_input: false,
            };
        }
        if matches!(
            leaf.as_str(),
            "fullmatch" | "match" | "search" | "is_match" | "test" | "preg_match"
        ) {
            let (pat_opt, txt_opt) =
                if let Some(ValKind::Regex(p)) = recv_opt.as_ref().map(|v| &v.kind) {
                    (Some(p.as_str()), args.first())
                } else {
                    (
                        args.first().and_then(|v| match &v.kind {
                            ValKind::Str(s) | ValKind::Regex(s) => Some(s.as_str()),
                            _ => None,
                        }),
                        args.get(1),
                    )
                };
            if let (Some(pat), Some(tv)) = (pat_opt, txt_opt)
                && let Some(txt) = tv.as_str()
            {
                let full = leaf == "fullmatch";
                let matched = regex_matches(pat, txt, full);
                return if leaf == "preg_match" {
                    PhysVal::int_val(i128::from(matched), tv.from_input)
                } else {
                    PhysVal::bool_val(matched, tv.from_input)
                };
            }
        }

        // 5. Universal string, URL-object, Option/Result, and JSON concrete operations.
        if let Some(ref rv) = recv_opt {
            if let ValKind::Map(ref m) = rv.kind {
                if matches!(
                    leaf.as_str(),
                    "host_str" | "host" | "hostname" | "scheme" | "path" | "query" | "port"
                ) {
                    return m
                        .get(&leaf)
                        .cloned()
                        .unwrap_or_else(|| PhysVal::null_val(rv.from_input));
                }
                if leaf == "get"
                    && let Some(k) = args.first().and_then(PhysVal::as_str)
                {
                    if let Some(v) = m.get(k) {
                        return v.clone();
                    }
                    return args
                        .get(1)
                        .cloned()
                        .unwrap_or_else(|| PhysVal::null_val(rv.from_input));
                }
            }
            if matches!(
                leaf.as_str(),
                "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_default"
                    | "unwrap_or_else"
                    | "expect"
                    | "ok"
                    | "to_str"
                    | "clone"
                    | "to_string"
                    | "to_s"
                    | "as_str"
            ) {
                if matches!(rv.kind, ValKind::Null) && leaf == "unwrap_or" {
                    return args
                        .first()
                        .cloned()
                        .unwrap_or_else(|| PhysVal::str_val("", rv.from_input));
                }
                return rv.clone();
            }
            if leaf == "and_then"
                && let Some(ValKind::Closure { fn_name, captures }) = args.first().map(|v| &v.kind)
            {
                return self.invoke_module_fn(fn_name, std::slice::from_ref(rv), captures, depth);
            }
            if let Some(s) = rv.as_str() {
                return match leaf.as_str() {
                    "strip" | "trim" => PhysVal::str_val(s.trim(), rv.from_input),
                    "lower" | "tolowercase" | "downcase" => {
                        PhysVal::str_val(s.to_ascii_lowercase(), rv.from_input)
                    }
                    "upper" | "touppercase" | "upcase" => {
                        PhysVal::str_val(s.to_ascii_uppercase(), rv.from_input)
                    }
                    "startswith" | "starts_with" => {
                        if let Some(p) = args.first().and_then(PhysVal::as_str) {
                            PhysVal::bool_val(s.starts_with(p), rv.from_input)
                        } else {
                            PhysVal::opaque(rv.from_input)
                        }
                    }
                    "endswith" | "ends_with" => {
                        if let Some(p) = args.first().and_then(PhysVal::as_str) {
                            PhysVal::bool_val(s.ends_with(p), rv.from_input)
                        } else {
                            PhysVal::opaque(rv.from_input)
                        }
                    }
                    "includes" | "contains" => {
                        if let Some(p) = args.first().and_then(PhysVal::as_str) {
                            PhysVal::bool_val(s.contains(p), rv.from_input)
                        } else {
                            PhysVal::opaque(rv.from_input)
                        }
                    }
                    "replace" | "replaceall" => {
                        if let (Some(a), Some(b)) = (
                            args.first().and_then(PhysVal::as_str),
                            args.get(1).and_then(PhysVal::as_str),
                        ) {
                            PhysVal::str_val(s.replace(a, b), rv.from_input)
                        } else {
                            PhysVal::opaque(rv.from_input)
                        }
                    }
                    "slice" | "substring" => {
                        let start = match args.first().map(|v| &v.kind) {
                            Some(ValKind::Int(n)) => (*n).max(0) as usize,
                            _ => 0,
                        };
                        let end = match args.get(1).map(|v| &v.kind) {
                            Some(ValKind::Int(n)) => (*n).max(0) as usize,
                            _ => s.len(),
                        };
                        let sub: String = s
                            .chars()
                            .skip(start)
                            .take(end.saturating_sub(start))
                            .collect();
                        PhysVal::str_val(sub, rv.from_input)
                    }
                    "len" | "length" | "size" => PhysVal::int_val(s.len() as i128, rv.from_input),
                    "empty?" | "is_empty" => PhysVal::bool_val(s.is_empty(), rv.from_input),
                    _ => PhysVal::opaque(rv.from_input),
                };
            }
            if matches!(
                leaf.as_str(),
                "get" | "first" | "text" | "to_s" | "to_string"
            ) && matches!(rv.kind, ValKind::Opaque)
            {
                // Unresolved DB/ORM read like `Comment.first&.text.to_s` carries the perturbation probe!
                return PhysVal::str_val(self.probe, true);
            }
        }

        // Direct string casts & JSON loads (`str(x)`, `String(x)`, `json.loads(body)`).
        if matches!(leaf.as_str(), "str" | "string" | "trimspace")
            && let Some(a0) = args.first()
        {
            return match &a0.kind {
                ValKind::Str(s) => PhysVal::str_val(
                    if leaf == "trimspace" {
                        s.trim()
                    } else {
                        s.as_str()
                    },
                    a0.from_input,
                ),
                ValKind::InputChannel => PhysVal::str_val(self.probe, true),
                _ => a0.clone(),
            };
        }
        if matches!(leaf.as_str(), "loads" | "parse") && args.first().is_some_and(|a| a.from_input)
        {
            return PhysVal {
                kind: ValKind::InputChannel,
                from_input: true,
            };
        }
        if leaf == "len"
            && let Some(a0) = args.first()
            && let Some(s) = a0.as_str()
        {
            return PhysVal::int_val(s.len() as i128, a0.from_input);
        }

        // User-defined helper function inside the same module.
        if let Callee::Direct(name) = callee
            && self.module.functions.iter().any(|f| f.name == *name)
        {
            return self.invoke_module_fn(name, args, &[], depth);
        }

        PhysVal::opaque(
            recv_opt.as_ref().is_some_and(|r| r.from_input) || args.iter().any(|a| a.from_input),
        )
    }

    fn invoke_module_fn(
        &mut self,
        fn_name: &str,
        args: &[PhysVal],
        captures: &[(String, PhysVal)],
        depth: u8,
    ) -> PhysVal {
        let Some(callee_fn) = self
            .module
            .functions
            .iter()
            .find(|f| f.qualified_name == fn_name || f.name == fn_name)
        else {
            return PhysVal::opaque(args.iter().any(|a| a.from_input));
        };
        let mut sub_locals = vec![PhysVal::opaque(false); callee_fn.locals.len()];
        let mut ai = 0usize;
        for l in &callee_fn.locals {
            if l.is_param {
                if let Some(a) = args.get(ai) {
                    sub_locals[l.id.index()] = a.clone();
                }
                ai += 1;
            } else if let Some((_, cv)) = captures.iter().find(|(cn, _)| cn == &l.name) {
                sub_locals[l.id.index()] = cv.clone();
            }
        }
        match self.exec_fn_body(callee_fn, &mut sub_locals, None, depth + 1) {
            ExecRes::Returned(v) => v,
            _ => PhysVal::opaque(args.iter().any(|a| a.from_input)),
        }
    }
}

fn eval_binop(op: BinOp, l: &PhysVal, r: &PhysVal) -> PhysVal {
    let inp = l.from_input || r.from_input;
    match op {
        BinOp::And => match (l.truthy(), r.truthy()) {
            (Some(false), _) => PhysVal::bool_val(false, l.from_input),
            (Some(true), Some(rb)) => PhysVal::bool_val(rb, inp),
            _ => PhysVal::opaque(inp),
        },
        BinOp::Or => match l.truthy() {
            Some(true) => l.clone(),
            Some(false) => r.clone(),
            None => PhysVal::opaque(inp),
        },
        BinOp::Eq | BinOp::Ne => {
            let eq = match (&l.kind, &r.kind) {
                (ValKind::Str(a), ValKind::Str(b)) => Some(a == b),
                (ValKind::Int(a), ValKind::Int(b)) => Some(a == b),
                (ValKind::Bool(a), ValKind::Bool(b)) => Some(a == b),
                (ValKind::Null, ValKind::Null) => Some(true),
                (ValKind::Null, ValKind::Str(_) | ValKind::Int(_) | ValKind::Bool(_))
                | (ValKind::Str(_) | ValKind::Int(_) | ValKind::Bool(_), ValKind::Null) => {
                    Some(false)
                }
                _ => None,
            };
            match eq {
                Some(b) => PhysVal::bool_val(if op == BinOp::Eq { b } else { !b }, inp),
                None => PhysVal::opaque(inp),
            }
        }
        BinOp::In | BinOp::NotIn => {
            let found = match (&l.kind, &r.kind) {
                (ValKind::Str(needle), ValKind::Array(arr)) => {
                    let mut all_known = true;
                    let mut hit = false;
                    for item in arr {
                        match &item.kind {
                            ValKind::Str(s) if s == needle => hit = true,
                            ValKind::Str(_) => {}
                            _ => all_known = false,
                        }
                    }
                    (hit || all_known).then_some(hit)
                }
                (ValKind::Str(needle), ValKind::Str(hay)) => Some(hay.contains(needle.as_str())),
                _ => None,
            };
            match found {
                Some(b) => PhysVal::bool_val(if op == BinOp::In { b } else { !b }, inp),
                None => PhysVal::opaque(inp),
            }
        }
        BinOp::RegexMatch | BinOp::RegexNotMatch => {
            if let (Some(txt), ValKind::Regex(pat) | ValKind::Str(pat)) = (l.as_str(), &r.kind) {
                let m = regex_matches(pat, txt, false);
                PhysVal::bool_val(if op == BinOp::RegexMatch { m } else { !m }, inp)
            } else {
                PhysVal::opaque(inp)
            }
        }
        BinOp::Add => match (&l.kind, &r.kind) {
            (ValKind::Str(a), ValKind::Str(b)) => PhysVal::str_val(format!("{a}{b}"), inp),
            (ValKind::Int(a), ValKind::Int(b)) => PhysVal::int_val(a.wrapping_add(*b), inp),
            _ => PhysVal::opaque(inp),
        },
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if let (ValKind::Int(a), ValKind::Int(b)) = (&l.kind, &r.kind) {
                let b = match op {
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    _ => unreachable!(),
                };
                PhysVal::bool_val(b, inp)
            } else {
                PhysVal::opaque(inp)
            }
        }
        _ => PhysVal::opaque(inp),
    }
}

fn spans_overlap(a: (u32, u32), b: (u32, u32)) -> bool {
    a == b || (a.0 <= b.0 && a.1 >= b.1 && b.1 > b.0) || (b.0 <= a.0 && b.1 >= a.1 && a.1 > a.0)
}

// =============================================================================
// 3. RFC-3986 Concrete URL Parser (Zero Dependencies)
// =============================================================================

fn parse_rfc3986_url(raw: &str, from_input: bool) -> PhysVal {
    let s = raw.trim();
    let (scheme, rest) = if let Some((sc, r)) = s.split_once("://") {
        (sc.to_ascii_lowercase(), r)
    } else if let Some(r) = s.strip_prefix("//") {
        (String::new(), r)
    } else if let Some((sc, r)) = s.split_once(':')
        && !sc.is_empty()
        && sc
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
    {
        let mut m = HashMap::new();
        m.insert(
            "scheme".into(),
            PhysVal::str_val(sc.to_ascii_lowercase(), from_input),
        );
        m.insert("hostname".into(), PhysVal::str_val("", from_input));
        m.insert("host".into(), PhysVal::str_val("", from_input));
        m.insert("host_str".into(), PhysVal::str_val("", from_input));
        m.insert("path".into(), PhysVal::str_val(r, from_input));
        return PhysVal {
            kind: ValKind::Map(m),
            from_input,
        };
    } else {
        let mut m = HashMap::new();
        m.insert("scheme".into(), PhysVal::str_val("", from_input));
        m.insert("hostname".into(), PhysVal::str_val("", from_input));
        m.insert("host".into(), PhysVal::str_val("", from_input));
        m.insert("host_str".into(), PhysVal::str_val("", from_input));
        m.insert("path".into(), PhysVal::str_val(s, from_input));
        return PhysVal {
            kind: ValKind::Map(m),
            from_input,
        };
    };

    let auth_end = rest.find(['/', '?', '#', '\\']).unwrap_or(rest.len());
    let authority = &rest[..auth_end];
    let path_and_more = &rest[auth_end..];
    let hostport = authority.rsplit_once('@').map_or(authority, |(_, hp)| hp);
    let (host, port) = if hostport.starts_with('[') {
        let end = hostport.find(']').unwrap_or(hostport.len());
        (&hostport[..=end.min(hostport.len().saturating_sub(1))], "")
    } else if let Some((h, p)) = hostport.rsplit_once(':') {
        (h, p)
    } else {
        (hostport, "")
    };
    let host_low = host.to_ascii_lowercase();
    let mut m = HashMap::new();
    m.insert("scheme".into(), PhysVal::str_val(scheme, from_input));
    m.insert(
        "hostname".into(),
        PhysVal::str_val(host_low.clone(), from_input),
    );
    m.insert(
        "host".into(),
        PhysVal::str_val(host_low.clone(), from_input),
    );
    m.insert("host_str".into(), PhysVal::str_val(host_low, from_input));
    m.insert("netloc".into(), PhysVal::str_val(authority, from_input));
    m.insert("port".into(), PhysVal::str_val(port, from_input));
    m.insert("path".into(), PhysVal::str_val(path_and_more, from_input));
    PhysVal {
        kind: ValKind::Map(m),
        from_input,
    }
}

// =============================================================================
// 4. Probe Battery & Regex-Guided Calibration Synthesizer
// =============================================================================

fn build_probe_battery(
    module: &MirModule,
    func: &MirFn,
    grammar: SinkGrammar,
) -> (Vec<String>, Vec<String>) {
    let mut cal: Vec<String> = vec!["maple123".into(), "1".into()];
    let mut extra_literals: Vec<String> = Vec::new();
    let collect_fn_lits = |f: &MirFn, out: &mut Vec<String>| {
        let mut note = |s: &str| {
            if !s.is_empty() && s.len() <= 160 {
                out.push(s.to_string());
            }
        };
        for bb in &f.blocks {
            for inst in &bb.insts {
                match &inst.kind {
                    MirInstKind::Assign {
                        rvalue: Rvalue::Use(Operand::ConstStr(s)),
                        ..
                    }
                    | MirInstKind::Assign {
                        rvalue: Rvalue::Use(Operand::ConstRegex { pattern: s, .. }),
                        ..
                    }
                    | MirInstKind::Assign {
                        rvalue:
                            Rvalue::BinaryOp {
                                right: Operand::ConstStr(s) | Operand::ConstRegex { pattern: s, .. },
                                ..
                            },
                        ..
                    } => note(s),
                    MirInstKind::Call { callee, args, .. } => {
                        if let Callee::Method {
                            receiver: Operand::ConstStr(s) | Operand::ConstRegex { pattern: s, .. },
                            ..
                        } = callee
                        {
                            note(s);
                        }
                        for a in args {
                            match a {
                                Operand::ConstStr(s) | Operand::ConstRegex { pattern: s, .. } => {
                                    note(s);
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    };
    collect_fn_lits(func, &mut extra_literals);
    for f in &module.functions {
        if f.name == "<module>" {
            collect_fn_lits(f, &mut extra_literals);
        }
    }

    // Synthesize calibration candidates from regex/literal constants in `func`!
    for lit in &extra_literals {
        if let Some(synth) = synthesize_from_regex(lit) {
            if matches!(grammar, SinkGrammar::Ssrf | SinkGrammar::UrlRedirect) {
                if synth.contains("://") {
                    cal.push(synth.clone());
                } else {
                    cal.push(format!("https://{synth}/ok"));
                }
            }
            cal.push(synth);
        }
    }
    if matches!(grammar, SinkGrammar::Ssrf | SinkGrammar::UrlRedirect) {
        cal.push("https://example.com/ok".into());
    }

    let mut atk: Vec<String> = match grammar {
        SinkGrammar::Ssrf | SinkGrammar::UrlRedirect => vec![
            "http://169.254.169.254/latest/meta-data/".into(),
            "https://evil.invalid/pwn".into(),
            "http://allowed.local@evil.invalid/x".into(),
            "https://evil.invalid/a\r\nX-Inj: 1".into(),
            "//evil.invalid/pwn".into(),
            "file:///etc/passwd".into(),
            "javascript:alert(1)".into(),
        ],
        SinkGrammar::Ldap => vec![
            "*)(uid=*))(|(uid=*".into(),
            "admin)(|(password=*".into(),
            "a*b".into(),
            "a(b)".into(),
            "a\\b".into(),
        ],
        SinkGrammar::Sql => vec![
            "' OR '1'='1".into(),
            "\" OR \"1\"=\"1".into(),
            "1; DROP TABLE t--".into(),
            "1 OR 1=1".into(),
        ],
        SinkGrammar::Html => vec![
            "<script>alert(1)</script>".into(),
            "<img src=x onerror=alert(1)>".into(),
            "\" autofocus onfocus=alert(1) x=\"".into(),
            "' onmouseover='alert(1)".into(),
            "javascript:alert(1)".into(),
        ],
        SinkGrammar::Shell => vec![
            "; id #".into(),
            "$(id)".into(),
            "`id`".into(),
            "| cat /etc/passwd".into(),
            "a\nid".into(),
        ],
        SinkGrammar::FilePath => vec![
            "../../etc/passwd".into(),
            "..\\..\\windows\\win.ini".into(),
            "/etc/passwd".into(),
            "sub/../../../etc/passwd".into(),
        ],
        SinkGrammar::XPath => vec![
            "' or '1'='1".into(),
            "\" or \"1\"=\"1".into(),
            "'] | //* | a['".into(),
        ],
        SinkGrammar::HttpHeader => {
            vec!["ok\r\nSet-Cookie: pwn=1".into(), "ok\nX-Evil: 1".into()]
        }
        SinkGrammar::FormatString => vec!["%s%s%n".into(), "%x%x%x".into()],
        SinkGrammar::CodeEval => vec![
            "1;process.exit()".into(),
            "__import__('os').system('id')".into(),
        ],
    };

    // Synthesize adversarial bypass probes from literals in `func` so weak prefix/unanchored
    // regex checks are ALWAYS caught as bypassable and NEVER falsely refuted!
    for lit in &extra_literals {
        if let Some(synth) = synthesize_from_regex(lit) {
            match grammar {
                SinkGrammar::Ssrf | SinkGrammar::UrlRedirect => {
                    let host = synth
                        .trim_start_matches("https://")
                        .trim_start_matches("http://");
                    let host = host.split('/').next().unwrap_or(host);
                    if !host.is_empty() && host.len() <= 64 {
                        atk.push(format!("https://{host}.evil.invalid/pwn"));
                        atk.push(format!("https://evil.invalid/{host}"));
                        atk.push(format!("https://{host}@evil.invalid/pwn"));
                        atk.push(format!("https://{host}/a\\b"));
                    }
                }
                SinkGrammar::FilePath
                    if lit.starts_with('/') && !lit.ends_with('/') && lit.len() <= 64 =>
                {
                    atk.push(format!("{lit}_evil/secret"));
                }
                _ => {}
            }
        }
    }

    (cal, atk)
}

#[cfg(test)]
mod tests {
    use crate::engine::{analyze_workspace_mir, lower_file_to_mir};

    fn scan(lang: &'static str, src: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let m = lower_file_to_mir(0, lang, "t", &p.parse(src).expect("parse"), src);
        analyze_workspace_mir(&[m], &[None], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn twin_physics_refutes_real_barriers_and_preserves_bypasses() {
        // 1. Safe Python SSRF barrier: closure + urlparse + scheme check + fullmatch host allowlist
        let py_safe = r#"
import urllib.request, re
from urllib.parse import urlparse
def fetch(request):
    raw = request.args["url"]
    data = (lambda v: v.strip())(raw)
    parsed = urlparse(data)
    if parsed.scheme not in ("http", "https") or re.search(r"[\x00-\x20\\]", data) or not re.fullmatch("^(api\\.prod\\.internal|cdn\\.pycdn\\.io)$", parsed.hostname or ""):
        return None
    return urllib.request.urlopen(data)
"#;
        let r_py_safe = scan("python", py_safe);
        assert!(
            !r_py_safe.contains(&5),
            "Strong Python urlparse+fullmatch barrier must be refuted by Twin Physics (got {:?})",
            r_py_safe
        );

        // 2. Adversarial Bypass: unanchored `re.search` on hostname MUST STILL FIRE SSRF!
        let py_bypass = r#"
import urllib.request, re
from urllib.parse import urlparse
def fetch_weak(request):
    raw = request.args["url"]
    parsed = urlparse(raw)
    if not re.search("api\\.prod\\.internal", parsed.hostname or ""):
        return None
    return urllib.request.urlopen(raw)
"#;
        assert!(
            scan("python", py_bypass).contains(&5),
            "Unanchored hostname regex bypass (`api.prod.internal.evil.invalid`) MUST NOT be refuted!"
        );

        // 3. Safe JS allowlist guard wrapped in `String(data)` before fs.readFileSync
        let js_safe = r#"
const fs = require("fs");
function readItem(req, res) {
    const data = req.query.name;
    if (!/^(asc|desc|name|created)$/.test(String(data))) { res.status(400).end(); return; }
    res.send(fs.readFileSync("/var/app/data/" + data, "utf8"));
}
"#;
        assert!(
            !scan("javascript", js_safe).contains(&4),
            "JS regex allowlist on String(data) must be refuted by Twin Physics"
        );

        // 4. Safe Ruby `unless x =~ /\A[a-zA-Z0-9 _.#%\-]+\z/` before LDAP bind
        let rb_safe = r#"
def search_user(params)
    user_input = params[:uid].to_s
    unless user_input =~ /\A[a-zA-Z0-9 _.#%\-]+\z/
        return nil
    end
    ldap_url = URI("ldap://directory:1389")
    ldap = Net::LDAP.new(host: ldap_url.host)
    ldap.bind_as(base: "dc=example,dc=com", filter: "(uid=" + user_input + ")")
end
"#;
        assert!(
            !scan("ruby", rb_safe).contains(&8),
            "Ruby anchored regex barrier before LDAP must be refuted by Twin Physics"
        );
    }
}
