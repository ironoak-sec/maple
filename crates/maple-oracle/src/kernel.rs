//! Lean-Style Concrete HIR Proof Kernel (`Hard Gate 1`).
//!
//! Independently replays a [`ProofObject`] directly on the real program HIR in
//! [`CodeGraph`] using ONLY core language semantics, ISO C `malloc`/`free`/`exit`,
//! and Ironoak's sub-language grammar oracles.
//!
//! Contains **zero** third-party framework names and **zero** stdlib shims.

use std::collections::HashMap;

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirFn, HirLiteral, HirParam, HirParamMode, HirStmt,
    HirTarget, HirTemplatePart, HirType, HirTypeKind, IntOverflowBehavior, LanguageSemantics,
    SizeOfOperand, UnaryOp, language_semantics, parse_c_fixed_array_len, parse_type,
};
use maple_core::axioms::{self, LangLitToken};
use maple_core::{CodeGraph, GraphFile, preproc};
use maple_core::{
    ConcreteVal, LangSpec, OracleMint, OracleProof, PathStep, Primitive, ProofObject,
    VerifiedWitness, ViolationKind, WitnessInput,
};

use crate::p1::{contains_concrete_html_markup, is_concrete_sql_statement, verify_p1_strings};
use crate::stepper::{FlatOp, SwitchArmTarget, compile_body};

const MAX_STEPS: usize = 3_000;
const MAX_CALL_DEPTH: usize = 10;
const MAX_LOOP_ITERS: usize = 32;
const MAX_EXPR_DEPTH: usize = 96;
const MAX_BLOCK_ELEMENTS: usize = 64;

/// Concrete runtime value inside the Proof Kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
enum KVal {
    SignedI32(i32),
    Int(i128),
    Bool(bool),
    Str(String),
    Null,
    Ptr(usize),
    /// Address of a mutable variable cell inside `KernelVm::cells` (models C `&var`).
    StackAddr(usize),
    List(Vec<KVal>),
    Map(HashMap<String, KVal>),
    Obj {
        class_name: String,
        fields: HashMap<String, KVal>,
    },
    Record(Box<KVal>),
    Uninit,
    Unknown,
}

impl KVal {
    fn from_concrete(cv: &ConcreteVal, is_c_signed_i32: bool) -> Self {
        match cv {
            ConcreteVal::Int(i) => {
                if is_c_signed_i32 && let Ok(v) = i32::try_from(*i) {
                    Self::SignedI32(v)
                } else {
                    Self::Int(*i)
                }
            }
            ConcreteVal::Bool(b) => Self::Bool(*b),
            ConcreteVal::Str(s) => Self::Str(s.clone()),
            ConcreteVal::Null => Self::Null,
            ConcreteVal::Record(inner) => Self::Record(Box::new(Self::from_concrete(inner, false))),
        }
    }

    fn as_int(&self) -> Option<i128> {
        match self {
            Self::SignedI32(v) => Some(i128::from(*v)),
            Self::Int(v) => Some(*v),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::Int(i) => Some(*i != 0),
            Self::SignedI32(i) => Some(*i != 0),
            Self::Str(s) => Some(!s.is_empty()),
            Self::Null => Some(false),
            Self::Ptr(_) | Self::StackAddr(_) | Self::Obj { .. } => Some(true),
            Self::List(v) => Some(!v.is_empty()),
            Self::Map(m) => Some(!m.is_empty()),
            Self::Record(inner) => inner.as_bool(),
            Self::Uninit | Self::Unknown => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            Self::Record(inner) => inner.as_str(),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HeapState {
    Alive,
    Freed(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockCapacity {
    /// Untyped byte allocation (e.g. `malloc(bytes)`).
    Bytes(usize),
    /// Fixed-length typed array allocation (e.g. `T arr[N]`) with known element count.
    Elements(usize),
    /// Allocation with unknown size (e.g. `malloc(unknown_n)`).
    Unknown,
}

#[derive(Clone, Debug)]
struct HeapBlock {
    capacity: BlockCapacity,
    state: HeapState,
    elements: HashMap<usize, KVal>,
}

#[derive(Clone, Debug)]
struct ConcreteFault {
    file: String,
    line: u32,
    kind: ViolationKind,
    summary: String,
    eval_detail: String,
}

#[derive(Clone, Debug)]
struct P1Observation {
    file: String,
    line: u32,
    kind: ViolationKind,
    value: String,
}

#[derive(Clone, Debug)]
enum Control {
    Next,
    Return(KVal),
    Throw,
    Exited,
    Fault(ConcreteFault),
    Halted,
}

struct LoopFrame {
    loop_id: usize,
    start_pc: usize,
    end_pc: usize,
    iters: usize,
    for_in_items: Option<Vec<KVal>>,
    for_in_idx: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TryPhase {
    Body,
    Catch,
    Finally,
}

enum PendingExit {
    Jump(usize),
    Control(Control),
}

struct TryFrame {
    try_id: usize,
    region_start_pc: usize,
    catch_pc: Option<usize>,
    finally_pc: Option<usize>,
    after_pc: usize,
    phase: TryPhase,
    pending: Option<PendingExit>,
}

enum StepOutcome {
    Pc(usize),
    Exit(Control),
}

struct AssignCtx<'a> {
    file_id: usize,
    target: &'a HirTarget,
    op: AssignOp,
    rhs: KVal,
    span: ironoak_hir::Span,
    line: u32,
    depth: usize,
}

struct CallBindCtx<'a> {
    caller_fid: usize,
    callee_fid: usize,
    params: &'a [HirParam],
    args: &'a [HirArg],
    skip_receiver: bool,
    line: u32,
    depth: usize,
}

type Env = HashMap<String, usize>;

struct KernelVm<'a> {
    graph: &'a CodeGraph,
    spec: LangSpec,
    sem: LanguageSemantics,
    fail_alloc_at: Option<usize>,
    alloc_count: usize,
    pp_committed: HashMap<u32, u32>,
    heap: Vec<HeapBlock>,
    cells: Vec<KVal>,
    cell_types: Vec<Option<HirType>>,
    steps_used: usize,
    expr_depth: usize,
    trace: Vec<PathStep>,
    p1_obs: Vec<P1Observation>,
}

impl<'a> KernelVm<'a> {
    fn new(graph: &'a CodeGraph, lang: &str, spec: LangSpec, proof: &ProofObject) -> Self {
        let mut pp_committed = HashMap::new();
        for &(bid, arm) in &proof.pp_env {
            pp_committed.insert(bid, arm);
        }
        Self {
            graph,
            spec,
            sem: language_semantics(lang),
            fail_alloc_at: proof.fail_alloc_at,
            alloc_count: 0,
            pp_committed,
            heap: Vec::new(),
            cells: Vec::new(),
            cell_types: Vec::new(),
            steps_used: 0,
            expr_depth: 0,
            trace: Vec::new(),
            p1_obs: Vec::new(),
        }
    }

    fn tick(&mut self) -> bool {
        self.steps_used += 1;
        self.steps_used <= MAX_STEPS
    }

    fn alloc_cell(&mut self, val: KVal) -> usize {
        let id = self.cells.len();
        self.cells.push(val);
        self.cell_types.push(None);
        id
    }

    fn bind(&mut self, env: &mut Env, name: String, val: KVal) -> usize {
        if let Some(&cid) = env.get(&name) {
            self.cells[cid] = val;
            cid
        } else {
            let cid = self.alloc_cell(val);
            env.insert(name, cid);
            cid
        }
    }

    fn bind_typed(&mut self, env: &mut Env, name: String, val: KVal, ty: Option<HirType>) -> usize {
        let cid = self.bind(env, name, val);
        if ty.is_some() {
            self.cell_types[cid] = ty;
        }
        cid
    }

    fn read_var(&self, env: &Env, name: &str) -> Option<&KVal> {
        env.get(name).and_then(|&cid| self.cells.get(cid))
    }

    fn alloc_block(&mut self, capacity: BlockCapacity) -> usize {
        let id = self.heap.len();
        self.heap.push(HeapBlock {
            capacity,
            state: HeapState::Alive,
            elements: HashMap::new(),
        });
        id
    }

    fn run_entry(
        &mut self,
        file_id: usize,
        class_name: Option<&str>,
        hir_fn: Option<&'a HirFn>,
        body: &'a [HirStmt],
        inputs: &[(String, ConcreteVal)],
    ) -> Control {
        let Some(gf) = self.graph.files.get(file_id) else {
            return Control::Halted;
        };
        let (label, entry_line) = match hir_fn {
            Some(f) => (f.name.as_str(), gf.line_of(f.span.start)),
            None => (
                gf.path.as_str(),
                body.first().map_or(1, |s| gf.line_of(s.span().start)),
            ),
        };
        self.trace.push(PathStep {
            file: gf.path.clone(),
            line: entry_line,
            description: format!("Kernel replay `{label}`"),
            snippet: gf.line_text(entry_line).trim().to_string(),
        });

        let mut env = Env::new();
        for (cname, lit) in &gf.hir.consts {
            self.bind(&mut env, cname.clone(), eval_literal(lit));
        }

        if let Some(cls_name) = class_name {
            let obj = self.instantiate_class(file_id, cls_name, 0);
            let self_cid = self.alloc_cell(obj);
            env.insert("this".to_string(), self_cid);
            env.insert("self".to_string(), self_cid);
        }

        if let Some(f) = hir_fn {
            let lang = self.graph.files[file_id].language;
            for p in &f.params {
                if axioms::is_receiver_ident(&p.name) {
                    continue;
                }
                let parsed_ty = p.parsed_type(lang);
                let val = if let Some((_, cv)) = inputs.iter().find(|(n, _)| n == &p.name) {
                    let is_i32 = self.spec.has_manual_memory
                        && parsed_ty.as_ref().is_some_and(is_signed_i32_type);
                    KVal::from_concrete(cv, is_i32)
                } else {
                    KVal::Unknown
                };
                self.bind_typed(&mut env, p.name.clone(), val, parsed_ty);
            }
        }
        for (name, cv) in inputs {
            if !env.contains_key(name) {
                self.bind(&mut env, name.clone(), KVal::from_concrete(cv, false));
            }
        }
        self.exec_flat_body(file_id, body, &mut env, 0)
    }

    fn instantiate_class(&mut self, file_id: usize, cls_name: &str, depth: usize) -> KVal {
        let mut fields = HashMap::new();
        let mut tmp_env = Env::new();
        if let Some((cfid, cls)) = self.graph.resolve_class(file_id, cls_name) {
            let cgf = &self.graph.files[cfid];
            for f in &cls.fields {
                let line = cgf.line_of(f.span.start);
                let v = match f.init.as_ref() {
                    Some(expr) => self
                        .eval_expr(cfid, expr, line, &mut tmp_env, depth)
                        .unwrap_or(KVal::Unknown),
                    None => KVal::Unknown,
                };
                fields.insert(f.name.clone(), v);
            }
        }
        KVal::Obj {
            class_name: cls_name.to_string(),
            fields,
        }
    }

    fn check_pp(
        &mut self,
        file_id: usize,
        span: ironoak_hir::Span,
    ) -> Result<(u32, bool), Control> {
        let Some(gf) = self.graph.files.get(file_id) else {
            return Err(Control::Halted);
        };
        let line = gf.line_of(span.start);
        let pp = gf.pp_constraints(line);
        if preproc::pp_conflicts(&self.pp_committed, pp) {
            return Ok((line, false));
        }
        preproc::pp_commit(&mut self.pp_committed, pp);
        Ok((line, true))
    }

    fn exec_flat_body(
        &mut self,
        file_id: usize,
        stmts: &'a [HirStmt],
        env: &mut Env,
        depth: usize,
    ) -> Control {
        if stmts.is_empty() {
            return Control::Next;
        }
        let flat = compile_body(stmts);
        let mut pc = 0usize;
        let mut loop_stack: Vec<LoopFrame> = Vec::new();
        let mut try_stack: Vec<TryFrame> = Vec::new();
        let mut defers: Vec<&'a [HirStmt]> = Vec::new();
        let mut exit_ctrl = Control::Next;

        while pc < flat.ops.len() {
            if !self.tick() {
                return Control::Halted;
            }
            match &flat.ops[pc] {
                FlatOp::PpGuard { span, skip_pc } => {
                    let (_, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if active {
                        pc += 1;
                    } else {
                        pc = perform_jump(*skip_pc, &mut loop_stack, &mut try_stack);
                    }
                }
                FlatOp::ExecStmt(stmt) => {
                    let (line, active) = match self.check_pp(file_id, stmt.span()) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if !active {
                        pc += 1;
                        continue;
                    }
                    let ctrl = self.exec_simple_stmt(file_id, stmt, line, env, depth);
                    match ctrl {
                        Control::Next => pc += 1,
                        other => match dispatch_abrupt(
                            other,
                            self.spec.has_manual_memory,
                            &mut loop_stack,
                            &mut try_stack,
                        ) {
                            StepOutcome::Pc(next_pc) => pc = next_pc,
                            StepOutcome::Exit(c) => {
                                exit_ctrl = c;
                                break;
                            }
                        },
                    }
                }
                FlatOp::Jump { target, span } => {
                    if let Some(sp) = span {
                        let (_, active) = match self.check_pp(file_id, *sp) {
                            Ok(v) => v,
                            Err(c) => return c,
                        };
                        if !active {
                            pc += 1;
                            continue;
                        }
                    }
                    pc = perform_jump(*target, &mut loop_stack, &mut try_stack);
                }
                FlatOp::JumpLabel { label, span } => {
                    let (_, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if !active {
                        pc += 1;
                        continue;
                    }
                    if let Some(&target_pc) = flat.labels.get(label) {
                        pc = perform_jump(target_pc, &mut loop_stack, &mut try_stack);
                    } else {
                        return Control::Halted;
                    }
                }
                FlatOp::BranchIfFalse {
                    cond,
                    false_pc,
                    skip_pc,
                    span,
                } => {
                    let (line, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if !active {
                        pc = perform_jump(*skip_pc, &mut loop_stack, &mut try_stack);
                        continue;
                    }
                    match self.eval_expr(file_id, cond, line, env, depth) {
                        Ok(cv) => match cv.as_bool() {
                            Some(true) => pc += 1,
                            Some(false) => {
                                pc = perform_jump(*false_pc, &mut loop_stack, &mut try_stack);
                            }
                            // HARD GATE 1: Unknown branch condition HALTS & REJECTS proof!
                            None => return Control::Halted,
                        },
                        Err(ctrl) => match dispatch_abrupt(
                            ctrl,
                            self.spec.has_manual_memory,
                            &mut loop_stack,
                            &mut try_stack,
                        ) {
                            StepOutcome::Pc(next_pc) => pc = next_pc,
                            StepOutcome::Exit(c) => {
                                exit_ctrl = c;
                                break;
                            }
                        },
                    }
                }
                FlatOp::SwitchDispatch {
                    scrutinee,
                    arms,
                    default_pc,
                    end_pc,
                    span,
                } => {
                    let (line, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if !active {
                        pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                        continue;
                    }
                    let sv = match self.eval_expr(file_id, scrutinee, line, env, depth) {
                        Ok(v) => v,
                        Err(ctrl) => match dispatch_abrupt(
                            ctrl,
                            self.spec.has_manual_memory,
                            &mut loop_stack,
                            &mut try_stack,
                        ) {
                            StepOutcome::Pc(next_pc) => {
                                pc = next_pc;
                                continue;
                            }
                            StepOutcome::Exit(c) => {
                                exit_ctrl = c;
                                break;
                            }
                        },
                    };
                    if matches!(sv, KVal::Unknown) {
                        return Control::Halted;
                    }
                    match self.match_switch_arm(file_id, &sv, arms, line, env, depth) {
                        Ok(matched_pc) => {
                            let target_pc = matched_pc.unwrap_or(*default_pc);
                            pc = perform_jump(target_pc, &mut loop_stack, &mut try_stack);
                        }
                        Err(ctrl) => match dispatch_abrupt(
                            ctrl,
                            self.spec.has_manual_memory,
                            &mut loop_stack,
                            &mut try_stack,
                        ) {
                            StepOutcome::Pc(next_pc) => pc = next_pc,
                            StepOutcome::Exit(c) => {
                                exit_ctrl = c;
                                break;
                            }
                        },
                    }
                }
                FlatOp::LoopEnter {
                    loop_id,
                    start_pc,
                    end_pc,
                    pp_span,
                } => {
                    if let Some(sp) = pp_span {
                        let (_, active) = match self.check_pp(file_id, *sp) {
                            Ok(v) => v,
                            Err(c) => return c,
                        };
                        if !active {
                            pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                            continue;
                        }
                    }
                    if let Some(top) = loop_stack.last()
                        && top.loop_id == *loop_id
                    {
                        loop_stack.pop();
                    }
                    loop_stack.push(LoopFrame {
                        loop_id: *loop_id,
                        start_pc: *start_pc,
                        end_pc: *end_pc,
                        iters: 0,
                        for_in_items: None,
                        for_in_idx: 0,
                    });
                    pc += 1;
                }
                FlatOp::LoopCheck {
                    loop_id,
                    cond,
                    start_pc,
                    end_pc,
                } => {
                    let frame = match loop_stack.last_mut() {
                        Some(f) if f.loop_id == *loop_id => f,
                        _ => {
                            loop_stack.push(LoopFrame {
                                loop_id: *loop_id,
                                start_pc: *start_pc,
                                end_pc: *end_pc,
                                iters: 0,
                                for_in_items: None,
                                for_in_idx: 0,
                            });
                            loop_stack.last_mut().expect("pushed loop frame")
                        }
                    };
                    if frame.iters >= MAX_LOOP_ITERS || (cond.is_none() && frame.iters >= 1) {
                        pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                        continue;
                    }
                    frame.iters += 1;
                    if let Some(c_expr) = cond {
                        let cond_line = self.graph.files[file_id].line_of(c_expr.span().start);
                        match self.eval_expr(file_id, c_expr, cond_line, env, depth) {
                            Ok(v) => match v.as_bool() {
                                Some(true) => pc += 1,
                                Some(false) => {
                                    pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                                }
                                None => return Control::Halted,
                            },
                            Err(ctrl) => match dispatch_abrupt(
                                ctrl,
                                self.spec.has_manual_memory,
                                &mut loop_stack,
                                &mut try_stack,
                            ) {
                                StepOutcome::Pc(next_pc) => pc = next_pc,
                                StepOutcome::Exit(c) => {
                                    exit_ctrl = c;
                                    break;
                                }
                            },
                        }
                    } else {
                        pc += 1;
                    }
                }
                FlatOp::DoWhileCheck {
                    loop_id,
                    cond,
                    body_pc,
                    end_pc,
                } => {
                    let frame = match loop_stack.last_mut() {
                        Some(f) if f.loop_id == *loop_id => f,
                        _ => {
                            loop_stack.push(LoopFrame {
                                loop_id: *loop_id,
                                start_pc: *body_pc,
                                end_pc: *end_pc,
                                iters: 0,
                                for_in_items: None,
                                for_in_idx: 0,
                            });
                            loop_stack.last_mut().expect("pushed do-while frame")
                        }
                    };
                    frame.iters += 1;
                    if frame.iters >= MAX_LOOP_ITERS {
                        pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                        continue;
                    }
                    if let Some(c_expr) = cond {
                        let cond_line = self.graph.files[file_id].line_of(c_expr.span().start);
                        match self.eval_expr(file_id, c_expr, cond_line, env, depth) {
                            Ok(v) => match v.as_bool() {
                                Some(true) => {
                                    pc = perform_jump(*body_pc, &mut loop_stack, &mut try_stack);
                                }
                                Some(false) => {
                                    pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                                }
                                None => return Control::Halted,
                            },
                            Err(ctrl) => match dispatch_abrupt(
                                ctrl,
                                self.spec.has_manual_memory,
                                &mut loop_stack,
                                &mut try_stack,
                            ) {
                                StepOutcome::Pc(next_pc) => pc = next_pc,
                                StepOutcome::Exit(c) => {
                                    exit_ctrl = c;
                                    break;
                                }
                            },
                        }
                    } else {
                        pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                    }
                }
                FlatOp::ForInInit {
                    loop_id,
                    iter_expr,
                    start_pc,
                    end_pc,
                    span,
                    pp_span,
                } => {
                    let line = if let Some(sp) = pp_span {
                        let (l, active) = match self.check_pp(file_id, *sp) {
                            Ok(v) => v,
                            Err(c) => return c,
                        };
                        if !active {
                            pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                            continue;
                        }
                        l
                    } else {
                        self.graph.files[file_id].line_of(span.start)
                    };
                    let iter_v = match self.eval_expr(file_id, iter_expr, line, env, depth) {
                        Ok(v) => v,
                        Err(ctrl) => match dispatch_abrupt(
                            ctrl,
                            self.spec.has_manual_memory,
                            &mut loop_stack,
                            &mut try_stack,
                        ) {
                            StepOutcome::Pc(next_pc) => {
                                pc = next_pc;
                                continue;
                            }
                            StepOutcome::Exit(c) => {
                                exit_ctrl = c;
                                break;
                            }
                        },
                    };
                    let items: Vec<KVal> = match iter_v {
                        KVal::List(elems) => elems.into_iter().take(MAX_LOOP_ITERS).collect(),
                        KVal::Record(inner) => vec![*inner],
                        _ => {
                            pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                            continue;
                        }
                    };
                    if let Some(top) = loop_stack.last()
                        && top.loop_id == *loop_id
                    {
                        loop_stack.pop();
                    }
                    loop_stack.push(LoopFrame {
                        loop_id: *loop_id,
                        start_pc: *start_pc,
                        end_pc: *end_pc,
                        iters: 0,
                        for_in_items: Some(items),
                        for_in_idx: 0,
                    });
                    pc += 1;
                }
                FlatOp::ForInNext {
                    loop_id,
                    var_name,
                    end_pc,
                } => {
                    let next_item = if let Some(frame) = loop_stack.last_mut()
                        && frame.loop_id == *loop_id
                        && let Some(items) = frame.for_in_items.as_ref()
                        && frame.for_in_idx < items.len()
                    {
                        let item = items[frame.for_in_idx].clone();
                        frame.for_in_idx += 1;
                        Some(item)
                    } else {
                        None
                    };
                    if let Some(item) = next_item {
                        if let Some(vname) = var_name {
                            self.bind(env, (*vname).to_string(), item);
                        }
                        pc += 1;
                    } else {
                        pc = perform_jump(*end_pc, &mut loop_stack, &mut try_stack);
                    }
                }
                FlatOp::TryEnter {
                    try_id,
                    region_start_pc,
                    catch_pc,
                    finally_pc,
                    after_pc,
                    pp_span,
                } => {
                    if let Some(sp) = pp_span {
                        let (_, active) = match self.check_pp(file_id, *sp) {
                            Ok(v) => v,
                            Err(c) => return c,
                        };
                        if !active {
                            pc = perform_jump(*after_pc, &mut loop_stack, &mut try_stack);
                            continue;
                        }
                    }
                    try_stack.push(TryFrame {
                        try_id: *try_id,
                        region_start_pc: *region_start_pc,
                        catch_pc: *catch_pc,
                        finally_pc: *finally_pc,
                        after_pc: *after_pc,
                        phase: TryPhase::Body,
                        pending: None,
                    });
                    pc += 1;
                }
                FlatOp::TryBodyEnd { try_id, after_pc }
                | FlatOp::TryCatchEnd { try_id, after_pc } => {
                    if let Some(top) = try_stack.last_mut()
                        && top.try_id == *try_id
                    {
                        if top.phase != TryPhase::Finally
                            && let Some(fpc) = top.finally_pc
                        {
                            top.phase = TryPhase::Finally;
                            top.pending = None;
                            pc = fpc;
                        } else {
                            try_stack.pop();
                            pc = perform_jump(*after_pc, &mut loop_stack, &mut try_stack);
                        }
                    } else {
                        pc = perform_jump(*after_pc, &mut loop_stack, &mut try_stack);
                    }
                }
                FlatOp::TryFinallyEnd { try_id } => {
                    let pending = if let Some(top) = try_stack.last()
                        && top.try_id == *try_id
                    {
                        try_stack.pop().and_then(|f| f.pending)
                    } else {
                        None
                    };
                    match pending {
                        None => pc += 1,
                        Some(PendingExit::Jump(target_pc)) => {
                            pc = perform_jump(target_pc, &mut loop_stack, &mut try_stack);
                        }
                        Some(PendingExit::Control(ctrl)) => match dispatch_abrupt(
                            ctrl,
                            self.spec.has_manual_memory,
                            &mut loop_stack,
                            &mut try_stack,
                        ) {
                            StepOutcome::Pc(next_pc) => pc = next_pc,
                            StepOutcome::Exit(c) => {
                                exit_ctrl = c;
                                break;
                            }
                        },
                    }
                }
                FlatOp::PushDefer { body, span } => {
                    let (_, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if active {
                        defers.push(body);
                    }
                    pc += 1;
                }
                FlatOp::Return { value, span } => {
                    let (line, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if !active {
                        pc += 1;
                        continue;
                    }
                    let ctrl = match value {
                        None => Control::Return(KVal::Null),
                        Some(expr) => match self.eval_expr(file_id, expr, line, env, depth) {
                            Ok(v) => Control::Return(v),
                            Err(c) => c,
                        },
                    };
                    match dispatch_abrupt(
                        ctrl,
                        self.spec.has_manual_memory,
                        &mut loop_stack,
                        &mut try_stack,
                    ) {
                        StepOutcome::Pc(next_pc) => pc = next_pc,
                        StepOutcome::Exit(c) => {
                            exit_ctrl = c;
                            break;
                        }
                    }
                }
                FlatOp::Throw { span } => {
                    let (_, active) = match self.check_pp(file_id, *span) {
                        Ok(v) => v,
                        Err(c) => return c,
                    };
                    if !active {
                        pc += 1;
                        continue;
                    }
                    match dispatch_abrupt(
                        Control::Throw,
                        self.spec.has_manual_memory,
                        &mut loop_stack,
                        &mut try_stack,
                    ) {
                        StepOutcome::Pc(next_pc) => pc = next_pc,
                        StepOutcome::Exit(c) => {
                            exit_ctrl = c;
                            break;
                        }
                    }
                }
                FlatOp::Halt { span } => {
                    if let Some(sp) = span {
                        let (_, active) = match self.check_pp(file_id, *sp) {
                            Ok(v) => v,
                            Err(c) => return c,
                        };
                        if !active {
                            pc += 1;
                            continue;
                        }
                    }
                    return Control::Halted;
                }
            }
        }

        if matches!(
            exit_ctrl,
            Control::Next | Control::Return(_) | Control::Throw
        ) {
            while let Some(deferred_body) = defers.pop() {
                match self.exec_flat_body(file_id, deferred_body, env, depth) {
                    Control::Next | Control::Return(_) => {}
                    Control::Throw => {
                        if !matches!(exit_ctrl, Control::Throw) {
                            exit_ctrl = Control::Throw;
                        }
                    }
                    other @ (Control::Fault(_) | Control::Halted | Control::Exited) => {
                        return other;
                    }
                }
            }
        }

        exit_ctrl
    }

    fn match_switch_arm(
        &mut self,
        file_id: usize,
        sv: &KVal,
        arms: &[SwitchArmTarget<'a>],
        line: u32,
        env: &mut Env,
        depth: usize,
    ) -> Result<Option<usize>, Control> {
        for arm in arms {
            for pat in arm.patterns {
                let matched = match pat {
                    HirExpr::Range {
                        start,
                        end,
                        inclusive,
                        ..
                    } => {
                        if let Some(sv_int) = sv.as_int() {
                            let lo_ok = match start {
                                Some(se) => {
                                    let lv = self.eval_expr(file_id, se, line, env, depth)?;
                                    lv.as_int().is_some_and(|lo| sv_int >= lo)
                                }
                                None => true,
                            };
                            let hi_ok = match end {
                                Some(ee) => {
                                    let rv = self.eval_expr(file_id, ee, line, env, depth)?;
                                    rv.as_int().is_some_and(|hi| {
                                        if *inclusive {
                                            sv_int <= hi
                                        } else {
                                            sv_int < hi
                                        }
                                    })
                                }
                                None => true,
                            };
                            lo_ok && hi_ok
                        } else {
                            false
                        }
                    }
                    other => match self.eval_expr(file_id, other, line, env, depth) {
                        Ok(pv) => vals_equal(&pv, sv),
                        Err(Control::Halted) => return Err(Control::Halted),
                        Err(_) => false,
                    },
                };
                if matched {
                    return Ok(Some(arm.target_pc));
                }
            }
        }
        Ok(None)
    }

    fn exec_simple_stmt(
        &mut self,
        file_id: usize,
        stmt: &'a HirStmt,
        line: u32,
        env: &mut Env,
        depth: usize,
    ) -> Control {
        match stmt {
            HirStmt::VarDecl {
                target, ty, init, ..
            } => {
                let HirTarget::Ident(var) = target else {
                    return Control::Next;
                };
                let lang = self.graph.files[file_id].language;
                let mut parsed_ty = ty.as_deref().map(|t| parse_type(lang, t));
                if self.spec.has_manual_memory {
                    let fixed_len = parsed_ty
                        .as_ref()
                        .and_then(HirType::fixed_array_len)
                        .or_else(|| {
                            let line_txt = self.graph.files[file_id].line_text(line);
                            parse_c_fixed_array_len(line_txt, var)
                        });
                    if let Some(len) = fixed_len {
                        if let Some(ref mut ht) = parsed_ty
                            && ht.array_dims.is_empty()
                        {
                            ht.array_dims.push(Some(len));
                        }
                        let bid = self.alloc_block(BlockCapacity::Elements(len));
                        if let Some(HirExpr::List { elements, .. }) = init {
                            let limit = elements.len().min(len).min(MAX_BLOCK_ELEMENTS);
                            for (idx, elem_expr) in elements.iter().take(limit).enumerate() {
                                match self.eval_expr(file_id, elem_expr, line, env, depth) {
                                    Ok(v) => {
                                        self.heap[bid].elements.insert(idx, v);
                                    }
                                    Err(ctrl) => return ctrl,
                                }
                            }
                        }
                        self.bind_typed(env, var.clone(), KVal::Ptr(bid), parsed_ty);
                        return Control::Next;
                    }
                }
                if let Some(HirExpr::Cast { ty: cast_ty, .. }) = init
                    && parsed_ty.as_ref().is_none_or(|t| {
                        t.kind == HirTypeKind::Named
                            && t.pointer_depth == 0
                            && t.array_dims.is_empty()
                    })
                {
                    let ct = parse_type(lang, cast_ty);
                    if ct.pointer_depth > 0
                        || !ct.array_dims.is_empty()
                        || ct.kind != HirTypeKind::Named
                    {
                        parsed_ty = Some(ct);
                    }
                }
                if parsed_ty.as_ref().is_some_and(|t| t.is_reference)
                    && let Some(HirExpr::Ident {
                        name: target_name, ..
                    }) = init
                    && let Some(&target_cid) = env.get(target_name)
                {
                    env.insert(var.clone(), target_cid);
                    return Control::Next;
                }
                match init {
                    Some(expr) => {
                        if !env.contains_key(var) && parsed_ty.is_some() {
                            self.bind_typed(env, var.clone(), KVal::Unknown, parsed_ty.clone());
                        }
                        match self.eval_expr(file_id, expr, line, env, depth) {
                            Ok(mut v) => {
                                if self.spec.has_manual_memory
                                    && parsed_ty.as_ref().is_some_and(is_signed_i32_type)
                                    && let KVal::Int(i) = v
                                    && let Ok(i32v) = i32::try_from(i)
                                {
                                    v = KVal::SignedI32(i32v);
                                }
                                self.bind_typed(env, var.clone(), v, parsed_ty);
                                Control::Next
                            }
                            Err(ctrl) => ctrl,
                        }
                    }
                    None => {
                        let val = if self.spec.has_manual_memory
                            && parsed_ty.as_ref().is_some_and(HirType::is_primitive_scalar)
                            && !self.graph.files[file_id].line_text(line).contains('[')
                        {
                            KVal::Uninit
                        } else {
                            KVal::Unknown
                        };
                        self.bind_typed(env, var.clone(), val, parsed_ty);
                        Control::Next
                    }
                }
            }
            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => match self.eval_expr(file_id, value, line, env, depth) {
                Ok(rhs) => self.apply_assign(
                    AssignCtx {
                        file_id,
                        target,
                        op: *op,
                        rhs,
                        span: *span,
                        line,
                        depth,
                    },
                    env,
                ),
                Err(ctrl) => ctrl,
            },
            HirStmt::Expr { expr, .. } => match self.eval_expr(file_id, expr, line, env, depth) {
                Ok(_) => Control::Next,
                Err(ctrl) => ctrl,
            },
            _ => Control::Halted,
        }
    }

    fn apply_assign(&mut self, ac: AssignCtx<'a>, env: &mut Env) -> Control {
        let AssignCtx {
            file_id,
            target,
            op,
            rhs,
            span,
            line,
            depth,
        } = ac;
        match target {
            HirTarget::Ident(var) => {
                let gf = &self.graph.files[file_id];
                let span_txt = gf
                    .source
                    .get(span.start as usize..(span.end as usize).min(gf.source.len()))
                    .unwrap_or("")
                    .trim_start();
                if self.spec.has_manual_memory
                    && span_txt
                        .trim_start_matches(['(', ' ', '\t'])
                        .starts_with('*')
                {
                    let lhs = span_txt.split('=').next().unwrap_or(span_txt);
                    let deref_depth = lhs.bytes().filter(|&b| b == b'*').count().max(1);
                    let Some(mut target_ptr) = self.read_var(env, var).cloned() else {
                        return Control::Next;
                    };
                    for _ in 1..deref_depth {
                        let c = self.check_kval_deref(file_id, &target_ptr, var, line);
                        if !matches!(c, Control::Next) {
                            return c;
                        }
                        target_ptr = match target_ptr {
                            KVal::StackAddr(cid) => {
                                self.cells.get(cid).cloned().unwrap_or(KVal::Unknown)
                            }
                            KVal::Ptr(bid) => self
                                .heap
                                .get(bid)
                                .and_then(|b| b.elements.get(&0))
                                .cloned()
                                .unwrap_or(KVal::Unknown),
                            _ => KVal::Unknown,
                        };
                    }
                    let c = self.check_kval_deref(file_id, &target_ptr, var, line);
                    if !matches!(c, Control::Next) {
                        return c;
                    }
                    match target_ptr {
                        KVal::StackAddr(target_cid) => {
                            let new_val = if op == AssignOp::Assign {
                                rhs
                            } else if let Some(bin_op) = assign_to_bin_op(op) {
                                let cur =
                                    self.cells.get(target_cid).cloned().unwrap_or(KVal::Unknown);
                                match self.eval_binary_vals(file_id, bin_op, cur, rhs, line) {
                                    Ok(nv) => nv,
                                    Err(ctrl) => return ctrl,
                                }
                            } else {
                                return Control::Next;
                            };
                            if let Some(cell) = self.cells.get_mut(target_cid) {
                                *cell = new_val;
                            }
                        }
                        KVal::Ptr(bid) => {
                            let new_val = if op == AssignOp::Assign {
                                rhs
                            } else if let Some(bin_op) = assign_to_bin_op(op) {
                                let cur = self
                                    .heap
                                    .get(bid)
                                    .and_then(|b| b.elements.get(&0))
                                    .cloned()
                                    .unwrap_or(KVal::Unknown);
                                match self.eval_binary_vals(file_id, bin_op, cur, rhs, line) {
                                    Ok(nv) => nv,
                                    Err(ctrl) => return ctrl,
                                }
                            } else {
                                return Control::Next;
                            };
                            if let Some(block) = self.heap.get_mut(bid) {
                                block.elements.insert(0, new_val);
                            }
                        }
                        _ => {}
                    }
                    return Control::Next;
                }
                if op == AssignOp::Assign {
                    self.bind(env, var.clone(), rhs);
                    return Control::Next;
                }
                let cur = self.read_var(env, var).cloned().unwrap_or(KVal::Unknown);
                let Some(bin_op) = assign_to_bin_op(op) else {
                    return Control::Next;
                };
                match self.eval_binary_vals(file_id, bin_op, cur, rhs, line) {
                    Ok(nv) => {
                        self.bind(env, var.clone(), nv);
                        Control::Next
                    }
                    Err(ctrl) => ctrl,
                }
            }
            HirTarget::Field { base, field } => {
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && let Some(&cid) = env.get(name)
                    && let Some(cell) = self.cells.get_mut(cid)
                {
                    match cell {
                        KVal::Obj { fields, .. } => {
                            fields.insert(field.clone(), rhs);
                            return Control::Next;
                        }
                        KVal::Map(m) => {
                            m.insert(field.clone(), rhs);
                            return Control::Next;
                        }
                        _ => {}
                    }
                }
                if self.spec.has_manual_memory {
                    let bv = match self.eval_expr(file_id, base, line, env, depth) {
                        Ok(v) => v,
                        Err(ctrl) => return ctrl,
                    };
                    let label = deref_ident(base).unwrap_or_else(|| "*".to_string());
                    return self.check_kval_deref(file_id, &bv, &label, line);
                }
                Control::Next
            }
            HirTarget::Index { base, index } => {
                let idx_val = match self.eval_expr(file_id, index, line, env, depth) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                if idx_val
                    .as_str()
                    .is_some_and(axioms::is_rfc9110_location_header)
                    && let Some(url) = rhs.as_str()
                {
                    self.p1_obs.push(P1Observation {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::OpenRedirect,
                        value: url.to_string(),
                    });
                    return Control::Next;
                }
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && let Some(&cid) = env.get(name)
                {
                    if let Some(KVal::Map(m)) = self.cells.get_mut(cid)
                        && let Some(k) = idx_val.as_str()
                    {
                        m.insert(k.to_string(), rhs);
                        return Control::Next;
                    }
                    if let Some(KVal::List(elems)) = self.cells.get_mut(cid)
                        && let Some(i) = idx_val.as_int()
                        && let Ok(u) = usize::try_from(i)
                        && u < elems.len()
                    {
                        elems[u] = rhs;
                        return Control::Next;
                    }
                }
                let c = self.check_index_op(file_id, base, &idx_val, true, line, env);
                if !matches!(c, Control::Next) {
                    return c;
                }
                if let Ok(KVal::Ptr(bid)) = self.eval_expr(file_id, base, line, env, depth)
                    && let Some(i) = idx_val.as_int()
                    && let Ok(u) = usize::try_from(i)
                    && u < MAX_BLOCK_ELEMENTS
                {
                    let new_val = if op == AssignOp::Assign {
                        rhs
                    } else if let Some(bin_op) = assign_to_bin_op(op) {
                        let cur = self
                            .heap
                            .get(bid)
                            .and_then(|b| b.elements.get(&u))
                            .cloned()
                            .unwrap_or(KVal::Unknown);
                        match self.eval_binary_vals(file_id, bin_op, cur, rhs, line) {
                            Ok(nv) => nv,
                            Err(ctrl) => return ctrl,
                        }
                    } else {
                        return Control::Next;
                    };
                    if let Some(block) = self.heap.get_mut(bid) {
                        block.elements.insert(u, new_val);
                    }
                }
                Control::Next
            }
            _ => Control::Next,
        }
    }

    fn eval_expr(
        &mut self,
        file_id: usize,
        expr: &'a HirExpr,
        line: u32,
        env: &mut Env,
        depth: usize,
    ) -> Result<KVal, Control> {
        if !self.tick() || self.expr_depth >= MAX_EXPR_DEPTH {
            return Err(Control::Halted);
        }
        self.expr_depth += 1;
        let res = self.eval_expr_inner(file_id, expr, line, env, depth);
        self.expr_depth -= 1;
        res
    }

    fn eval_expr_inner(
        &mut self,
        file_id: usize,
        expr: &'a HirExpr,
        line: u32,
        env: &mut Env,
        depth: usize,
    ) -> Result<KVal, Control> {
        match expr {
            HirExpr::Lit { value, .. } => Ok(eval_literal(value)),
            HirExpr::Ident { name, .. } => {
                if let Some(tok) = axioms::parse_lang_literal_ident(name) {
                    return Ok(match tok {
                        LangLitToken::Null => KVal::Null,
                        LangLitToken::Bool(b) => KVal::Bool(b),
                    });
                }
                match self.read_var(env, name).cloned() {
                    Some(KVal::Uninit) => Err(Control::Fault(ConcreteFault {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::UninitRead,
                        summary: format!(
                            "Concrete HIR replay read uninitialized scalar `{name}` at line {line}"
                        ),
                        eval_detail: format!("uninit({name}) -> read({name})@L{line}"),
                    })),
                    Some(v) => Ok(v),
                    None => Ok(KVal::Unknown),
                }
            }
            HirExpr::AddressOf { expr: inner, .. } => {
                if let HirExpr::Ident { name, .. } = inner.as_ref() {
                    let cid = if let Some(&c) = env.get(name) {
                        if matches!(self.cells[c], KVal::Uninit) {
                            self.cells[c] = KVal::Unknown;
                        }
                        c
                    } else {
                        self.bind(env, name.clone(), KVal::Unknown)
                    };
                    return Ok(KVal::StackAddr(cid));
                }
                Ok(KVal::Unknown)
            }
            HirExpr::Deref { expr: inner, .. } => {
                let iv = self.eval_expr(file_id, inner, line, env, depth)?;
                if self.spec.has_manual_memory {
                    let label = deref_ident(inner).unwrap_or_else(|| "*".to_string());
                    let c = self.check_kval_deref(file_id, &iv, &label, line);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                match iv {
                    KVal::StackAddr(target_cid) => {
                        Ok(self.cells.get(target_cid).cloned().unwrap_or(KVal::Unknown))
                    }
                    KVal::Ptr(bid) => Ok(self
                        .heap
                        .get(bid)
                        .and_then(|b| b.elements.get(&0))
                        .cloned()
                        .unwrap_or(KVal::Unknown)),
                    _ => Ok(KVal::Unknown),
                }
            }
            HirExpr::Field { base, field, .. } => {
                let bv = self.eval_expr(file_id, base, line, env, depth)?;
                if self.spec.has_manual_memory {
                    let label = deref_ident(base).unwrap_or_else(|| "*".to_string());
                    let c = self.check_kval_deref(file_id, &bv, &label, line);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                Ok(match bv {
                    KVal::Record(inner) => KVal::Record(inner),
                    KVal::Obj { fields, .. } => fields.get(field).cloned().unwrap_or(KVal::Unknown),
                    KVal::Map(m) => m.get(field).cloned().unwrap_or(KVal::Unknown),
                    _ => KVal::Unknown,
                })
            }
            HirExpr::Index { base, index, .. } => {
                let idx_val = self.eval_expr(file_id, index, line, env, depth)?;
                let c = self.check_index_op(file_id, base, &idx_val, false, line, env);
                if !matches!(c, Control::Next) {
                    return Err(c);
                }
                let bv = self.eval_expr(file_id, base, line, env, depth)?;
                Ok(match bv {
                    KVal::Record(inner) => KVal::Record(inner),
                    KVal::Ptr(bid) => {
                        if let Some(i) = idx_val.as_int()
                            && let Ok(u) = usize::try_from(i)
                        {
                            self.heap
                                .get(bid)
                                .and_then(|b| b.elements.get(&u))
                                .cloned()
                                .unwrap_or(KVal::Unknown)
                        } else {
                            KVal::Unknown
                        }
                    }
                    KVal::Map(m) => idx_val
                        .as_str()
                        .and_then(|k| m.get(k).cloned())
                        .unwrap_or(KVal::Unknown),
                    KVal::List(elems) => {
                        if let Some(i) = idx_val.as_int() {
                            let len = elems.len() as i128;
                            let resolved = if i < 0 && self.spec.allows_negative_indexing {
                                len + i
                            } else {
                                i
                            };
                            elems
                                .get(resolved as usize)
                                .cloned()
                                .unwrap_or(KVal::Unknown)
                        } else {
                            KVal::Unknown
                        }
                    }
                    _ => KVal::Unknown,
                })
            }
            HirExpr::List { elements, .. } => {
                let mut vals = Vec::with_capacity(elements.len());
                for e in elements {
                    vals.push(self.eval_expr(file_id, e, line, env, depth)?);
                }
                Ok(KVal::List(vals))
            }
            HirExpr::Map { entries, .. } => {
                let mut map = HashMap::with_capacity(entries.len());
                for (k_expr, v_expr) in entries {
                    let vv = self.eval_expr(file_id, v_expr, line, env, depth)?;
                    if let Some(ke) = k_expr {
                        let kv = self.eval_expr(file_id, ke, line, env, depth)?;
                        if let Some(ks) = kv.as_str() {
                            map.insert(ks.to_string(), vv);
                        }
                    }
                }
                Ok(KVal::Map(map))
            }
            HirExpr::Template { parts, .. } => {
                let mut out = String::new();
                for p in parts {
                    match p {
                        HirTemplatePart::Literal(s) => out.push_str(s),
                        HirTemplatePart::Expr(sub) => {
                            let sv = self.eval_expr(file_id, sub, line, env, depth)?;
                            if let Some(s) = sv.as_str() {
                                out.push_str(s);
                            } else if let Some(i) = sv.as_int() {
                                out.push_str(&i.to_string());
                            } else if let KVal::Bool(b) = sv {
                                out.push_str(&b.to_string());
                            } else {
                                return Ok(KVal::Unknown);
                            }
                        }
                    }
                }
                Ok(KVal::Str(out))
            }
            HirExpr::Unary { op, operand, .. } => {
                let v = self.eval_expr(file_id, operand, line, env, depth)?;
                match op {
                    UnaryOp::Neg => match v {
                        KVal::Int(i) => Ok(KVal::Int(-i)),
                        KVal::SignedI32(i)
                            if matches!(
                                self.sem.signed_int_overflow,
                                IntOverflowBehavior::UndefinedBehavior | IntOverflowBehavior::Trap
                            ) =>
                        {
                            i.checked_neg().map(KVal::SignedI32).ok_or_else(|| {
                                self.overflow_fault(file_id, line, "-", 0, i128::from(i))
                            })
                        }
                        KVal::SignedI32(i) => Ok(KVal::Int(-i128::from(i))),
                        _ => Ok(KVal::Unknown),
                    },
                    UnaryOp::Not => Ok(v.as_bool().map_or(KVal::Unknown, |b| KVal::Bool(!b))),
                    UnaryOp::Plus => Ok(v),
                    UnaryOp::BitNot => Ok(v.as_int().map_or(KVal::Unknown, |i| KVal::Int(!i))),
                }
            }
            HirExpr::Binary {
                op, left, right, ..
            } => {
                if *op == BinOp::And {
                    let lv = self.eval_expr(file_id, left, line, env, depth)?;
                    return match lv.as_bool() {
                        Some(false) => Ok(KVal::Bool(false)),
                        Some(true) => self.eval_expr(file_id, right, line, env, depth),
                        None => Ok(KVal::Unknown),
                    };
                }
                if *op == BinOp::Or {
                    let lv = self.eval_expr(file_id, left, line, env, depth)?;
                    return match lv.as_bool() {
                        Some(true) => Ok(KVal::Bool(true)),
                        Some(false) => self.eval_expr(file_id, right, line, env, depth),
                        None => Ok(KVal::Unknown),
                    };
                }
                if *op == BinOp::NullCoalesce {
                    let lv = self.eval_expr(file_id, left, line, env, depth)?;
                    return match lv {
                        KVal::Null => self.eval_expr(file_id, right, line, env, depth),
                        KVal::Unknown => Ok(KVal::Unknown),
                        other => Ok(other),
                    };
                }
                let lv = self.eval_expr(file_id, left, line, env, depth)?;
                let rv = self.eval_expr(file_id, right, line, env, depth)?;
                self.eval_binary_vals(file_id, *op, lv, rv, line)
            }
            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                let cv = self.eval_expr(file_id, cond, line, env, depth)?;
                match cv.as_bool() {
                    Some(true) => self.eval_expr(file_id, then_expr, line, env, depth),
                    Some(false) => self.eval_expr(file_id, else_expr, line, env, depth),
                    None => Err(Control::Halted),
                }
            }
            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => {
                let rhs = self.eval_expr(file_id, value, line, env, depth)?;
                let c = self.apply_assign(
                    AssignCtx {
                        file_id,
                        target,
                        op: *op,
                        rhs: rhs.clone(),
                        span: *span,
                        line,
                        depth,
                    },
                    env,
                );
                if !matches!(c, Control::Next) {
                    return Err(c);
                }
                Ok(rhs)
            }
            HirExpr::Cast {
                expr: inner, ty, ..
            } => {
                let v = self.eval_expr(file_id, inner, line, env, depth)?;
                let lang = self.graph.files[file_id].language;
                let parsed = parse_type(lang, ty);
                if let KVal::SignedI32(i) = v
                    && !is_signed_i32_type(&parsed)
                {
                    return Ok(KVal::Int(i128::from(i)));
                }
                if parsed.is_primitive_scalar() && v.as_str().is_some() {
                    return Ok(match parsed.kind {
                        HirTypeKind::Bool => v.as_bool().map_or(KVal::Unknown, KVal::Bool),
                        HirTypeKind::SignedInt(_)
                        | HirTypeKind::UnsignedInt(_)
                        | HirTypeKind::Float(_) => {
                            let s = v.as_str().unwrap_or("").trim();
                            if let Ok(i) = s.parse::<i128>() {
                                KVal::Int(i)
                            } else if matches!(lang, "php" | "php_only") {
                                KVal::Int(0)
                            } else {
                                KVal::Unknown
                            }
                        }
                        _ => KVal::Unknown,
                    });
                }
                Ok(v)
            }
            HirExpr::SizeOf {
                operand,
                is_alignof,
                ..
            } => {
                let lang = self.graph.files[file_id].language;
                let resolved_ty = match operand {
                    SizeOfOperand::Type(ty_str) => {
                        let trimmed = ty_str.trim();
                        if trimmed.is_empty() {
                            None
                        } else {
                            let parsed = parse_type(lang, trimmed);
                            if parsed.kind == HirTypeKind::Named
                                && parsed.pointer_depth == 0
                                && parsed.array_dims.is_empty()
                                && let Some(&cid) = env.get(trimmed)
                            {
                                self.cell_types.get(cid).cloned().flatten()
                            } else {
                                Some(parsed)
                            }
                        }
                    }
                    SizeOfOperand::Expr(inner) => self.resolve_expr_type(file_id, env, inner),
                };
                let bytes = resolved_ty.as_ref().and_then(|ty| {
                    if *is_alignof {
                        type_align_size(ty)
                    } else {
                        type_byte_size(ty)
                    }
                });
                match bytes {
                    Some(n) => Ok(KVal::Int(n as i128)),
                    None => Ok(KVal::Unknown),
                }
            }
            HirExpr::Delete { expr: inner, .. } => {
                let val = self.eval_expr(file_id, inner, line, env, depth)?;
                if self.spec.has_manual_memory {
                    return self.dealloc_ptr(file_id, line, &val);
                }
                Ok(KVal::Null)
            }
            HirExpr::Range {
                start,
                end,
                inclusive,
                ..
            } => {
                let lo = match start {
                    Some(se) => {
                        let sv = self.eval_expr(file_id, se, line, env, depth)?;
                        let Some(i) = sv.as_int() else {
                            return Ok(KVal::Unknown);
                        };
                        i
                    }
                    None => 0,
                };
                let Some(ee) = end else {
                    return Ok(KVal::Unknown);
                };
                let ev = self.eval_expr(file_id, ee, line, env, depth)?;
                let Some(hi) = ev.as_int() else {
                    return Ok(KVal::Unknown);
                };
                if lo > hi || (!*inclusive && lo >= hi) {
                    return Ok(KVal::List(Vec::new()));
                }
                let mut vals = Vec::new();
                let mut cur = lo;
                while vals.len() < MAX_LOOP_ITERS {
                    if *inclusive {
                        if cur > hi {
                            break;
                        }
                    } else if cur >= hi {
                        break;
                    }
                    vals.push(KVal::Int(cur));
                    match cur.checked_add(1) {
                        Some(next) => cur = next,
                        None => break,
                    }
                }
                Ok(KVal::List(vals))
            }
            HirExpr::Slice {
                base,
                start,
                end,
                step,
                ..
            } => {
                let bv = self.eval_expr(file_id, base, line, env, depth)?;
                let step_u = match step {
                    Some(ste) => {
                        let v = self.eval_expr(file_id, ste, line, env, depth)?;
                        if matches!(v, KVal::Null) {
                            1usize
                        } else {
                            let Some(st) = v.as_int() else {
                                return Ok(KVal::Unknown);
                            };
                            if st <= 0 {
                                return Ok(KVal::Unknown);
                            }
                            let Ok(u) = usize::try_from(st) else {
                                return Ok(KVal::Unknown);
                            };
                            u
                        }
                    }
                    None => 1usize,
                };
                let resolve_bound = |this: &mut Self,
                                     bound: Option<&'a HirExpr>,
                                     len: usize,
                                     default_val: usize,
                                     env: &mut Env|
                 -> Result<Option<usize>, Control> {
                    let Some(be) = bound else {
                        return Ok(Some(default_val));
                    };
                    let v = this.eval_expr(file_id, be, line, env, depth)?;
                    if matches!(v, KVal::Null) {
                        return Ok(Some(default_val));
                    }
                    let Some(i) = v.as_int() else {
                        return Ok(None);
                    };
                    let len_i = len as i128;
                    let resolved = if i < 0 && this.spec.allows_negative_indexing {
                        len_i + i
                    } else {
                        i
                    };
                    Ok(Some(resolved.clamp(0, len_i) as usize))
                };
                match bv {
                    KVal::List(elems) => {
                        let len = elems.len();
                        let Some(lo) = resolve_bound(self, start.as_deref(), len, 0, env)? else {
                            return Ok(KVal::Unknown);
                        };
                        let Some(hi) = resolve_bound(self, end.as_deref(), len, len, env)? else {
                            return Ok(KVal::Unknown);
                        };
                        if lo >= hi {
                            return Ok(KVal::List(Vec::new()));
                        }
                        let sliced: Vec<KVal> =
                            elems[lo..hi].iter().step_by(step_u).cloned().collect();
                        Ok(KVal::List(sliced))
                    }
                    KVal::Str(s) => {
                        let chars: Vec<char> = s.chars().collect();
                        let len = chars.len();
                        let Some(lo) = resolve_bound(self, start.as_deref(), len, 0, env)? else {
                            return Ok(KVal::Unknown);
                        };
                        let Some(hi) = resolve_bound(self, end.as_deref(), len, len, env)? else {
                            return Ok(KVal::Unknown);
                        };
                        if lo >= hi {
                            return Ok(KVal::Str(String::new()));
                        }
                        let sliced: String = chars[lo..hi].iter().step_by(step_u).collect();
                        Ok(KVal::Str(sliced))
                    }
                    KVal::Record(inner) => {
                        if let Some(s) = inner.as_str() {
                            let chars: Vec<char> = s.chars().collect();
                            let len = chars.len();
                            let Some(lo) = resolve_bound(self, start.as_deref(), len, 0, env)?
                            else {
                                return Ok(KVal::Unknown);
                            };
                            let Some(hi) = resolve_bound(self, end.as_deref(), len, len, env)?
                            else {
                                return Ok(KVal::Unknown);
                            };
                            if lo >= hi {
                                return Ok(KVal::Str(String::new()));
                            }
                            let sliced: String = chars[lo..hi].iter().step_by(step_u).collect();
                            Ok(KVal::Str(sliced))
                        } else {
                            Ok(KVal::Unknown)
                        }
                    }
                    _ => Ok(KVal::Unknown),
                }
            }
            HirExpr::Await { expr: inner, .. } => self.eval_expr(file_id, inner, line, env, depth),
            HirExpr::Comma { exprs, .. } => {
                let mut last = KVal::Null;
                for e in exprs {
                    last = self.eval_expr(file_id, e, line, env, depth)?;
                }
                Ok(last)
            }
            HirExpr::Call {
                callee,
                args,
                is_new,
                ..
            } => {
                if *is_new {
                    let leaf = callee_leaf(callee);
                    if self.graph.resolve_class(file_id, leaf).is_some() {
                        return Ok(self.instantiate_class(file_id, leaf, depth));
                    }
                    if self.spec.has_manual_memory {
                        let bid = self.alloc_block(BlockCapacity::Unknown);
                        return Ok(KVal::Ptr(bid));
                    }
                    return Ok(KVal::Unknown);
                }
                self.eval_call(file_id, callee, args, line, env, depth)
            }
            _ => Ok(KVal::Unknown),
        }
    }

    fn eval_binary_vals(
        &self,
        file_id: usize,
        op: BinOp,
        lv: KVal,
        rv: KVal,
        line: u32,
    ) -> Result<KVal, Control> {
        match op {
            BinOp::Concat => {
                if let (Some(a), Some(b)) = (lv.as_str(), rv.as_str()) {
                    return Ok(KVal::Str(format!("{a}{b}")));
                }
                if let (Some(a), Some(b)) = (lv.as_str(), rv.as_int()) {
                    return Ok(KVal::Str(format!("{a}{b}")));
                }
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_str()) {
                    return Ok(KVal::Str(format!("{a}{b}")));
                }
                Ok(KVal::Unknown)
            }
            BinOp::Add => {
                let lang = self.graph.files[file_id].language;
                let is_php = matches!(lang, "php" | "php_only");
                if !is_php {
                    if let (Some(a), Some(b)) = (lv.as_str(), rv.as_str()) {
                        return Ok(KVal::Str(format!("{a}{b}")));
                    }
                    if matches!(
                        lang,
                        "javascript" | "typescript" | "java" | "csharp" | "kotlin"
                    ) {
                        if let (Some(a), Some(b)) = (lv.as_str(), rv.as_int()) {
                            return Ok(KVal::Str(format!("{a}{b}")));
                        }
                        if let (Some(a), Some(b)) = (lv.as_int(), rv.as_str()) {
                            return Ok(KVal::Str(format!("{a}{b}")));
                        }
                    }
                } else if lv.as_str().is_some() || rv.as_str().is_some() {
                    let a = lv
                        .as_int()
                        .or_else(|| lv.as_str().map(|s| s.trim().parse::<i128>().unwrap_or(0)));
                    let b = rv
                        .as_int()
                        .or_else(|| rv.as_str().map(|s| s.trim().parse::<i128>().unwrap_or(0)));
                    return Ok(match (a, b) {
                        (Some(x), Some(y)) => x.checked_add(y).map_or(KVal::Unknown, KVal::Int),
                        _ => KVal::Unknown,
                    });
                }
                if matches!(
                    self.sem.signed_int_overflow,
                    IntOverflowBehavior::UndefinedBehavior | IntOverflowBehavior::Trap
                ) && (matches!(lv, KVal::SignedI32(_)) || matches!(rv, KVal::SignedI32(_)))
                    && let (Some(a), Some(b)) = (lv.as_int(), rv.as_int())
                {
                    let sum = a + b;
                    if sum < i128::from(i32::MIN) || sum > i128::from(i32::MAX) {
                        return Err(self.overflow_fault(file_id, line, "+", a, b));
                    }
                    return Ok(KVal::SignedI32(sum as i32));
                }
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_int()) {
                    return Ok(a.checked_add(b).map_or(KVal::Unknown, KVal::Int));
                }
                Ok(KVal::Unknown)
            }
            BinOp::Sub => {
                if matches!(
                    self.sem.signed_int_overflow,
                    IntOverflowBehavior::UndefinedBehavior | IntOverflowBehavior::Trap
                ) && (matches!(lv, KVal::SignedI32(_)) || matches!(rv, KVal::SignedI32(_)))
                    && let (Some(a), Some(b)) = (lv.as_int(), rv.as_int())
                {
                    let diff = a - b;
                    if diff < i128::from(i32::MIN) || diff > i128::from(i32::MAX) {
                        return Err(self.overflow_fault(file_id, line, "-", a, b));
                    }
                    return Ok(KVal::SignedI32(diff as i32));
                }
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_int()) {
                    return Ok(a.checked_sub(b).map_or(KVal::Unknown, KVal::Int));
                }
                Ok(KVal::Unknown)
            }
            BinOp::Mul => {
                if matches!(
                    self.sem.signed_int_overflow,
                    IntOverflowBehavior::UndefinedBehavior | IntOverflowBehavior::Trap
                ) && (matches!(lv, KVal::SignedI32(_)) || matches!(rv, KVal::SignedI32(_)))
                    && let (Some(a), Some(b)) = (lv.as_int(), rv.as_int())
                {
                    let prod = a.checked_mul(b);
                    match prod {
                        Some(p) if p >= i128::from(i32::MIN) && p <= i128::from(i32::MAX) => {
                            return Ok(KVal::SignedI32(p as i32));
                        }
                        _ => return Err(self.overflow_fault(file_id, line, "*", a, b)),
                    }
                }
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_int()) {
                    return Ok(a.checked_mul(b).map_or(KVal::Unknown, KVal::Int));
                }
                Ok(KVal::Unknown)
            }
            BinOp::Div | BinOp::Mod => {
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_int()) {
                    if b == 0 {
                        if self.spec.has_div_by_zero_trap {
                            return Err(Control::Fault(ConcreteFault {
                                file: self.graph.files[file_id].path.clone(),
                                line,
                                kind: ViolationKind::DivisionByZero,
                                summary: format!(
                                    "Concrete HIR replay executed division by zero: {a} / 0"
                                ),
                                eval_detail: format!("{a} / 0"),
                            }));
                        }
                        return Ok(KVal::Unknown);
                    }
                    let res = if op == BinOp::Div { a / b } else { a % b };
                    return Ok(KVal::Int(res));
                }
                Ok(KVal::Unknown)
            }
            BinOp::BitAnd => Ok(match (self.as_int_or_bool(&lv), self.as_int_or_bool(&rv)) {
                (Some(a), Some(b)) => KVal::Int(a & b),
                _ => KVal::Unknown,
            }),
            BinOp::BitOr => Ok(match (self.as_int_or_bool(&lv), self.as_int_or_bool(&rv)) {
                (Some(a), Some(b)) => KVal::Int(a | b),
                _ => KVal::Unknown,
            }),
            BinOp::BitXor => Ok(match (self.as_int_or_bool(&lv), self.as_int_or_bool(&rv)) {
                (Some(a), Some(b)) => KVal::Int(a ^ b),
                _ => KVal::Unknown,
            }),
            BinOp::Shl => Ok(match (lv.as_int(), rv.as_int()) {
                (Some(a), Some(b)) if (0..64).contains(&b) => KVal::Int(a << (b as u32)),
                _ => KVal::Unknown,
            }),
            BinOp::Shr => Ok(match (lv.as_int(), rv.as_int()) {
                (Some(a), Some(b)) if (0..64).contains(&b) => KVal::Int(a >> (b as u32)),
                _ => KVal::Unknown,
            }),
            BinOp::Eq | BinOp::Is => Ok(match (&lv, &rv) {
                (KVal::Unknown, _) | (_, KVal::Unknown) => KVal::Unknown,
                _ => KVal::Bool(vals_equal(&lv, &rv)),
            }),
            BinOp::Ne | BinOp::IsNot => Ok(match (&lv, &rv) {
                (KVal::Unknown, _) | (_, KVal::Unknown) => KVal::Unknown,
                _ => KVal::Bool(!vals_equal(&lv, &rv)),
            }),
            BinOp::In | BinOp::NotIn => {
                let negate = op == BinOp::NotIn;
                if let (Some(needle), Some(haystack)) = (lv.as_str(), rv.as_str()) {
                    let found = haystack.contains(needle);
                    return Ok(KVal::Bool(if negate { !found } else { found }));
                }
                match &rv {
                    KVal::List(elems) => {
                        if matches!(lv, KVal::Unknown) {
                            return Ok(KVal::Unknown);
                        }
                        if elems
                            .iter()
                            .any(|e| !matches!(e, KVal::Unknown) && vals_equal(&lv, e))
                        {
                            return Ok(KVal::Bool(!negate));
                        }
                        if elems.iter().any(|e| matches!(e, KVal::Unknown)) {
                            return Ok(KVal::Unknown);
                        }
                        Ok(KVal::Bool(negate))
                    }
                    KVal::Map(m) => {
                        let Some(key) = lv.as_str() else {
                            return Ok(KVal::Unknown);
                        };
                        let found = m.contains_key(key);
                        Ok(KVal::Bool(if negate { !found } else { found }))
                    }
                    _ => Ok(KVal::Unknown),
                }
            }
            BinOp::NullCoalesce => Ok(match lv {
                KVal::Null => rv,
                KVal::Unknown => KVal::Unknown,
                other => other,
            }),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_int()) {
                    let ans = match op {
                        BinOp::Lt => a < b,
                        BinOp::Le => a <= b,
                        BinOp::Gt => a > b,
                        BinOp::Ge => a >= b,
                        _ => false,
                    };
                    return Ok(KVal::Bool(ans));
                }
                Ok(KVal::Unknown)
            }
            _ => Ok(KVal::Unknown),
        }
    }

    fn bind_call_params(
        &mut self,
        ctx: CallBindCtx<'a>,
        caller_env: &mut Env,
        sub_env: &mut Env,
        fresh_cells: bool,
    ) -> Result<(), Control> {
        let callee_lang = self.graph.files[ctx.callee_fid].language;
        let mut pos_params = ctx
            .params
            .iter()
            .filter(|p| !(ctx.skip_receiver && axioms::is_receiver_ident(&p.name)));
        for a in ctx.args {
            if let Some(ref kw) = a.name {
                let v =
                    self.eval_expr(ctx.caller_fid, &a.value, ctx.line, caller_env, ctx.depth)?;
                let ty = ctx
                    .params
                    .iter()
                    .find(|p| p.name == *kw)
                    .and_then(|p| p.parsed_type(callee_lang));
                if fresh_cells {
                    let cid = self.alloc_cell(v);
                    self.cell_types[cid] = ty;
                    sub_env.insert(kw.clone(), cid);
                } else {
                    self.bind_typed(sub_env, kw.clone(), v, ty);
                }
                continue;
            }
            if let Some(p) = pos_params.next() {
                let is_alias = matches!(
                    p.mode,
                    HirParamMode::ByRef | HirParamMode::ByMutRef | HirParamMode::Out
                );
                if is_alias
                    && let HirExpr::Ident { name, .. } = &a.value
                    && let Some(&caller_cid) = caller_env.get(name)
                {
                    if matches!(p.mode, HirParamMode::ByMutRef | HirParamMode::Out)
                        && matches!(self.cells[caller_cid], KVal::Uninit)
                    {
                        self.cells[caller_cid] = KVal::Unknown;
                    }
                    sub_env.insert(p.name.clone(), caller_cid);
                    if self.cell_types[caller_cid].is_none() {
                        self.cell_types[caller_cid] = p.parsed_type(callee_lang);
                    }
                    continue;
                }
                let mut v =
                    self.eval_expr(ctx.caller_fid, &a.value, ctx.line, caller_env, ctx.depth)?;
                let param_ty = p.parsed_type(callee_lang).or_else(|| {
                    if let HirExpr::Ident { name, .. } = &a.value {
                        caller_env
                            .get(name)
                            .and_then(|&cid| self.cell_types.get(cid).cloned().flatten())
                    } else {
                        None
                    }
                });
                if self.spec.has_manual_memory
                    && param_ty.as_ref().is_some_and(is_signed_i32_type)
                    && let KVal::Int(i) = v
                    && let Ok(i32v) = i32::try_from(i)
                {
                    v = KVal::SignedI32(i32v);
                }
                if fresh_cells {
                    let cid = self.alloc_cell(v);
                    self.cell_types[cid] = param_ty;
                    sub_env.insert(p.name.clone(), cid);
                } else {
                    self.bind_typed(sub_env, p.name.clone(), v, param_ty);
                }
            } else {
                let _ =
                    self.eval_expr(ctx.caller_fid, &a.value, ctx.line, caller_env, ctx.depth)?;
            }
        }
        Ok(())
    }

    fn dealloc_ptr(&mut self, file_id: usize, line: u32, val: &KVal) -> Result<KVal, Control> {
        match val {
            KVal::Null => Ok(KVal::Null),
            KVal::Ptr(bid) => {
                if let Some(block) = self.heap.get_mut(*bid) {
                    if let HeapState::Freed(first_line) = block.state {
                        return Err(Control::Fault(ConcreteFault {
                            file: self.graph.files[file_id].path.clone(),
                            line,
                            kind: ViolationKind::DoubleFree,
                            summary: format!(
                                "Concrete HIR replay double-freed block #{bid} (freed at L{first_line}, again at L{line})"
                            ),
                            eval_detail: format!(
                                "free(blk#{bid})@L{first_line} -> free(blk#{bid})@L{line}"
                            ),
                        }));
                    }
                    block.state = HeapState::Freed(line);
                }
                Ok(KVal::Null)
            }
            _ => Ok(KVal::Null),
        }
    }

    fn eval_call(
        &mut self,
        file_id: usize,
        callee: &'a HirExpr,
        args: &'a [HirArg],
        line: u32,
        env: &mut Env,
        depth: usize,
    ) -> Result<KVal, Control> {
        let leaf = callee_leaf(callee);
        let is_method = matches!(callee, HirExpr::Field { .. });

        // 0. ISO C `exit` (irreducible noreturn)
        if self.spec.has_manual_memory && axioms::is_c_exit(leaf) && !is_method {
            for a in args {
                let _ = self.eval_expr(file_id, &a.value, line, env, depth)?;
            }
            return Err(Control::Exited);
        }

        // 0b. Direct closure invocation (e.g. Go `defer func() { ... }()`, JS IIFE)
        if depth < MAX_CALL_DEPTH
            && let HirExpr::Closure { params, body, .. } = callee
        {
            let mut sub_env = env.clone();
            self.bind_call_params(
                CallBindCtx {
                    caller_fid: file_id,
                    callee_fid: file_id,
                    params: params.as_slice(),
                    args,
                    skip_receiver: false,
                    line,
                    depth,
                },
                env,
                &mut sub_env,
                true,
            )?;
            return match self.exec_flat_body(file_id, body.as_slice(), &mut sub_env, depth + 1) {
                Control::Return(rv) => Ok(rv),
                Control::Next => Ok(KVal::Null),
                other => Err(other),
            };
        }

        // 1a. REAL REPO FUNCTION CALL (same-file or unambiguous cross-file HIR replay)
        if depth < MAX_CALL_DEPTH
            && let HirExpr::Ident { name, .. } = callee
            && let Some((callee_fid, callee_fn)) = self.graph.resolve_fn(file_id, name)
        {
            let mut sub_env = Env::new();
            self.bind_call_params(
                CallBindCtx {
                    caller_fid: file_id,
                    callee_fid,
                    params: callee_fn.params.as_slice(),
                    args,
                    skip_receiver: false,
                    line,
                    depth,
                },
                env,
                &mut sub_env,
                false,
            )?;
            return match self.exec_flat_body(
                callee_fid,
                callee_fn.body.as_slice(),
                &mut sub_env,
                depth + 1,
            ) {
                Control::Return(rv) => Ok(rv),
                Control::Next => Ok(KVal::Null),
                other => Err(other),
            };
        }

        let recv_cell_id = if let HirExpr::Field { base, .. } = callee
            && let HirExpr::Ident { name, .. } = base.as_ref()
        {
            env.get(name).copied()
        } else {
            None
        };
        let recv_val = if let HirExpr::Field { base, .. } = callee {
            self.eval_expr(file_id, base, line, env, depth)?
        } else {
            KVal::Unknown
        };

        // 1b. REAL REPO METHOD CALL (same-class, `this.m(...)`, `obj.m(...)`, or cross-file)
        if depth < MAX_CALL_DEPTH && is_method {
            let class_hint = match &recv_val {
                KVal::Obj { class_name, .. } => Some(class_name.as_str()),
                _ => None,
            };
            if let Some((callee_fid, cls_name, callee_m)) =
                self.graph.resolve_method(file_id, class_hint, leaf)
            {
                let mut sub_env = Env::new();
                if let Some(rcid) = recv_cell_id {
                    sub_env.insert("this".to_string(), rcid);
                    sub_env.insert("self".to_string(), rcid);
                } else {
                    let obj = match &recv_val {
                        KVal::Obj { .. } => recv_val.clone(),
                        _ => self.instantiate_class(callee_fid, &cls_name, depth + 1),
                    };
                    let rcid = self.alloc_cell(obj);
                    sub_env.insert("this".to_string(), rcid);
                    sub_env.insert("self".to_string(), rcid);
                }
                self.bind_call_params(
                    CallBindCtx {
                        caller_fid: file_id,
                        callee_fid,
                        params: callee_m.params.as_slice(),
                        args,
                        skip_receiver: true,
                        line,
                        depth,
                    },
                    env,
                    &mut sub_env,
                    false,
                )?;
                return match self.exec_flat_body(
                    callee_fid,
                    callee_m.body.as_slice(),
                    &mut sub_env,
                    depth + 1,
                ) {
                    Control::Return(rv) => Ok(rv),
                    Control::Next => Ok(KVal::Null),
                    other => Err(other),
                };
            }
        }

        let is_c_alloc_or_free =
            self.spec.has_manual_memory && (axioms::is_c_malloc(leaf) || axioms::is_c_free(leaf));
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args {
            if self.spec.has_manual_memory
                && !is_c_alloc_or_free
                && let HirExpr::Ident { name, .. } = &a.value
                && let Some(&cid) = env.get(name)
                && matches!(self.cells.get(cid), Some(KVal::Uninit))
            {
                // In C/C++, unknown external calls or preprocessor macros may take
                // an uninitialized lvalue by name and initialize it without `&`.
                self.cells[cid] = KVal::Unknown;
                arg_vals.push(KVal::Unknown);
                continue;
            }
            arg_vals.push(self.eval_expr(file_id, &a.value, line, env, depth)?);
        }

        // 2. ISO C irreducible heap allocator/deallocator (`malloc`, `free`)
        if self.spec.has_manual_memory {
            if axioms::is_c_malloc(leaf) {
                let idx = self.alloc_count;
                self.alloc_count += 1;
                if self.fail_alloc_at == Some(idx) {
                    return Ok(KVal::Null);
                }
                let capacity = match arg_vals
                    .first()
                    .and_then(KVal::as_int)
                    .and_then(|n| usize::try_from(n).ok())
                {
                    Some(bytes) => BlockCapacity::Bytes(bytes),
                    None => BlockCapacity::Unknown,
                };
                let bid = self.alloc_block(capacity);
                return Ok(KVal::Ptr(bid));
            }
            if axioms::is_c_free(leaf) {
                if let Some(val) = arg_vals.first() {
                    return self.dealloc_ptr(file_id, line, val);
                }
                return Ok(KVal::Null);
            }
        }

        // 3. RFC 9110 `Location` header setter (2-arg call with literal `"Location"` key)
        let file_path = self.graph.files[file_id].path.clone();
        if positional_kval(args, &arg_vals, 0)
            .and_then(KVal::as_str)
            .is_some_and(axioms::is_rfc9110_location_header)
            && let Some(url) = positional_kval(args, &arg_vals, 1).and_then(KVal::as_str)
        {
            self.p1_obs.push(P1Observation {
                file: file_path.clone(),
                line,
                kind: ViolationKind::OpenRedirect,
                value: url.to_string(),
            });
            return Ok(KVal::Unknown);
        }

        // 4. GRAMMAR-INFERRED EXTERNAL SINKS (ZERO API NAMES!)
        // Verified strictly by Ironoak's real SQL & HTML parsers on concrete strings.
        if let Some(s) = positional_kval(args, &arg_vals, 0).and_then(KVal::as_str) {
            if is_concrete_sql_statement(s) {
                self.p1_obs.push(P1Observation {
                    file: file_path.clone(),
                    line,
                    kind: ViolationKind::SqlInjection,
                    value: s.to_string(),
                });
            }
            if contains_concrete_html_markup(s) {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::CrossSiteScripting,
                    value: s.to_string(),
                });
            }
        }

        // 5. External record accessor (opaque entry parameter reads like `req.get("k")`)
        if let KVal::Record(inner) = &recv_val
            && args.len() <= 2
        {
            return Ok(KVal::Record(inner.clone()));
        }

        Ok(KVal::Unknown)
    }

    fn as_int_or_bool(&self, v: &KVal) -> Option<i128> {
        if self.spec.has_manual_memory
            && let KVal::Bool(b) = v
        {
            return Some(i128::from(*b));
        }
        v.as_int()
    }

    fn check_kval_deref(&self, file_id: usize, val: &KVal, label: &str, line: u32) -> Control {
        let path = self.graph.files[file_id].path.clone();
        match val {
            KVal::Null if self.spec.null_deref_is_corruption => Control::Fault(ConcreteFault {
                file: path,
                line,
                kind: ViolationKind::NullDeref,
                summary: format!(
                    "Concrete HIR replay dereferenced NULL pointer `{label}` at line {line}"
                ),
                eval_detail: format!("{label}=NULL -> *{label}@L{line}"),
            }),
            KVal::Ptr(bid) => {
                if let Some(block) = self.heap.get(*bid)
                    && let HeapState::Freed(free_line) = block.state
                {
                    return Control::Fault(ConcreteFault {
                        file: path,
                        line,
                        kind: ViolationKind::UseAfterFree,
                        summary: format!(
                            "Concrete HIR replay dereferenced freed `{label}` (freed at L{free_line}, used at L{line})"
                        ),
                        eval_detail: format!("free({label})@L{free_line} -> *{label}@L{line}"),
                    });
                }
                Control::Next
            }
            _ => Control::Next,
        }
    }

    fn check_ptr_deref(&self, file_id: usize, var: &str, line: u32, env: &Env) -> Control {
        let Some(v) = self.read_var(env, var) else {
            return Control::Next;
        };
        self.check_kval_deref(file_id, v, var, line)
    }

    fn resolve_expr_type(&self, file_id: usize, env: &Env, expr: &HirExpr) -> Option<HirType> {
        match expr {
            HirExpr::Ident { name, .. } => env
                .get(name)
                .and_then(|&cid| self.cell_types.get(cid).cloned().flatten()),
            HirExpr::Deref { expr: inner, .. } => self
                .resolve_expr_type(file_id, env, inner)
                .and_then(|t| deref_type(&t)),
            HirExpr::Index { base, .. } => self
                .resolve_expr_type(file_id, env, base)
                .and_then(|t| deref_type(&t)),
            HirExpr::Cast { ty, .. } => {
                let lang = self.graph.files[file_id].language;
                Some(parse_type(lang, ty))
            }
            _ => None,
        }
    }

    fn ptr_element_capacity(
        &self,
        file_id: usize,
        env: &Env,
        base: &HirExpr,
        bid: usize,
    ) -> Option<usize> {
        let block = self.heap.get(bid)?;
        match block.capacity {
            BlockCapacity::Elements(len) => Some(len),
            BlockCapacity::Bytes(byte_cap) => {
                let base_ty = self.resolve_expr_type(file_id, env, base)?;
                let elem_ty = deref_type(&base_ty)?;
                let elem_size = type_byte_size(&elem_ty)?;
                if elem_size == 0 {
                    return None;
                }
                Some(byte_cap / elem_size)
            }
            BlockCapacity::Unknown => None,
        }
    }

    fn check_index_op(
        &self,
        file_id: usize,
        base: &HirExpr,
        idx_val: &KVal,
        is_write: bool,
        line: u32,
        env: &Env,
    ) -> Control {
        let Some(var) = deref_ident(base) else {
            return Control::Next;
        };
        if self.spec.has_manual_memory {
            let c = self.check_ptr_deref(file_id, &var, line, env);
            if !matches!(c, Control::Next) {
                return c;
            }
        }
        let Some(idx) = idx_val.as_int() else {
            return Control::Next;
        };
        let cap = if let HirExpr::Ident { name, .. } = base {
            match self.read_var(env, name) {
                Some(KVal::Ptr(bid)) => self.ptr_element_capacity(file_id, env, base, *bid),
                Some(KVal::List(v)) => Some(v.len()),
                _ => None,
            }
        } else {
            None
        };
        let Some(capacity) = cap else {
            return Control::Next;
        };
        let cap_i = capacity as i128;
        let resolved = if idx < 0 && self.spec.allows_negative_indexing {
            cap_i + idx
        } else {
            idx
        };
        if resolved >= 0 && resolved < cap_i {
            return Control::Next;
        }
        let kind = if is_write {
            ViolationKind::BufferOverflow
        } else {
            ViolationKind::OutOfBoundsRead
        };
        Control::Fault(ConcreteFault {
            file: self.graph.files[file_id].path.clone(),
            line,
            kind,
            summary: format!(
                "Concrete HIR replay out-of-bounds {} `{var}[{idx}]` (resolved={resolved}, capacity={capacity})",
                if is_write { "write" } else { "read" }
            ),
            eval_detail: format!("{var}[{idx}] with capacity={capacity}"),
        })
    }

    fn overflow_fault(
        &self,
        file_id: usize,
        line: u32,
        op: &'static str,
        lhs: i128,
        rhs: i128,
    ) -> Control {
        Control::Fault(ConcreteFault {
            file: self.graph.files[file_id].path.clone(),
            line,
            kind: ViolationKind::SignedIntOverflow,
            summary: format!("Concrete HIR replay signed 32-bit overflow: {lhs} {op} {rhs}"),
            eval_detail: format!("{lhs} {op} {rhs}"),
        })
    }
}

fn perform_jump(
    target_pc: usize,
    loop_stack: &mut Vec<LoopFrame>,
    try_stack: &mut Vec<TryFrame>,
) -> usize {
    while let Some(top) = try_stack.last_mut() {
        if target_pc >= top.region_start_pc && target_pc < top.after_pc {
            break;
        }
        if top.phase != TryPhase::Finally
            && let Some(fpc) = top.finally_pc
        {
            top.phase = TryPhase::Finally;
            top.pending = Some(PendingExit::Jump(target_pc));
            loop_stack.retain(|lf| fpc >= lf.start_pc && fpc < lf.end_pc);
            return fpc;
        }
        try_stack.pop();
    }
    loop_stack.retain(|lf| target_pc >= lf.start_pc && target_pc < lf.end_pc);
    target_pc
}

fn dispatch_abrupt(
    ctrl: Control,
    has_manual_memory: bool,
    loop_stack: &mut Vec<LoopFrame>,
    try_stack: &mut Vec<TryFrame>,
) -> StepOutcome {
    if matches!(ctrl, Control::Halted | Control::Exited) {
        return StepOutcome::Exit(ctrl);
    }
    while let Some(top) = try_stack.last_mut() {
        let can_catch = top.phase == TryPhase::Body
            && top.catch_pc.is_some()
            && match &ctrl {
                Control::Throw => true,
                Control::Fault(f) => f.kind == ViolationKind::DivisionByZero && !has_manual_memory,
                _ => false,
            };
        if can_catch && let Some(cpc) = top.catch_pc {
            top.phase = TryPhase::Catch;
            loop_stack.retain(|lf| cpc >= lf.start_pc && cpc < lf.end_pc);
            return StepOutcome::Pc(cpc);
        }
        if top.phase != TryPhase::Finally
            && let Some(fpc) = top.finally_pc
        {
            top.phase = TryPhase::Finally;
            top.pending = Some(PendingExit::Control(ctrl));
            loop_stack.retain(|lf| fpc >= lf.start_pc && fpc < lf.end_pc);
            return StepOutcome::Pc(fpc);
        }
        try_stack.pop();
    }
    StepOutcome::Exit(ctrl)
}

/// Public entry point of Hard Gate 1 (`maple_oracle::verify_proof`).
pub(crate) fn verify_proof_object(
    graph: &CodeGraph,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let gf = graph.files.get(proof.file_id)?;
    let (hir_fn, body) = graph.get_entry_body(
        proof.file_id,
        proof.class_name.as_deref(),
        &proof.fn_name,
        proof.local_fn.as_deref(),
    )?;
    let spec = LangSpec::for_language(gf.language);

    match proof.claimed_violation.primitive() {
        Primitive::P1DataflowGrammar => verify_p1_proof(graph, gf, hir_fn, body, spec, proof),
        Primitive::P2Typestate | Primitive::P3ValueBounds => {
            verify_p2_p3_proof(graph, gf, hir_fn, body, spec, proof)
        }
    }
}

fn verify_p1_proof<'a>(
    graph: &'a CodeGraph,
    gf: &GraphFile,
    hir_fn: Option<&'a HirFn>,
    body: &'a [HirStmt],
    spec: LangSpec,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let atk_inputs = proof.attack_inputs.as_ref()?;

    let mut vm_benign = KernelVm::new(graph, gf.language, spec, proof);
    let _ = vm_benign.run_entry(
        proof.file_id,
        proof.class_name.as_deref(),
        hir_fn,
        body,
        &proof.inputs,
    );
    let b_obs = vm_benign
        .p1_obs
        .iter()
        .find(|o| o.line == proof.target_line && o.kind == proof.claimed_violation)?;

    let mut vm_attack = KernelVm::new(graph, gf.language, spec, proof);
    let _ = vm_attack.run_entry(
        proof.file_id,
        proof.class_name.as_deref(),
        hir_fn,
        body,
        atk_inputs,
    );
    let a_obs = vm_attack
        .p1_obs
        .iter()
        .find(|o| o.line == proof.target_line && o.kind == proof.claimed_violation)?;

    let oracle_proof = verify_p1_strings(
        proof.claimed_violation,
        gf.language,
        &b_obs.value,
        &a_obs.value,
    )?;

    let (src, benign_txt, atk_txt) = summarize_diff_inputs(&proof.inputs, atk_inputs);
    let input = WitnessInput::Differential {
        source: src,
        benign: benign_txt,
        attack: atk_txt,
    };
    let mut path = vm_attack.trace;
    path.push(PathStep {
        file: a_obs.file.clone(),
        line: a_obs.line,
        description: format!(
            "Verified {} via concrete HIR replay",
            proof.claimed_violation.rule_id()
        ),
        snippet: gf.line_text(a_obs.line).trim().to_string(),
    });
    Some(OracleMint::new_for_oracle().mint(proof.entry.clone(), path, input, oracle_proof))
}

fn verify_p2_p3_proof<'a>(
    graph: &'a CodeGraph,
    gf: &GraphFile,
    hir_fn: Option<&'a HirFn>,
    body: &'a [HirStmt],
    spec: LangSpec,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let mut vm = KernelVm::new(graph, gf.language, spec, proof);
    let ctrl = vm.run_entry(
        proof.file_id,
        proof.class_name.as_deref(),
        hir_fn,
        body,
        &proof.inputs,
    );
    let Control::Fault(fault) = ctrl else {
        return None;
    };
    if fault.line != proof.target_line || fault.kind != proof.claimed_violation {
        return None;
    }

    let oracle_name = match proof.claimed_violation.primitive() {
        Primitive::P2Typestate => "HIR-Kernel-Memory-Oracle",
        Primitive::P3ValueBounds => "HIR-Kernel-ArithBounds-Oracle",
        Primitive::P1DataflowGrammar => "HIR-Kernel-Oracle",
    };
    let oracle_proof = OracleProof {
        oracle_name,
        violation: fault.kind,
        language: gf.language,
        summary: fault.summary,
        benign_eval: None,
        attack_eval: Some(fault.eval_detail),
    };
    let input = if let Some(idx) = proof.fail_alloc_at {
        WitnessInput::FailureInjection {
            call: format!("alloc#{idx}()"),
            injected_return: "NULL".to_string(),
        }
    } else if let Some((k, cv)) = proof.inputs.first() {
        WitnessInput::ConcreteValue {
            param: k.clone(),
            value: format_concrete_val(cv),
        }
    } else {
        WitnessInput::ConcreteValue {
            param: "entry".to_string(),
            value: "()".to_string(),
        }
    };
    let mut path = vm.trace;
    path.push(PathStep {
        file: fault.file,
        line: fault.line,
        description: format!("Kernel fault `{}`", fault.kind.rule_id()),
        snippet: gf.line_text(fault.line).trim().to_string(),
    });
    Some(OracleMint::new_for_oracle().mint(proof.entry.clone(), path, input, oracle_proof))
}

fn eval_literal(lit: &HirLiteral) -> KVal {
    match lit {
        HirLiteral::Int(i) => KVal::Int(i128::from(*i)),
        HirLiteral::Bool(b) => KVal::Bool(*b),
        HirLiteral::Str(s) => KVal::Str(s.clone()),
        HirLiteral::Null => KVal::Null,
        _ => KVal::Unknown,
    }
}

fn assign_to_bin_op(op: AssignOp) -> Option<BinOp> {
    match op {
        AssignOp::AddAssign | AssignOp::ConcatAssign => Some(BinOp::Add),
        AssignOp::SubAssign => Some(BinOp::Sub),
        AssignOp::MulAssign => Some(BinOp::Mul),
        AssignOp::DivAssign => Some(BinOp::Div),
        AssignOp::ModAssign => Some(BinOp::Mod),
        AssignOp::BitOrAssign => Some(BinOp::BitOr),
        AssignOp::BitAndAssign => Some(BinOp::BitAnd),
        AssignOp::NullCoalesceAssign => Some(BinOp::NullCoalesce),
        AssignOp::Assign => None,
    }
}

fn vals_equal(a: &KVal, b: &KVal) -> bool {
    match (a, b) {
        (KVal::Record(x), y) => vals_equal(x, y),
        (x, KVal::Record(y)) => vals_equal(x, y),
        (KVal::Int(x), KVal::Int(y)) => x == y,
        (KVal::SignedI32(x), KVal::SignedI32(y)) => x == y,
        (KVal::SignedI32(x), KVal::Int(y)) | (KVal::Int(y), KVal::SignedI32(x)) => {
            i128::from(*x) == *y
        }
        (KVal::Bool(x), KVal::Bool(y)) => x == y,
        (KVal::Str(x), KVal::Str(y)) => x == y,
        (KVal::Null, KVal::Null) => true,
        (KVal::Ptr(x), KVal::Ptr(y)) => x == y,
        (KVal::StackAddr(x), KVal::StackAddr(y)) => x == y,
        _ => false,
    }
}

fn summarize_diff_inputs(
    benign: &[(String, ConcreteVal)],
    attack: &[(String, ConcreteVal)],
) -> (String, String, String) {
    for ((k, bv), (_, av)) in benign.iter().zip(attack.iter()) {
        if bv != av {
            return (k.clone(), format_concrete_val(bv), format_concrete_val(av));
        }
    }
    (
        "input".to_string(),
        "benign".to_string(),
        "attack".to_string(),
    )
}

fn format_concrete_val(cv: &ConcreteVal) -> String {
    match cv {
        ConcreteVal::Int(i) => i.to_string(),
        ConcreteVal::Bool(b) => b.to_string(),
        ConcreteVal::Str(s) => s.clone(),
        ConcreteVal::Null => "NULL".to_string(),
        ConcreteVal::Record(inner) => format_concrete_val(inner),
    }
}

fn callee_leaf(expr: &HirExpr) -> &str {
    match expr {
        HirExpr::Ident { name, .. } => name.as_str(),
        HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    }
}

fn deref_ident(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Deref { expr: inner, .. } => deref_ident(inner),
        _ => None,
    }
}

fn is_signed_i32_type(ty: &HirType) -> bool {
    ty.is_signed_int() == Some(true) && ty.bit_width() == Some(32)
}

fn type_byte_size(ty: &HirType) -> Option<usize> {
    let elem = ty.element_byte_size()?;
    if ty.array_dims.is_empty() {
        return Some(elem);
    }
    let mut total = elem;
    for dim in &ty.array_dims {
        let d = (*dim)?;
        total = total.checked_mul(d)?;
    }
    Some(total)
}

fn type_align_size(ty: &HirType) -> Option<usize> {
    ty.element_byte_size().map(|b| b.min(8))
}

fn deref_type(ty: &HirType) -> Option<HirType> {
    if !ty.array_dims.is_empty() {
        let mut next = ty.clone();
        next.array_dims.remove(0);
        Some(next)
    } else if ty.pointer_depth > 0 {
        let mut next = ty.clone();
        next.pointer_depth -= 1;
        Some(next)
    } else {
        None
    }
}

fn positional_kval<'a>(args: &[HirArg], vals: &'a [KVal], idx: usize) -> Option<&'a KVal> {
    args.iter()
        .zip(vals.iter())
        .filter(|(a, _)| a.name.is_none())
        .nth(idx)
        .map(|(_, v)| v)
}
