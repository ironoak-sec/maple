//! Lean-Style Concrete HIR Proof Kernel (`Hard Gate 1`).
//!
//! Independently replays a [`ProofObject`] directly on the real program HIR in
//! [`CodeGraph`] using ONLY language, ISO/POSIX/W3C stdlib, and sub-language
//! grammar axioms. Contains **zero** third-party framework names.

use std::collections::HashMap;

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirTemplatePart,
    UnaryOp,
};
use maple_core::{
    ConcreteVal, LangSpec, OracleMint, OracleProof, PathStep, Primitive, ProofObject,
    VerifiedWitness, ViolationKind, WitnessInput,
};
use maple_graph::{CodeGraph, GraphFile, preproc};

use crate::p1::{contains_concrete_html_markup, is_concrete_sql_statement, verify_p1_strings};

const MAX_STEPS: usize = 2_000;
const MAX_CALL_DEPTH: usize = 8;
const MAX_LOOP_ITERS: usize = 32;

/// Concrete runtime value inside the Proof Kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
enum KVal {
    /// Concrete signed 32-bit C integer (tracks exact overflow under `LangSpec`).
    SignedI32(i32),
    /// Concrete arbitrary-precision or 64-bit integer.
    Int(i128),
    Bool(bool),
    Str(String),
    Null,
    /// Pointer to a concrete [`HeapBlock`] inside `KernelVm::heap`.
    Ptr(usize),
    /// Sequence/list with concrete elements (enforces `LangSpec::allows_negative_indexing`).
    List(Vec<KVal>),
    /// External structured input object (e.g. HTTP request / parsed JSON) whose
    /// field/index/accessor reads concretely yield `inner`.
    Record(Box<KVal>),
    /// Uninitialized C primitive stack scalar (`int x;`).
    Uninit,
    /// Unmodeled external value — NEVER guessed past (`if Unknown` halts & rejects proof!).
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
            Self::Ptr(_) => Some(true),
            Self::List(v) => Some(!v.is_empty()),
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

#[derive(Clone, Debug)]
struct HeapBlock {
    capacity: usize,
    state: HeapState,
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
    Throw(String),
    Fault(ConcreteFault),
    Halted,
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

struct KernelVm<'a> {
    graph: &'a CodeGraph,
    spec: LangSpec,
    fail_alloc_at: Option<usize>,
    alloc_count: usize,
    pp_committed: HashMap<u32, u32>,
    heap: Vec<HeapBlock>,
    steps_used: usize,
    trace: Vec<PathStep>,
    p1_obs: Vec<P1Observation>,
}

impl<'a> KernelVm<'a> {
    fn new(graph: &'a CodeGraph, spec: LangSpec, proof: &ProofObject) -> Self {
        let mut pp_committed = HashMap::new();
        for &(bid, arm) in &proof.pp_env {
            pp_committed.insert(bid, arm);
        }
        Self {
            graph,
            spec,
            fail_alloc_at: proof.fail_alloc_at,
            alloc_count: 0,
            pp_committed,
            heap: Vec::new(),
            steps_used: 0,
            trace: Vec::new(),
            p1_obs: Vec::new(),
        }
    }

    fn tick(&mut self) -> bool {
        self.steps_used += 1;
        self.steps_used <= MAX_STEPS
    }

    fn alloc_block(&mut self, capacity: usize) -> usize {
        let id = self.heap.len();
        self.heap.push(HeapBlock {
            capacity,
            state: HeapState::Alive,
        });
        id
    }

    fn run_entry(
        &mut self,
        file_id: usize,
        hir_fn: &HirFn,
        inputs: &[(String, ConcreteVal)],
    ) -> Control {
        let Some(gf) = self.graph.files.get(file_id) else {
            return Control::Halted;
        };
        let entry_line = gf.line_of(hir_fn.span.start);
        self.trace.push(PathStep {
            file: gf.path.clone(),
            line: entry_line,
            description: format!("Kernel replay `{}`", hir_fn.name),
            snippet: gf.line_text(entry_line).trim().to_string(),
        });

        let mut env: HashMap<String, KVal> = HashMap::new();
        for p in &hir_fn.params {
            if let Some((_, cv)) = inputs.iter().find(|(n, _)| n == &p.name) {
                let is_i32 = self.spec.has_manual_memory
                    && is_explicit_c_signed_int32(p.ty.as_deref().unwrap_or(""));
                env.insert(p.name.clone(), KVal::from_concrete(cv, is_i32));
            } else {
                env.insert(p.name.clone(), KVal::Unknown);
            }
        }
        self.exec_stmts(file_id, &hir_fn.body, &mut env, 0)
    }

    fn exec_stmts(
        &mut self,
        file_id: usize,
        stmts: &[HirStmt],
        env: &mut HashMap<String, KVal>,
        depth: usize,
    ) -> Control {
        for stmt in stmts {
            if !self.tick() {
                return Control::Halted;
            }
            let Some(gf) = self.graph.files.get(file_id) else {
                return Control::Halted;
            };
            let line = gf.line_of(stmt.span().start);
            let pp = gf.pp_constraints(line);
            if preproc::pp_conflicts(&self.pp_committed, pp) {
                continue;
            }
            preproc::pp_commit(&mut self.pp_committed, pp);

            let ctrl = self.exec_stmt(file_id, stmt, line, env, depth);
            if !matches!(ctrl, Control::Next) {
                return ctrl;
            }
        }
        Control::Next
    }

    fn exec_stmt(
        &mut self,
        file_id: usize,
        stmt: &HirStmt,
        line: u32,
        env: &mut HashMap<String, KVal>,
        depth: usize,
    ) -> Control {
        match stmt {
            HirStmt::VarDecl {
                target, ty, init, ..
            } => {
                let HirTarget::Ident(var) = target else {
                    return Control::Next;
                };
                if self.spec.has_manual_memory {
                    let line_txt = self.graph.files[file_id].line_text(line).to_string();
                    if let Some(cap) = parse_c_array_cap(&line_txt, var) {
                        let bid = self.alloc_block(cap);
                        env.insert(var.clone(), KVal::Ptr(bid));
                        return Control::Next;
                    }
                }
                match init {
                    Some(expr) => match self.eval_expr(file_id, expr, line, env, depth) {
                        Ok(mut v) => {
                            if self.spec.has_manual_memory
                                && is_explicit_c_signed_int32(ty.as_deref().unwrap_or(""))
                                && let KVal::Int(i) = v
                                && let Ok(i32v) = i32::try_from(i)
                            {
                                v = KVal::SignedI32(i32v);
                            }
                            env.insert(var.clone(), v);
                            Control::Next
                        }
                        Err(ctrl) => ctrl,
                    },
                    None => {
                        if self.spec.has_manual_memory
                            && ty.as_deref().is_some_and(is_c_primitive_scalar)
                            && !self.graph.files[file_id].line_text(line).contains('[')
                        {
                            env.insert(var.clone(), KVal::Uninit);
                        } else {
                            env.insert(var.clone(), KVal::Unknown);
                        }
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
            HirStmt::Return { value, .. } => {
                let Some(expr) = value else {
                    return Control::Return(KVal::Null);
                };
                match self.eval_expr(file_id, expr, line, env, depth) {
                    Ok(v) => Control::Return(v),
                    Err(ctrl) => ctrl,
                }
            }
            HirStmt::Throw { value, .. } => {
                let msg = value
                    .as_ref()
                    .and_then(|e| self.eval_expr(file_id, e, line, env, depth).ok())
                    .and_then(|v| v.as_str().map(ToOwned::to_owned))
                    .unwrap_or_else(|| "Exception".to_string());
                Control::Throw(msg)
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => match self.eval_expr(file_id, cond, line, env, depth) {
                Ok(cv) => match cv.as_bool() {
                    Some(true) => self.exec_stmts(file_id, then_body, env, depth),
                    Some(false) => self.exec_stmts(file_id, else_body, env, depth),
                    // HARD GATE 1: Unknown branch condition HALTS & REJECTS proof!
                    None => Control::Halted,
                },
                Err(ctrl) => ctrl,
            },
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => match self.eval_expr(file_id, scrutinee, line, env, depth) {
                Ok(sv) => {
                    for arm in arms {
                        for pat in &arm.patterns {
                            if let Ok(pv) = self.eval_expr(file_id, pat, line, env, depth)
                                && pv == sv
                            {
                                return self.exec_stmts(file_id, &arm.body, env, depth);
                            }
                        }
                    }
                    self.exec_stmts(file_id, default, env, depth)
                }
                Err(ctrl) => ctrl,
            },
            HirStmt::Loop {
                init,
                cond,
                update,
                iter_var,
                iter_expr,
                body,
                ..
            } => {
                if let Some(init_stmt) = init {
                    let init_line = self.graph.files[file_id].line_of(init_stmt.span().start);
                    let c = self.exec_stmt(file_id, init_stmt, init_line, env, depth);
                    if !matches!(c, Control::Next) {
                        return c;
                    }
                }
                // `for k in collection` / `for (var k in obj)`
                if let (Some(HirTarget::Ident(iv)), Some(ie)) = (iter_var, iter_expr) {
                    let iter_v = match self.eval_expr(file_id, ie, line, env, depth) {
                        Ok(v) => v,
                        Err(ctrl) => return ctrl,
                    };
                    let items: Vec<KVal> = match iter_v {
                        KVal::List(elems) => elems.into_iter().take(MAX_LOOP_ITERS).collect(),
                        KVal::Record(inner) => vec![*inner],
                        _ => return Control::Next,
                    };
                    for item in items {
                        env.insert(iv.clone(), item);
                        let c = self.exec_stmts(file_id, body, env, depth);
                        if !matches!(c, Control::Next) {
                            return c;
                        }
                    }
                    return Control::Next;
                }
                // `for (init; cond; update)` / `while (cond)`
                for _ in 0..MAX_LOOP_ITERS {
                    if let Some(c_expr) = cond {
                        match self.eval_expr(file_id, c_expr, line, env, depth) {
                            Ok(v) => match v.as_bool() {
                                Some(true) => {}
                                Some(false) => return Control::Next,
                                None => return Control::Halted,
                            },
                            Err(ctrl) => return ctrl,
                        }
                    }
                    let c = self.exec_stmts(file_id, body, env, depth);
                    if !matches!(c, Control::Next) {
                        return c;
                    }
                    if let Some(upd) = update {
                        let upd_line = self.graph.files[file_id].line_of(upd.span().start);
                        let uc = self.exec_stmt(file_id, upd, upd_line, env, depth);
                        if !matches!(uc, Control::Next) {
                            return uc;
                        }
                    }
                    if cond.is_none() {
                        break;
                    }
                }
                Control::Next
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                let mut res = self.exec_stmts(file_id, body, env, depth);
                match &res {
                    Control::Throw(exc) => {
                        if let Some(handler) = catches.iter().find(|c| {
                            c.ty.as_deref().is_none_or(|t| {
                                t.is_empty() || t.contains(exc.as_str()) || t.contains("Exception")
                            })
                        }) {
                            res = self.exec_stmts(file_id, &handler.body, env, depth);
                        }
                    }
                    Control::Fault(f)
                        if f.kind == ViolationKind::DivisionByZero
                            && !self.spec.has_manual_memory =>
                    {
                        if let Some(handler) = catches.iter().find(|c| {
                            c.ty.as_deref().is_none_or(|t| {
                                t.is_empty()
                                    || t.contains("ZeroDivisionError")
                                    || t.contains("ArithmeticError")
                                    || t.contains("Exception")
                            })
                        }) {
                            res = self.exec_stmts(file_id, &handler.body, env, depth);
                        }
                    }
                    _ => {}
                }
                if !finally.is_empty() {
                    let fc = self.exec_stmts(file_id, finally, env, depth);
                    if !matches!(fc, Control::Next) {
                        return fc;
                    }
                }
                res
            }
            HirStmt::Block { stmts: inner, .. } => self.exec_stmts(file_id, inner, env, depth),
            _ => Control::Next,
        }
    }

    fn apply_assign(&mut self, ac: AssignCtx<'_>, env: &mut HashMap<String, KVal>) -> Control {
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
                if self.spec.has_manual_memory && span_txt.starts_with('*') {
                    // C pointer dereference write `*p = val`
                    return self.check_ptr_deref(file_id, var, line, env);
                }
                if op == AssignOp::Assign {
                    env.insert(var.clone(), rhs);
                    return Control::Next;
                }
                let cur = env.get(var).cloned().unwrap_or(KVal::Unknown);
                let bin_op = match op {
                    AssignOp::AddAssign | AssignOp::ConcatAssign => BinOp::Add,
                    AssignOp::SubAssign => BinOp::Sub,
                    AssignOp::MulAssign => BinOp::Mul,
                    AssignOp::DivAssign => BinOp::Div,
                    AssignOp::ModAssign => BinOp::Mod,
                    _ => return Control::Next,
                };
                match self.eval_binary_vals(file_id, bin_op, cur, rhs, line) {
                    Ok(nv) => {
                        env.insert(var.clone(), nv);
                        Control::Next
                    }
                    Err(ctrl) => ctrl,
                }
            }
            HirTarget::Field { base, field } => {
                // W3C DOM spec: `.innerHTML` / `.outerHTML` HTML injection sink!
                if matches!(field.as_str(), "innerHTML" | "outerHTML")
                    && let Some(s) = rhs.as_str()
                {
                    self.p1_obs.push(P1Observation {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::CrossSiteScripting,
                        value: s.to_string(),
                    });
                    return Control::Next;
                }
                // W3C HTML spec: `window.location = url` / `location.href = url` redirect sink!
                if (field == "location"
                    || (field == "href"
                        && matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == "location")))
                    && let Some(s) = rhs.as_str()
                {
                    self.p1_obs.push(P1Observation {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::OpenRedirect,
                        value: s.to_string(),
                    });
                    return Control::Next;
                }
                // C `p->field = val`
                if self.spec.has_manual_memory
                    && let Some(ptr_var) = deref_ident(base)
                {
                    return self.check_ptr_deref(file_id, &ptr_var, line, env);
                }
                Control::Next
            }
            HirTarget::Index { base, index } => {
                let idx_val = match self.eval_expr(file_id, index, line, env, depth) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                // RFC 9110 Section 10.2.2: Setting HTTP `Location` header is a standard redirect sink!
                if idx_val
                    .as_str()
                    .is_some_and(|k| k.eq_ignore_ascii_case("location"))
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
                self.check_index_op(file_id, base, &idx_val, true, line, env)
            }
            _ => Control::Next,
        }
    }

    fn eval_expr(
        &mut self,
        file_id: usize,
        expr: &HirExpr,
        line: u32,
        env: &mut HashMap<String, KVal>,
        depth: usize,
    ) -> Result<KVal, Control> {
        if !self.tick() {
            return Err(Control::Halted);
        }
        match expr {
            HirExpr::Lit { value, .. } => Ok(match value {
                HirLiteral::Int(i) => KVal::Int(i128::from(*i)),
                HirLiteral::Bool(b) => KVal::Bool(*b),
                HirLiteral::Str(s) => KVal::Str(s.clone()),
                HirLiteral::Null => KVal::Null,
                _ => KVal::Unknown,
            }),
            HirExpr::Ident { name, .. } => {
                if name == "NULL" || name == "nullptr" || name == "None" || name == "nil" {
                    return Ok(KVal::Null);
                }
                if name == "true" || name == "True" {
                    return Ok(KVal::Bool(true));
                }
                if name == "false" || name == "False" {
                    return Ok(KVal::Bool(false));
                }
                match env.get(name).cloned() {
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
                // Unknown external call taking `&x` may initialize `x` -> collapse Uninit to Unknown.
                if let HirExpr::Ident { name, .. } = inner.as_ref()
                    && matches!(env.get(name), Some(KVal::Uninit))
                {
                    env.insert(name.clone(), KVal::Unknown);
                }
                Ok(KVal::Unknown)
            }
            HirExpr::Deref { expr: inner, .. } => {
                if self.spec.has_manual_memory
                    && let Some(ptr_var) = deref_ident(inner)
                {
                    let c = self.check_ptr_deref(file_id, &ptr_var, line, env);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                Ok(KVal::Unknown)
            }
            HirExpr::Field { base, .. } => {
                if self.spec.has_manual_memory
                    && let Some(ptr_var) = deref_ident(base)
                {
                    let c = self.check_ptr_deref(file_id, &ptr_var, line, env);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                let bv = self.eval_expr(file_id, base, line, env, depth)?;
                Ok(match bv {
                    KVal::Record(inner) => KVal::Record(inner),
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
                        KVal::SignedI32(i) => {
                            i.checked_neg().map(KVal::SignedI32).ok_or_else(|| {
                                self.overflow_fault(file_id, line, "-", 0, i128::from(i))
                            })
                        }
                        _ => Ok(KVal::Unknown),
                    },
                    UnaryOp::Not => Ok(v.as_bool().map_or(KVal::Unknown, |b| KVal::Bool(!b))),
                    UnaryOp::Plus => Ok(v),
                    UnaryOp::BitNot => Ok(KVal::Unknown),
                }
            }
            HirExpr::Binary {
                op, left, right, ..
            } => {
                // Short-circuit boolean evaluation!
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
                // ISO C type widening: casting `int` to wider/floating/unsigned type leaves i32 domain!
                if let KVal::SignedI32(i) = v
                    && !is_explicit_c_signed_int32(ty)
                {
                    return Ok(KVal::Int(i128::from(i)));
                }
                Ok(v)
            }
            HirExpr::Call { callee, args, .. } => {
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
            BinOp::Add | BinOp::Concat => {
                if let (Some(a), Some(b)) = (lv.as_str(), rv.as_str()) {
                    return Ok(KVal::Str(format!("{a}{b}")));
                }
                if let (Some(a), Some(b)) = (lv.as_str(), rv.as_int()) {
                    return Ok(KVal::Str(format!("{a}{b}")));
                }
                if let (Some(a), Some(b)) = (lv.as_int(), rv.as_str()) {
                    return Ok(KVal::Str(format!("{a}{b}")));
                }
                if self.spec.has_signed_int_overflow
                    && (matches!(lv, KVal::SignedI32(_)) || matches!(rv, KVal::SignedI32(_)))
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
                if self.spec.has_signed_int_overflow
                    && (matches!(lv, KVal::SignedI32(_)) || matches!(rv, KVal::SignedI32(_)))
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
                if self.spec.has_signed_int_overflow
                    && (matches!(lv, KVal::SignedI32(_)) || matches!(rv, KVal::SignedI32(_)))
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
                // Python `Path(a) / b`
                if op == BinOp::Div
                    && let (KVal::Str(a), KVal::Str(b)) = (&lv, &rv)
                {
                    return Ok(KVal::Str(format!("{a}/{b}")));
                }
                // Python `"SELECT ... '%s'" % q`
                if op == BinOp::Mod
                    && let KVal::Str(fmt) = &lv
                {
                    return Ok(KVal::Str(format_percent_concrete(fmt, &rv)));
                }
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
            BinOp::Eq => Ok(match (&lv, &rv) {
                (KVal::Unknown, _) | (_, KVal::Unknown) => KVal::Unknown,
                _ => KVal::Bool(vals_equal(&lv, &rv)),
            }),
            BinOp::Ne => Ok(match (&lv, &rv) {
                (KVal::Unknown, _) | (_, KVal::Unknown) => KVal::Unknown,
                _ => KVal::Bool(!vals_equal(&lv, &rv)),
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

    fn eval_call(
        &mut self,
        file_id: usize,
        callee: &HirExpr,
        args: &[HirArg],
        line: u32,
        env: &mut HashMap<String, KVal>,
        depth: usize,
    ) -> Result<KVal, Control> {
        let leaf = callee_leaf(callee);
        let qual = callee_qual(callee);

        // Evaluate receiver & arguments concretely.
        let recv_val = if let HirExpr::Field { base, .. } = callee {
            self.eval_expr(file_id, base, line, env, depth)?
        } else {
            KVal::Unknown
        };
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args {
            arg_vals.push(self.eval_expr(file_id, &a.value, line, env, depth)?);
        }

        // 1. REAL REPO FUNCTION CALL (interprocedural concrete HIR replay — zero framework names!)
        if depth < MAX_CALL_DEPTH
            && let HirExpr::Ident { name, .. } = callee
            && let Some((callee_fid, callee_fn)) = self.graph.resolve_fn(file_id, name)
        {
            let mut sub_env = HashMap::new();
            for (p, v) in callee_fn.params.iter().zip(arg_vals.iter()) {
                sub_env.insert(p.name.clone(), v.clone());
            }
            // Bind keyword args by parameter name as well.
            for (a, v) in args.iter().zip(arg_vals.iter()) {
                if let Some(ref kw) = a.name {
                    sub_env.insert(kw.clone(), v.clone());
                }
            }
            return match self.exec_stmts(callee_fid, &callee_fn.body, &mut sub_env, depth + 1) {
                Control::Return(rv) => Ok(rv),
                Control::Next => Ok(KVal::Null),
                other => Err(other),
            };
        }

        // 2. EXTERNAL RECORD ACCESSOR (e.g. `req.get("k")`, `c.Query("k")`, `obj.sym_0("k")` — ZERO method name lists!)
        if let KVal::Record(inner) = &recv_val
            && args.len() <= 2
            && !matches!(
                leaf,
                "startswith"
                    | "startsWith"
                    | "endswith"
                    | "endsWith"
                    | "strip"
                    | "trim"
                    | "lower"
                    | "toLowerCase"
                    | "upper"
                    | "toUpperCase"
                    | "format"
            )
        {
            return Ok(KVal::Record(inner.clone()));
        }

        // 3. ISO / POSIX / W3C / STDLIB AXIOM SET (ZERO third-party frameworks!)
        // 3a. C stdlib memory axioms (`malloc`, `calloc`, `realloc`, `strdup`, `free`, `memcpy`, `strcpy`)
        if self.spec.has_manual_memory {
            if matches!(leaf, "malloc" | "calloc" | "realloc" | "strdup") {
                let idx = self.alloc_count;
                self.alloc_count += 1;
                if self.fail_alloc_at == Some(idx) {
                    return Ok(KVal::Null);
                }
                let cap = arg_vals
                    .first()
                    .and_then(KVal::as_int)
                    .and_then(|n| usize::try_from(n).ok())
                    .unwrap_or(64);
                let bid = self.alloc_block(cap);
                return Ok(KVal::Ptr(bid));
            }
            if leaf == "free" {
                if let Some(val) = arg_vals.first() {
                    match val {
                        KVal::Null => return Ok(KVal::Null), // Legal ISO C no-op!
                        KVal::Ptr(bid) => {
                            if let Some(block) = self.heap.get_mut(*bid) {
                                if let HeapState::Freed(first_line) = block.state {
                                    return Err(Control::Fault(ConcreteFault {
                                        file: self.graph.files[file_id].path.clone(),
                                        line,
                                        kind: ViolationKind::DoubleFree,
                                        summary: format!(
                                            "Concrete HIR replay double-freed heap block #{bid} (freed at L{first_line}, again at L{line})"
                                        ),
                                        eval_detail: format!(
                                            "free(blk#{bid})@L{first_line} -> free(blk#{bid})@L{line}"
                                        ),
                                    }));
                                }
                                block.state = HeapState::Freed(line);
                            }
                        }
                        _ => {}
                    }
                }
                return Ok(KVal::Null);
            }
            if matches!(leaf, "memcpy" | "memset" | "strcpy" | "strncpy") {
                if let Some(first_arg) = args.first()
                    && let Some(ptr_var) = deref_ident(&first_arg.value)
                {
                    let c = self.check_ptr_deref(file_id, &ptr_var, line, env);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                if leaf == "strcpy"
                    && let (Some(KVal::Ptr(bid)), Some(KVal::Str(src))) =
                        (arg_vals.first(), arg_vals.get(1))
                    && let Some(block) = self.heap.get(*bid)
                    && src.len() >= block.capacity
                {
                    return Err(Control::Fault(ConcreteFault {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::BufferOverflow,
                        summary: format!(
                            "Concrete HIR replay strcpy wrote {} bytes into capacity {}",
                            src.len() + 1,
                            block.capacity
                        ),
                        eval_detail: format!(
                            "strcpy(cap={}, len={})",
                            block.capacity,
                            src.len() + 1
                        ),
                    }));
                }
                return Ok(KVal::Null);
            }
        }

        // 3b. Language stdlib coercions & pure transforms (exact real semantics!)
        if matches!(
            leaf,
            "int" | "atoi" | "atol" | "parseInt" | "Atoi" | "ParseInt"
        ) {
            let Some(v) = arg_vals.first() else {
                return Ok(KVal::Unknown);
            };
            if let Some(i) = v.as_int() {
                return Ok(KVal::Int(i));
            }
            if let Some(s) = v.as_str() {
                return match s.trim().parse::<i128>() {
                    Ok(parsed) => Ok(KVal::Int(parsed)),
                    // Concrete parse failure -> real ValueError exception!
                    // Automatically refutes SQLi/XSS on `int(user_input)` with ZERO sanitizer rules!
                    Err(_) => Err(Control::Throw("ValueError".to_string())),
                };
            }
            return Ok(KVal::Unknown);
        }
        if matches!(leaf, "str" | "String" | "Path" | "PurePosixPath") {
            return Ok(match arg_vals.first() {
                Some(v) if v.as_str().is_some() => KVal::Str(v.as_str().unwrap_or("").to_string()),
                Some(KVal::Int(i)) => KVal::Str(i.to_string()),
                Some(KVal::SignedI32(i)) => KVal::Str(i.to_string()),
                Some(KVal::Bool(b)) => KVal::Str(b.to_string()),
                _ => KVal::Unknown,
            });
        }
        if qual == "JSON.parse" {
            return Ok(match arg_vals.first().and_then(KVal::as_str) {
                Some(s) => KVal::Record(Box::new(KVal::Str(s.to_string()))),
                _ => KVal::Unknown,
            });
        }
        if (matches!(qual.as_str(), "html.escape" | "html.EscapeString") || leaf == "escape")
            && let Some(s) = arg_vals.first().and_then(KVal::as_str)
        {
            let escaped = s
                .replace('&', "&amp;")
                .replace('<', "&lt;")
                .replace('>', "&gt;")
                .replace('"', "&quot;")
                .replace('\'', "&#x27;");
            return Ok(KVal::Str(escaped));
        }
        if matches!(qual.as_str(), "shlex.quote" | "pipes.quote")
            && let Some(s) = arg_vals.first().and_then(KVal::as_str)
        {
            let quoted = format!("'{}'", s.replace('\'', "'\"'\"'"));
            return Ok(KVal::Str(quoted));
        }
        if (matches!(qual.as_str(), "os.path.basename" | "filepath.Base") || leaf == "basename")
            && let Some(s) = arg_vals.first().and_then(KVal::as_str)
        {
            let base = s.replace('\\', "/");
            let last = base.rsplit('/').next().unwrap_or("").to_string();
            return Ok(KVal::Str(last));
        }
        if matches!(
            qual.as_str(),
            "os.path.join" | "posixpath.join" | "ntpath.join" | "path.join" | "filepath.Join"
        ) {
            let mut parts = Vec::new();
            for v in &arg_vals {
                let Some(s) = v.as_str() else {
                    return Ok(KVal::Unknown);
                };
                parts.push(s);
            }
            return Ok(KVal::Str(parts.join("/")));
        }
        if let Some(s) = recv_val.as_str() {
            match leaf {
                "strip" | "trim" => return Ok(KVal::Str(s.trim().to_string())),
                "lower" | "toLowerCase" => return Ok(KVal::Str(s.to_ascii_lowercase())),
                "upper" | "toUpperCase" => return Ok(KVal::Str(s.to_ascii_uppercase())),
                "startswith" | "startsWith" => {
                    if let Some(pref) = arg_vals.first().and_then(KVal::as_str) {
                        return Ok(KVal::Bool(s.starts_with(pref)));
                    }
                }
                "endswith" | "endsWith" => {
                    if let Some(suf) = arg_vals.first().and_then(KVal::as_str) {
                        return Ok(KVal::Bool(s.ends_with(suf)));
                    }
                }
                "format" => {
                    return Ok(KVal::Str(format_brace_concrete(s, args, &arg_vals)));
                }
                _ => {}
            }
        }

        // 3c. POSIX / OS / W3C Execution Sinks (recorded as concrete P1 observations!)
        let file_path = self.graph.files[file_id].path.clone();
        if matches!(leaf, "eval" | "exec")
            && let Some(s) = positional_kval(args, &arg_vals, 0).and_then(KVal::as_str)
        {
            self.p1_obs.push(P1Observation {
                file: file_path,
                line,
                kind: ViolationKind::CodeInjection,
                value: s.to_string(),
            });
            return Ok(KVal::Unknown);
        }
        let is_shell = matches!(qual.as_str(), "os.system" | "os.popen")
            || (matches!(
                leaf,
                "run" | "Popen" | "call" | "check_call" | "check_output"
            ) && qual.contains("subprocess")
                && has_kw_bool(args, "shell", true));
        if is_shell && let Some(s) = positional_kval(args, &arg_vals, 0).and_then(KVal::as_str) {
            self.p1_obs.push(P1Observation {
                file: file_path,
                line,
                kind: ViolationKind::CommandInjection,
                value: s.to_string(),
            });
            return Ok(KVal::Unknown);
        }
        let is_file_method = matches!(leaf, "read_text" | "read_bytes" | "write_text")
            && matches!(callee, HirExpr::Field { .. });
        let is_file_fn = matches!(leaf, "open" | "Open" | "ReadFile" | "read_to_string");
        if is_file_method || is_file_fn {
            let p_str = if is_file_method {
                recv_val.as_str()
            } else {
                positional_kval(args, &arg_vals, 0).and_then(KVal::as_str)
            };
            if let Some(s) = p_str {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::PathTraversal,
                    value: s.to_string(),
                });
            }
            return Ok(KVal::Unknown);
        }
        if qual == "document.write"
            && let Some(KVal::Str(s)) = positional_kval(args, &arg_vals, 0)
        {
            self.p1_obs.push(P1Observation {
                file: file_path,
                line,
                kind: ViolationKind::CrossSiteScripting,
                value: s.clone(),
            });
            return Ok(KVal::Unknown);
        }

        // RFC 9110 header setter with literal `"Location"` header key (e.g. `headers.set("Location", url)`)
        if positional_kval(args, &arg_vals, 0)
            .and_then(KVal::as_str)
            .is_some_and(|k| k.eq_ignore_ascii_case("location"))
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

        // 3d. GRAMMAR-INFERRED EXTERNAL SINKS (ZERO framework names!)
        // When ANY external/undefined call receives a concrete SQL or HTML string,
        // verify it purely via Ironoak's real SQL/HTML parsers!
        let primary_str = positional_kval(args, &arg_vals, 0)
            .and_then(KVal::as_str)
            .or_else(|| {
                if positional_kval(args, &arg_vals, 0)
                    .and_then(KVal::as_int)
                    .is_some()
                {
                    positional_kval(args, &arg_vals, 1).and_then(KVal::as_str)
                } else {
                    None
                }
            });
        if let Some(s) = primary_str {
            let non_html_ct = is_non_html_content_type(args);
            if is_concrete_sql_statement(s) {
                self.p1_obs.push(P1Observation {
                    file: file_path.clone(),
                    line,
                    kind: ViolationKind::SqlInjection,
                    value: s.to_string(),
                });
            }
            if !non_html_ct && contains_concrete_html_markup(s) {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::CrossSiteScripting,
                    value: s.to_string(),
                });
            }
        }

        Ok(KVal::Unknown)
    }

    fn check_ptr_deref(
        &self,
        file_id: usize,
        var: &str,
        line: u32,
        env: &HashMap<String, KVal>,
    ) -> Control {
        let Some(v) = env.get(var) else {
            return Control::Next;
        };
        let path = self.graph.files[file_id].path.clone();
        match v {
            KVal::Null if self.spec.null_deref_is_corruption => Control::Fault(ConcreteFault {
                file: path,
                line,
                kind: ViolationKind::NullDeref,
                summary: format!(
                    "Concrete HIR replay dereferenced NULL pointer `{var}` at line {line}"
                ),
                eval_detail: format!("{var}=NULL -> *{var}@L{line}"),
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
                            "Concrete HIR replay dereferenced freed `{var}` (freed at L{free_line}, used at L{line})"
                        ),
                        eval_detail: format!("free({var})@L{free_line} -> *{var}@L{line}"),
                    });
                }
                Control::Next
            }
            _ => Control::Next,
        }
    }

    fn check_index_op(
        &self,
        file_id: usize,
        base: &HirExpr,
        idx_val: &KVal,
        is_write: bool,
        line: u32,
        env: &HashMap<String, KVal>,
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
        let cap = match env.get(&var) {
            Some(KVal::Ptr(bid)) => self.heap.get(*bid).map(|b| b.capacity),
            Some(KVal::List(v)) => Some(v.len()),
            _ => None,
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

/// Public entry point of Hard Gate 1 (`maple_oracle::verify_proof`).
pub(crate) fn verify_proof_object(
    graph: &CodeGraph,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let gf = graph.files.get(proof.file_id)?;
    let hir_fn = graph.get_fn(proof.file_id, proof.class_name.as_deref(), &proof.fn_name)?;
    let spec = LangSpec::for_language(gf.language);

    match proof.claimed_violation.primitive() {
        Primitive::P1DataflowGrammar => verify_p1_proof(graph, gf, hir_fn, spec, proof),
        Primitive::P2Typestate | Primitive::P3ValueBounds => {
            verify_p2_p3_proof(graph, gf, hir_fn, spec, proof)
        }
    }
}

fn verify_p1_proof(
    graph: &CodeGraph,
    gf: &GraphFile,
    hir_fn: &HirFn,
    spec: LangSpec,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let atk_inputs = proof.attack_inputs.as_ref()?;

    // Run A: Concrete HIR replay on `x_benign`
    let mut vm_benign = KernelVm::new(graph, spec, proof);
    let _ = vm_benign.run_entry(proof.file_id, hir_fn, &proof.inputs);
    let b_obs = vm_benign
        .p1_obs
        .iter()
        .find(|o| o.line == proof.target_line && o.kind == proof.claimed_violation)?;

    // Run B: Concrete HIR replay on `x_attack`
    let mut vm_attack = KernelVm::new(graph, spec, proof);
    let _ = vm_attack.run_entry(proof.file_id, hir_fn, atk_inputs);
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

fn verify_p2_p3_proof(
    graph: &CodeGraph,
    gf: &GraphFile,
    hir_fn: &HirFn,
    spec: LangSpec,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let mut vm = KernelVm::new(graph, spec, proof);
    let ctrl = vm.run_entry(proof.file_id, hir_fn, &proof.inputs);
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
    } else {
        let (p, v) = proof
            .inputs
            .first()
            .map(|(k, cv)| (k.clone(), format_concrete_val(cv)))
            .unwrap_or_else(|| ("entry".to_string(), "()".to_string()));
        WitnessInput::ConcreteValue { param: p, value: v }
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

// --- Pure Formatting & Language Spec Helpers ---

fn vals_equal(a: &KVal, b: &KVal) -> bool {
    match (a, b) {
        (KVal::Int(x), KVal::Int(y)) => x == y,
        (KVal::SignedI32(x), KVal::SignedI32(y)) => x == y,
        (KVal::SignedI32(x), KVal::Int(y)) | (KVal::Int(y), KVal::SignedI32(x)) => {
            i128::from(*x) == *y
        }
        (KVal::Bool(x), KVal::Bool(y)) => x == y,
        (KVal::Str(x), KVal::Str(y)) => x == y,
        (KVal::Null, KVal::Null) => true,
        (KVal::Ptr(x), KVal::Ptr(y)) => x == y,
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

fn callee_qual(expr: &HirExpr) -> String {
    match expr {
        HirExpr::Ident { name, .. } => name.clone(),
        HirExpr::Field { base, field, .. } => {
            let b = callee_qual(base);
            if b.is_empty() {
                field.clone()
            } else {
                format!("{b}.{field}")
            }
        }
        _ => String::new(),
    }
}

fn deref_ident(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Deref { expr: inner, .. } => deref_ident(inner),
        _ => None,
    }
}

fn positional_kval<'a>(args: &[HirArg], vals: &'a [KVal], idx: usize) -> Option<&'a KVal> {
    args.iter()
        .zip(vals.iter())
        .filter(|(a, _)| a.name.is_none())
        .nth(idx)
        .map(|(_, v)| v)
}

fn has_kw_bool(args: &[HirArg], kw: &str, expected: bool) -> bool {
    args.iter().any(|a| {
        a.name.as_deref() == Some(kw)
            && matches!(
                a.value,
                HirExpr::Lit {
                    value: HirLiteral::Bool(b),
                    ..
                } if b == expected
            )
    })
}

fn is_non_html_content_type(args: &[HirArg]) -> bool {
    args.iter().any(|a| {
        a.name.as_deref() == Some("content_type")
            && matches!(
                &a.value,
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } if !s.to_ascii_lowercase().contains("html")
            )
    })
}

fn is_explicit_c_signed_int32(ty: &str) -> bool {
    let t = ty.trim();
    matches!(t, "int" | "signed int" | "int32_t")
}

fn is_c_primitive_scalar(ty: &str) -> bool {
    let t = ty.trim();
    matches!(
        t,
        "int"
            | "signed int"
            | "unsigned int"
            | "long"
            | "short"
            | "char"
            | "float"
            | "double"
            | "int32_t"
            | "int64_t"
            | "uint32_t"
            | "uint64_t"
            | "size_t"
    )
}

fn parse_c_array_cap(line_text: &str, var: &str) -> Option<usize> {
    let needle = format!("{var}[");
    let pos = line_text.find(&needle)?;
    let rest = &line_text[pos + needle.len()..];
    let end = rest.find(']')?;
    rest[..end].trim().parse::<usize>().ok()
}

fn format_percent_concrete(fmt: &str, rhs: &KVal) -> String {
    let items: Vec<&KVal> = match rhs {
        KVal::List(v) => v.iter().collect(),
        other => vec![other],
    };
    let mut out = String::new();
    let bytes = fmt.as_bytes();
    let mut i = 0usize;
    let mut idx = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            let n = bytes[i + 1];
            if n == b'%' {
                out.push('%');
                i += 2;
                continue;
            }
            if matches!(n, b's' | b'r' | b'd' | b'i' | b'f') {
                if let Some(v) = items.get(idx) {
                    match v {
                        KVal::Str(s) => out.push_str(s),
                        KVal::Int(x) => out.push_str(&x.to_string()),
                        KVal::SignedI32(x) => out.push_str(&x.to_string()),
                        _ => {}
                    }
                }
                idx += 1;
                i += 2;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn format_brace_concrete(fmt: &str, args: &[HirArg], vals: &[KVal]) -> String {
    let mut out = String::new();
    let mut chars = fmt.chars().peekable();
    let mut pos_idx = 0usize;
    while let Some(ch) = chars.next() {
        if ch == '{' {
            if chars.peek() == Some(&'{') {
                chars.next();
                out.push('{');
                continue;
            }
            let mut key = String::new();
            for inner in chars.by_ref() {
                if inner == '}' {
                    break;
                }
                key.push(inner);
            }
            let v = if key.is_empty() {
                let r = positional_kval(args, vals, pos_idx);
                pos_idx += 1;
                r
            } else if let Ok(i) = key.parse::<usize>() {
                positional_kval(args, vals, i)
            } else {
                args.iter()
                    .zip(vals.iter())
                    .find(|(a, _)| a.name.as_deref() == Some(key.as_str()))
                    .map(|(_, v)| v)
            };
            if let Some(val) = v {
                match val {
                    KVal::Str(s) => out.push_str(s),
                    KVal::Int(x) => out.push_str(&x.to_string()),
                    KVal::SignedI32(x) => out.push_str(&x.to_string()),
                    _ => {}
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}
