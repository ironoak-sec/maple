//! Lean-Style Concrete HIR Proof Kernel (`Hard Gate 1`).
//!
//! Independently replays a [`ProofObject`] directly on the real program HIR in
//! [`CodeGraph`] using ONLY language, ISO/POSIX/W3C stdlib, and sub-language
//! grammar axioms. Contains **zero** third-party framework names.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirTemplatePart,
    UnaryOp, classify_type, parse_c_fixed_array_len,
};
use maple_core::axioms::{self, LangLitToken, StdContainerMethod, StdStrMethod};
use maple_core::{
    ConcreteVal, LangSpec, OracleMint, OracleProof, PathStep, Primitive, ProofObject,
    VerifiedWitness, ViolationKind, WitnessInput,
};
use maple_graph::{CodeGraph, GraphFile, preproc};

use crate::p1::{contains_concrete_html_markup, is_concrete_sql_statement, verify_p1_strings};

const MAX_STEPS: usize = 3_000;
const MAX_CALL_DEPTH: usize = 10;
const MAX_LOOP_ITERS: usize = 32;
const MAX_EXPR_DEPTH: usize = 96;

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
    /// Address of a mutable variable cell inside `KernelVm::cells` (models C `&var`!).
    StackAddr(usize),
    /// Sequence/list with concrete elements (enforces `LangSpec::allows_negative_indexing`).
    List(Vec<KVal>),
    /// Concrete key-value map (`HashMap`, `dict`, JS object, PHP associative array).
    Map(HashMap<String, KVal>),
    /// Mutable string buffer (`StringBuilder`, `StringBuffer`, `StringIO`).
    StrBuf(String),
    /// Concrete class/struct instance with class name and mutable fields.
    Obj {
        class_name: String,
        fields: HashMap<String, KVal>,
    },
    /// External structured input object (e.g. HTTP request / parsed JSON / superglobal)
    /// whose field/index/accessor reads concretely yield `inner`.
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
            Self::StrBuf(s) => Some(!s.is_empty()),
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
            Self::Str(s) | Self::StrBuf(s) => Some(s.as_str()),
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
    content: Option<String>,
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
    Break,
    Continue,
    Return(KVal),
    Throw(String),
    Exited,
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

/// Variable environment mapping lexical identifier -> mutable cell index in `KernelVm::cells`.
type Env = HashMap<String, usize>;

struct KernelVm<'a> {
    graph: &'a CodeGraph,
    spec: LangSpec,
    fail_alloc_at: Option<usize>,
    alloc_count: usize,
    boundary_val: Option<KVal>,
    pp_committed: HashMap<u32, u32>,
    heap: Vec<HeapBlock>,
    cells: Vec<KVal>,
    steps_used: usize,
    expr_depth: usize,
    trace: Vec<PathStep>,
    p1_obs: Vec<P1Observation>,
    imported_externals: HashMap<usize, HashSet<String>>,
}

impl<'a> KernelVm<'a> {
    fn new(
        graph: &'a CodeGraph,
        spec: LangSpec,
        proof: &ProofObject,
        boundary_cv: Option<&ConcreteVal>,
    ) -> Self {
        let mut pp_committed = HashMap::new();
        for &(bid, arm) in &proof.pp_env {
            pp_committed.insert(bid, arm);
        }
        let boundary_val = boundary_cv.map(|cv| KVal::from_concrete(cv, spec.has_manual_memory));
        Self {
            graph,
            spec,
            fail_alloc_at: proof.fail_alloc_at,
            alloc_count: 0,
            boundary_val,
            pp_committed,
            heap: Vec::new(),
            cells: Vec::new(),
            steps_used: 0,
            expr_depth: 0,
            trace: Vec::new(),
            p1_obs: Vec::new(),
            imported_externals: HashMap::new(),
        }
    }

    fn tick(&mut self) -> bool {
        self.steps_used += 1;
        self.steps_used <= MAX_STEPS
    }

    fn alloc_cell(&mut self, val: KVal) -> usize {
        let id = self.cells.len();
        self.cells.push(val);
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

    fn read_var(&self, env: &Env, name: &str) -> Option<&KVal> {
        env.get(name).and_then(|&cid| self.cells.get(cid))
    }

    fn alloc_block(&mut self, capacity: usize, content: Option<String>) -> usize {
        let id = self.heap.len();
        self.heap.push(HeapBlock {
            capacity,
            state: HeapState::Alive,
            content,
        });
        id
    }

    fn is_imported_external(&mut self, file_id: usize, name: &str) -> bool {
        let set = self.imported_externals.entry(file_id).or_insert_with(|| {
            let mut s = HashSet::new();
            if let Some(gf) = self.graph.files.get(file_id) {
                for imp in &gf.hir.imports {
                    // Only `from <mod> import <sym>` binds an external object symbol (e.g. `request`);
                    // bare `import <mod>` imports a module namespace, not an input value.
                    for (orig, alias) in &imp.names {
                        if orig == &imp.module {
                            continue;
                        }
                        let bound = alias.as_deref().unwrap_or(orig.as_str());
                        if !bound.is_empty() && self.graph.workspace.definitions(bound).is_empty() {
                            s.insert(bound.to_string());
                        }
                    }
                }
            }
            s
        });
        set.contains(name)
    }

    fn run_entry(
        &mut self,
        file_id: usize,
        class_name: Option<&str>,
        hir_fn: Option<&HirFn>,
        body: &[HirStmt],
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

        // Bind file-level constants (`HirFile.consts`) concretely.
        let consts: Vec<(String, HirLiteral)> = gf.hir.consts.clone();
        for (cname, lit) in consts {
            let v = eval_literal(&lit);
            self.bind(&mut env, cname, v);
        }

        // Bind `this` / `self` / `$this` to a concrete `KVal::Obj` populated with class field initializers.
        if let Some(cls_name) = class_name {
            let obj = self.instantiate_class(file_id, cls_name, 0);
            let self_cid = self.alloc_cell(obj);
            env.insert("this".to_string(), self_cid);
            env.insert("self".to_string(), self_cid);
            env.insert("$this".to_string(), self_cid);
        }

        if let Some(f) = hir_fn {
            let lang = self.graph.files[file_id].language;
            for p in &f.params {
                if axioms::is_receiver_ident(&p.name) {
                    continue;
                }
                if let Some((_, cv)) = inputs.iter().find(|(n, _)| n == &p.name) {
                    let is_i32 = self.spec.has_manual_memory
                        && classify_type(lang, p.ty.as_deref().unwrap_or("")).is_signed_int32();
                    let kv = KVal::from_concrete(cv, is_i32);
                    self.bind(&mut env, p.name.clone(), kv);
                } else {
                    self.bind(&mut env, p.name.clone(), KVal::Unknown);
                }
            }
        }
        self.exec_stmts(file_id, body, &mut env, 0)
    }

    fn instantiate_class(&mut self, file_id: usize, cls_name: &str, depth: usize) -> KVal {
        let mut fields = HashMap::new();
        let field_inits: Vec<(usize, String, Option<HirExpr>, u32)> =
            if let Some((cfid, cls)) = self.graph.resolve_class(file_id, cls_name) {
                let cgf = &self.graph.files[cfid];
                cls.fields
                    .iter()
                    .map(|f| {
                        (
                            cfid,
                            f.name.clone(),
                            f.init.clone(),
                            cgf.line_of(f.span.start),
                        )
                    })
                    .collect()
            } else {
                Vec::new()
            };
        let mut tmp_env = Env::new();
        for (cfid, fname, init, line) in field_inits {
            let v = match init {
                Some(expr) => self
                    .eval_expr(cfid, &expr, line, &mut tmp_env, depth)
                    .unwrap_or(KVal::Unknown),
                None => KVal::Unknown,
            };
            fields.insert(fname, v);
        }
        KVal::Obj {
            class_name: cls_name.to_string(),
            fields,
        }
    }

    fn exec_stmts(
        &mut self,
        file_id: usize,
        stmts: &[HirStmt],
        env: &mut Env,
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
                if self.spec.has_manual_memory {
                    let line_txt = self.graph.files[file_id].line_text(line).to_string();
                    if let Some(cap) = parse_c_fixed_array_len(&line_txt, var) {
                        let init_str = init.as_ref().and_then(|e| {
                            self.eval_expr(file_id, e, line, env, depth)
                                .ok()
                                .and_then(|v| v.as_str().map(ToOwned::to_owned))
                        });
                        let bid = self.alloc_block(cap, init_str);
                        self.bind(env, var.clone(), KVal::Ptr(bid));
                        return Control::Next;
                    }
                }
                let lang = self.graph.files[file_id].language;
                match init {
                    Some(expr) => match self.eval_expr(file_id, expr, line, env, depth) {
                        Ok(mut v) => {
                            if self.spec.has_manual_memory
                                && classify_type(lang, ty.as_deref().unwrap_or(""))
                                    .is_signed_int32()
                                && let KVal::Int(i) = v
                                && let Ok(i32v) = i32::try_from(i)
                            {
                                v = KVal::SignedI32(i32v);
                            }
                            self.bind(env, var.clone(), v);
                            Control::Next
                        }
                        Err(ctrl) => ctrl,
                    },
                    None => {
                        if self.spec.has_manual_memory
                            && ty
                                .as_deref()
                                .is_some_and(|t| classify_type(lang, t).is_primitive_scalar())
                            && !self.graph.files[file_id].line_text(line).contains('[')
                        {
                            self.bind(env, var.clone(), KVal::Uninit);
                        } else {
                            self.bind(env, var.clone(), KVal::Unknown);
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
            HirStmt::Break { .. } => Control::Break,
            HirStmt::Continue { .. } => Control::Continue,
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
                    if matches!(sv, KVal::Unknown) {
                        return Control::Halted;
                    }
                    let mut matched_idx = None;
                    for (idx, arm) in arms.iter().enumerate() {
                        for pat in &arm.patterns {
                            if let Ok(pv) = self.eval_expr(file_id, pat, line, env, depth)
                                && vals_equal(&pv, &sv)
                            {
                                matched_idx = Some(idx);
                                break;
                            }
                        }
                        if matched_idx.is_some() {
                            break;
                        }
                    }
                    if let Some(start) = matched_idx {
                        for arm in &arms[start..] {
                            match self.exec_stmts(file_id, &arm.body, env, depth) {
                                Control::Break => return Control::Next,
                                Control::Next => {
                                    // C/Java/JS fallthrough only if arm body had no break;
                                    // stop immediately for single-arm match expressions if non-empty.
                                    if !arm.body.is_empty() {
                                        break;
                                    }
                                }
                                other => return other,
                            }
                        }
                        return Control::Next;
                    }
                    match self.exec_stmts(file_id, default, env, depth) {
                        Control::Break => Control::Next,
                        other => other,
                    }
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
                        self.bind(env, iv.clone(), item);
                        match self.exec_stmts(file_id, body, env, depth) {
                            Control::Next | Control::Continue => {}
                            Control::Break => break,
                            other => return other,
                        }
                    }
                    return Control::Next;
                }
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
                    match self.exec_stmts(file_id, body, env, depth) {
                        Control::Next | Control::Continue => {}
                        Control::Break => return Control::Next,
                        other => return other,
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
                        if let Some(handler) = catches
                            .iter()
                            .find(|c| c.ty.as_deref().is_none_or(axioms::is_div_zero_exception))
                        {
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

    fn apply_assign(&mut self, ac: AssignCtx<'_>, env: &mut Env) -> Control {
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
                    // C pointer dereference write `*p = val`:
                    // If `p` holds a `StackAddr(cid)`, concretely mutate the pointed-to cell!
                    if let Some(KVal::StackAddr(target_cid)) = self.read_var(env, var).cloned() {
                        if let Some(cell) = self.cells.get_mut(target_cid) {
                            *cell = rhs;
                        }
                        return Control::Next;
                    }
                    return self.check_ptr_deref(file_id, var, line, env);
                }
                if op == AssignOp::Assign {
                    self.bind(env, var.clone(), rhs);
                    return Control::Next;
                }
                let cur = self.read_var(env, var).cloned().unwrap_or(KVal::Unknown);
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
                        self.bind(env, var.clone(), nv);
                        Control::Next
                    }
                    Err(ctrl) => ctrl,
                }
            }
            HirTarget::Field { base, field } => {
                let lang = self.graph.files[file_id].language;
                // W3C DOM spec: `.innerHTML` / `.outerHTML` HTML injection sink!
                if axioms::is_w3c_dom_html_prop(field)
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
                // W3C HTML spec: `window.location = url` / `location.href = url` redirect sink (JS/TS only)!
                let base_ident = match base.as_ref() {
                    HirExpr::Ident { name, .. } => Some(name.as_str()),
                    _ => None,
                };
                if axioms::is_w3c_redirect_target(lang, base_ident, field)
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
                // Mutate concrete `KVal::Obj` / `KVal::Map` field in-place on its cell!
                if let Some(bname) = base_ident
                    && let Some(&cid) = env.get(bname)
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
                // Concrete `Map[k] = v` and `List[i] = v` in-place mutation!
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
        expr: &HirExpr,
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
                let lang = self.graph.files[file_id].language;
                if matches!(lang, "php" | "php_only")
                    && axioms::is_php_superglobal(name)
                    && let Some(bv) = &self.boundary_val
                {
                    return Ok(KVal::Record(Box::new(bv.clone())));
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
                    None => {
                        if let Some(bv) = self.boundary_val.clone()
                            && self.is_imported_external(file_id, name)
                        {
                            return Ok(KVal::Record(Box::new(bv)));
                        }
                        Ok(KVal::Unknown)
                    }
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
                if let HirExpr::Ident { name, .. } = inner.as_ref()
                    && let Some(KVal::StackAddr(target_cid)) = self.read_var(env, name).cloned()
                {
                    return Ok(self.cells.get(target_cid).cloned().unwrap_or(KVal::Unknown));
                }
                if self.spec.has_manual_memory
                    && let Some(ptr_var) = deref_ident(inner)
                {
                    let c = self.check_ptr_deref(file_id, &ptr_var, line, env);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                let iv = self.eval_expr(file_id, inner, line, env, depth)?;
                if let KVal::StackAddr(target_cid) = iv {
                    return Ok(self.cells.get(target_cid).cloned().unwrap_or(KVal::Unknown));
                }
                Ok(KVal::Unknown)
            }
            HirExpr::Field { base, field, .. } => {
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
                    KVal::Obj { fields, .. } => fields.get(field).cloned().unwrap_or(KVal::Unknown),
                    KVal::Map(m) => m.get(field).cloned().unwrap_or(KVal::Unknown),
                    KVal::List(v)
                        if matches!(
                            axioms::classify_std_container_method(field),
                            Some(StdContainerMethod::Length)
                        ) =>
                    {
                        KVal::Int(v.len() as i128)
                    }
                    KVal::Str(s)
                        if matches!(
                            axioms::classify_std_container_method(field),
                            Some(StdContainerMethod::Length)
                        ) =>
                    {
                        KVal::Int(s.len() as i128)
                    }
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
                    KVal::Str(s) => {
                        if let Some(i) = idx_val.as_int() {
                            let chars: Vec<char> = s.chars().collect();
                            let len = chars.len() as i128;
                            let resolved = if i < 0 && self.spec.allows_negative_indexing {
                                len + i
                            } else {
                                i
                            };
                            chars
                                .get(resolved as usize)
                                .map(|ch| KVal::Str(ch.to_string()))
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
            HirExpr::Call {
                callee,
                args,
                is_new,
                ..
            } => {
                if *is_new {
                    let ty = callee_qual(callee);
                    self.eval_new(file_id, &ty, args, line, env, depth)
                } else {
                    self.eval_call(file_id, callee, args, line, env, depth)
                }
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
                if let KVal::SignedI32(i) = v
                    && !classify_type(lang, ty).is_signed_int32()
                {
                    return Ok(KVal::Int(i128::from(i)));
                }
                Ok(v)
            }
            _ => Ok(KVal::Unknown),
        }
    }

    fn eval_new(
        &mut self,
        file_id: usize,
        ty: &str,
        args: &[HirArg],
        line: u32,
        env: &mut Env,
        depth: usize,
    ) -> Result<KVal, Control> {
        let leaf = ty
            .split('<')
            .next()
            .unwrap_or(ty)
            .rsplit(['.', ':', '\\'])
            .next()
            .unwrap_or(ty)
            .trim();
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args {
            arg_vals.push(self.eval_expr(file_id, &a.value, line, env, depth)?);
        }
        if axioms::is_stdlib_map_ctor(leaf) {
            return Ok(KVal::Map(HashMap::new()));
        }
        if axioms::is_stdlib_list_ctor(leaf) {
            return Ok(KVal::List(Vec::new()));
        }
        if axioms::is_stdlib_strbuf_ctor(leaf) {
            let init = arg_vals
                .first()
                .and_then(KVal::as_str)
                .unwrap_or("")
                .to_string();
            return Ok(KVal::StrBuf(init));
        }
        let lang = self.graph.files[file_id].language;
        let file_path = self.graph.files[file_id].path.clone();
        if axioms::is_stdlib_file_fn(lang, leaf, ty, false) {
            let path_str = match (
                arg_vals.first().and_then(KVal::as_str),
                arg_vals.get(1).and_then(KVal::as_str),
            ) {
                (Some(a), Some(b)) => Some(format!("{a}/{b}")),
                (Some(a), None) => Some(a.to_string()),
                _ => None,
            };
            if let Some(s) = path_str {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::PathTraversal,
                    value: s.clone(),
                });
                return Ok(KVal::Str(s));
            }
            return Ok(KVal::Unknown);
        }
        if axioms::is_stdlib_shell_call(lang, leaf, ty) {
            let cmd = flatten_cmd_args(&arg_vals);
            if let Some(s) = cmd {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::CommandInjection,
                    value: s,
                });
            }
            return Ok(KVal::Unknown);
        }
        // Repo-defined class instantiation (`new Helper(...)`)!
        if self.graph.resolve_class(file_id, leaf).is_some() {
            let obj = self.instantiate_class(file_id, leaf, depth);
            return Ok(obj);
        }
        Ok(KVal::Unknown)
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
                if op == BinOp::Div
                    && let (KVal::Str(a), KVal::Str(b)) = (&lv, &rv)
                {
                    return Ok(KVal::Str(format!("{a}/{b}")));
                }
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
            BinOp::BitAnd => Ok(match (lv.as_int(), rv.as_int()) {
                (Some(a), Some(b)) => KVal::Int(a & b),
                _ => KVal::Unknown,
            }),
            BinOp::BitOr => Ok(match (lv.as_int(), rv.as_int()) {
                (Some(a), Some(b)) => KVal::Int(a | b),
                _ => KVal::Unknown,
            }),
            BinOp::BitXor => Ok(match (lv.as_int(), rv.as_int()) {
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
                if let (Some(a), Some(b)) = (lv.as_str(), rv.as_str()) {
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
        env: &mut Env,
        depth: usize,
    ) -> Result<KVal, Control> {
        let leaf = callee_leaf(callee);
        let qual = callee_qual(callee);
        let is_method = matches!(callee, HirExpr::Field { .. });
        let lang = self.graph.files[file_id].language;

        // Evaluate receiver (capturing receiver's cell ID if it's a local variable, for in-place mutation!).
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
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args {
            arg_vals.push(self.eval_expr(file_id, &a.value, line, env, depth)?);
        }

        // 0. ISO C / POSIX `noreturn` (`exit`, `abort`, `_exit`) — stops path cleanly!
        if self.spec.has_manual_memory && axioms::is_c_noreturn(leaf) {
            return Err(Control::Exited);
        }

        // 1a. REAL REPO FUNCTION CALL (same-file or unambiguous cross-file HIR replay!)
        if depth < MAX_CALL_DEPTH
            && let HirExpr::Ident { name, .. } = callee
            && let Some((callee_fid, callee_fn)) = self.graph.resolve_fn(file_id, name)
        {
            let params = callee_fn.params.clone();
            let body = callee_fn.body.clone();
            let mut sub_env = Env::new();
            for (p, v) in params.iter().zip(arg_vals.iter()) {
                self.bind(&mut sub_env, p.name.clone(), v.clone());
            }
            for (a, v) in args.iter().zip(arg_vals.iter()) {
                if let Some(ref kw) = a.name {
                    self.bind(&mut sub_env, kw.clone(), v.clone());
                }
            }
            return match self.exec_stmts(callee_fid, &body, &mut sub_env, depth + 1) {
                Control::Return(rv) => Ok(rv),
                Control::Next => Ok(KVal::Null),
                other => Err(other),
            };
        }

        // 1b. REAL REPO METHOD CALL (same-class, `this.m(...)`, `obj.m(...)`, or unambiguous cross-file!)
        if depth < MAX_CALL_DEPTH && is_method {
            let class_hint = match &recv_val {
                KVal::Obj { class_name, .. } => Some(class_name.as_str()),
                _ => None,
            };
            if let Some((callee_fid, cls_name, callee_m)) =
                self.graph.resolve_method(file_id, class_hint, leaf)
            {
                let params = callee_m.params.clone();
                let body = callee_m.body.clone();
                let mut sub_env = Env::new();
                if let Some(rcid) = recv_cell_id {
                    sub_env.insert("this".to_string(), rcid);
                    sub_env.insert("self".to_string(), rcid);
                    sub_env.insert("$this".to_string(), rcid);
                } else {
                    let obj = match &recv_val {
                        KVal::Obj { .. } => recv_val.clone(),
                        _ => self.instantiate_class(callee_fid, &cls_name, depth + 1),
                    };
                    let rcid = self.alloc_cell(obj);
                    sub_env.insert("this".to_string(), rcid);
                    sub_env.insert("self".to_string(), rcid);
                    sub_env.insert("$this".to_string(), rcid);
                }
                let mut arg_iter = arg_vals.iter();
                for p in &params {
                    if axioms::is_receiver_ident(&p.name) {
                        continue;
                    }
                    if let Some(v) = arg_iter.next() {
                        self.bind(&mut sub_env, p.name.clone(), v.clone());
                    }
                }
                for (a, v) in args.iter().zip(arg_vals.iter()) {
                    if let Some(ref kw) = a.name {
                        self.bind(&mut sub_env, kw.clone(), v.clone());
                    }
                }
                return match self.exec_stmts(callee_fid, &body, &mut sub_env, depth + 1) {
                    Control::Return(rv) => Ok(rv),
                    Control::Next => Ok(KVal::Null),
                    other => Err(other),
                };
            }
        }

        // 2. CONCRETE CONTAINER & STRING BUFFER METHODS (`Map`, `List`, `StringBuilder`)
        if let Some(cm) = axioms::classify_std_container_method(leaf) {
            if let Some(rcid) = recv_cell_id {
                match (cm, self.cells.get_mut(rcid)) {
                    (StdContainerMethod::MapPut, Some(KVal::Map(m))) => {
                        if let (Some(k), Some(v)) =
                            (arg_vals.first().and_then(KVal::as_str), arg_vals.get(1))
                        {
                            m.insert(k.to_string(), v.clone());
                            return Ok(KVal::Null);
                        }
                    }
                    (StdContainerMethod::MapGet, Some(KVal::Map(m))) => {
                        if let Some(k) = arg_vals.first().and_then(KVal::as_str) {
                            return Ok(m.get(k).cloned().unwrap_or(KVal::Null));
                        }
                    }
                    (StdContainerMethod::ListAdd, Some(KVal::List(v))) => {
                        if let Some(item) = arg_vals.first() {
                            v.push(item.clone());
                            return Ok(KVal::Bool(true));
                        }
                    }
                    (
                        StdContainerMethod::MapGet | StdContainerMethod::ListGet,
                        Some(KVal::List(v)),
                    ) => {
                        if let Some(i) = arg_vals.first().and_then(KVal::as_int)
                            && let Ok(u) = usize::try_from(i)
                        {
                            return Ok(v.get(u).cloned().unwrap_or(KVal::Null));
                        }
                    }
                    (StdContainerMethod::ListRemove, Some(KVal::List(v))) => {
                        if let Some(i) = arg_vals.first().and_then(KVal::as_int)
                            && let Ok(u) = usize::try_from(i)
                            && u < v.len()
                        {
                            return Ok(v.remove(u));
                        }
                    }
                    (StdContainerMethod::ListRemove, Some(KVal::Map(m))) => {
                        if let Some(k) = arg_vals.first().and_then(KVal::as_str) {
                            return Ok(m.remove(k).unwrap_or(KVal::Null));
                        }
                    }
                    (StdContainerMethod::StrBufAppend, Some(KVal::StrBuf(buf))) => {
                        if let Some(v) = arg_vals.first() {
                            if let Some(s) = v.as_str() {
                                buf.push_str(s);
                            } else if let Some(i) = v.as_int() {
                                buf.push_str(&i.to_string());
                            }
                            return Ok(KVal::StrBuf(buf.clone()));
                        }
                    }
                    (StdContainerMethod::StrBufAppend, Some(KVal::List(v))) => {
                        if let Some(item) = arg_vals.first() {
                            v.push(item.clone());
                            return Ok(KVal::Null);
                        }
                    }
                    _ => {}
                }
            }
            if cm == StdContainerMethod::ToStr
                && let Some(s) = recv_val.as_str()
            {
                return Ok(KVal::Str(s.to_string()));
            }
            if cm == StdContainerMethod::Length {
                let target = if is_method {
                    Some(&recv_val)
                } else {
                    arg_vals.first()
                };
                match target {
                    Some(KVal::Str(s)) | Some(KVal::StrBuf(s)) => {
                        return Ok(KVal::Int(s.len() as i128));
                    }
                    Some(KVal::List(v)) => return Ok(KVal::Int(v.len() as i128)),
                    Some(KVal::Map(m)) => return Ok(KVal::Int(m.len() as i128)),
                    Some(KVal::Ptr(bid)) => {
                        if let Some(b) = self.heap.get(*bid)
                            && let Some(ref c) = b.content
                        {
                            return Ok(KVal::Int(c.len() as i128));
                        }
                    }
                    _ => {}
                }
            }
        }

        // Standard collection/buffer constructor called without `new` (Python/JS `dict()`, `list()`)
        if !is_method {
            if axioms::is_stdlib_map_ctor(leaf) {
                return Ok(KVal::Map(HashMap::new()));
            }
            if axioms::is_stdlib_list_ctor(leaf) {
                return Ok(KVal::List(Vec::new()));
            }
            if axioms::is_stdlib_strbuf_ctor(leaf) {
                let init = arg_vals
                    .first()
                    .and_then(KVal::as_str)
                    .unwrap_or("")
                    .to_string();
                return Ok(KVal::StrBuf(init));
            }
        }

        // 4. MID-BODY EXTERNAL BOUNDARY I/O READS (ISO/POSIX `getenv`, `fgets`, `scanf`, `read`, `recv`)
        if axioms::is_stdlib_env_or_stdin_read(leaf, &qual)
            && let Some(bv) = &self.boundary_val
        {
            return Ok(bv.clone());
        }
        if self.spec.has_manual_memory {
            if axioms::is_c_io_buf_read(leaf) {
                if let Some(first_arg) = args.first()
                    && let Some(ptr_var) = deref_ident(&first_arg.value)
                {
                    let c = self.check_ptr_deref(file_id, &ptr_var, line, env);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                if let Some(KVal::Ptr(bid)) = arg_vals.first()
                    && let Some(bv) = self.boundary_val.clone()
                    && let Some(s) = bv.as_str()
                    && let Some(block) = self.heap.get_mut(*bid)
                {
                    // `gets(buf)` is unbounded -> concrete overflow if `s.len() >= capacity`!
                    let max_write = arg_vals
                        .get(1)
                        .and_then(KVal::as_int)
                        .and_then(|n| usize::try_from(n).ok());
                    if max_write.is_none() && s.len() >= block.capacity {
                        return Err(Control::Fault(ConcreteFault {
                            file: self.graph.files[file_id].path.clone(),
                            line,
                            kind: ViolationKind::BufferOverflow,
                            summary: format!(
                                "Concrete HIR replay unbounded input wrote {} bytes into capacity {}",
                                s.len() + 1,
                                block.capacity
                            ),
                            eval_detail: format!(
                                "gets(cap={}, len={})",
                                block.capacity,
                                s.len() + 1
                            ),
                        }));
                    }
                    let written = match max_write {
                        Some(lim) if lim > 0 => {
                            if lim > block.capacity {
                                return Err(Control::Fault(ConcreteFault {
                                    file: self.graph.files[file_id].path.clone(),
                                    line,
                                    kind: ViolationKind::BufferOverflow,
                                    summary: format!(
                                        "Concrete HIR replay read limit {lim} exceeds buffer capacity {}",
                                        block.capacity
                                    ),
                                    eval_detail: format!(
                                        "read_cap(cap={}, lim={lim})",
                                        block.capacity
                                    ),
                                }));
                            }
                            s.chars().take(lim.saturating_sub(1)).collect()
                        }
                        _ => s.to_string(),
                    };
                    block.content = Some(written);
                    return Ok(KVal::Ptr(*bid));
                }
                return Ok(KVal::Unknown);
            }
            if axioms::is_posix_fd_read(leaf) {
                if let Some(KVal::Ptr(bid)) = arg_vals.get(1)
                    && let Some(block) = self.heap.get_mut(*bid)
                {
                    if let Some(n) = arg_vals
                        .get(2)
                        .and_then(KVal::as_int)
                        .and_then(|v| usize::try_from(v).ok())
                        && n > block.capacity
                    {
                        return Err(Control::Fault(ConcreteFault {
                            file: self.graph.files[file_id].path.clone(),
                            line,
                            kind: ViolationKind::BufferOverflow,
                            summary: format!(
                                "Concrete HIR replay `{leaf}` requested {n} bytes into capacity {}",
                                block.capacity
                            ),
                            eval_detail: format!("{leaf}(cap={}, n={n})", block.capacity),
                        }));
                    }
                    if let Some(bv) = self.boundary_val.clone()
                        && let Some(s) = bv.as_str()
                    {
                        block.content = Some(s.to_string());
                        return Ok(KVal::Int(s.len() as i128));
                    }
                }
                return Ok(KVal::Unknown);
            }
            if axioms::is_c_scanf(leaf) {
                if let Some(bv) = self.boundary_val.clone() {
                    let mut filled = 0i128;
                    for av in &arg_vals {
                        match av {
                            KVal::StackAddr(cid) => {
                                if let Some(cell) = self.cells.get_mut(*cid) {
                                    *cell = bv.clone();
                                    filled += 1;
                                }
                            }
                            KVal::Ptr(bid) => {
                                if let Some(s) = bv.as_str()
                                    && let Some(block) = self.heap.get_mut(*bid)
                                {
                                    if s.len() >= block.capacity {
                                        return Err(Control::Fault(ConcreteFault {
                                            file: self.graph.files[file_id].path.clone(),
                                            line,
                                            kind: ViolationKind::BufferOverflow,
                                            summary: format!(
                                                "Concrete HIR replay `{leaf}` wrote {} bytes into capacity {}",
                                                s.len() + 1,
                                                block.capacity
                                            ),
                                            eval_detail: format!(
                                                "{leaf}(cap={}, len={})",
                                                block.capacity,
                                                s.len() + 1
                                            ),
                                        }));
                                    }
                                    block.content = Some(s.to_string());
                                    filled += 1;
                                }
                            }
                            _ => {}
                        }
                    }
                    return Ok(KVal::Int(filled));
                }
                return Ok(KVal::Unknown);
            }

            // 5. ISO C HEAP & FILE LIFECYCLE (`malloc`, `calloc`, `realloc`, `free`, `fopen`, `fclose`, `memcpy`, `strcpy`, `sprintf`)
            if axioms::is_c_allocator(leaf) {
                let idx = self.alloc_count;
                self.alloc_count += 1;
                if self.fail_alloc_at == Some(idx) {
                    return Ok(KVal::Null);
                }
                let cap = if axioms::is_c_calloc(leaf) {
                    let a = arg_vals
                        .first()
                        .and_then(KVal::as_int)
                        .and_then(|n| usize::try_from(n).ok())
                        .unwrap_or(1);
                    let b = arg_vals
                        .get(1)
                        .and_then(KVal::as_int)
                        .and_then(|n| usize::try_from(n).ok())
                        .unwrap_or(8);
                    a.saturating_mul(b)
                } else if axioms::is_c_realloc(leaf) {
                    if let Some(KVal::Ptr(old_bid)) = arg_vals.first()
                        && let Some(old_blk) = self.heap.get_mut(*old_bid)
                    {
                        old_blk.state = HeapState::Freed(line);
                    }
                    arg_vals
                        .get(1)
                        .and_then(KVal::as_int)
                        .and_then(|n| usize::try_from(n).ok())
                        .unwrap_or(64)
                } else {
                    arg_vals
                        .first()
                        .and_then(KVal::as_int)
                        .and_then(|n| usize::try_from(n).ok())
                        .unwrap_or(64)
                };
                let bid = self.alloc_block(cap, None);
                return Ok(KVal::Ptr(bid));
            }
            if axioms::is_c_file_open(leaf) {
                // Also record P1 path-traversal if argument is a concrete path!
                if let Some(s) = arg_vals.first().and_then(KVal::as_str) {
                    self.p1_obs.push(P1Observation {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::PathTraversal,
                        value: s.to_string(),
                    });
                }
                let idx = self.alloc_count;
                self.alloc_count += 1;
                if self.fail_alloc_at == Some(idx) {
                    return Ok(KVal::Null);
                }
                let bid = self.alloc_block(1, None);
                return Ok(KVal::Ptr(bid));
            }
            if axioms::is_c_free(leaf) || axioms::is_c_file_close(leaf) {
                if let Some(val) = arg_vals.first() {
                    match val {
                        KVal::Null => return Ok(KVal::Null),
                        KVal::Ptr(bid) => {
                            if let Some(block) = self.heap.get_mut(*bid) {
                                if let HeapState::Freed(first_line) = block.state {
                                    return Err(Control::Fault(ConcreteFault {
                                        file: self.graph.files[file_id].path.clone(),
                                        line,
                                        kind: ViolationKind::DoubleFree,
                                        summary: format!(
                                            "Concrete HIR replay double-released block #{bid} (released at L{first_line}, again at L{line})"
                                        ),
                                        eval_detail: format!(
                                            "{leaf}(blk#{bid})@L{first_line} -> {leaf}(blk#{bid})@L{line}"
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
            if axioms::is_c_mem_op(leaf) {
                if let Some(first_arg) = args.first()
                    && let Some(ptr_var) = deref_ident(&first_arg.value)
                {
                    let c = self.check_ptr_deref(file_id, &ptr_var, line, env);
                    if !matches!(c, Control::Next) {
                        return Err(c);
                    }
                }
                if axioms::is_c_strcpy(leaf)
                    && let Some(KVal::Ptr(bid)) = arg_vals.first()
                {
                    let src_str = arg_vals.get(1).and_then(|v| self.resolve_c_str(v));
                    if let (Some(src), Some(block)) = (src_str, self.heap.get_mut(*bid)) {
                        if src.len() >= block.capacity {
                            return Err(Control::Fault(ConcreteFault {
                                file: self.graph.files[file_id].path.clone(),
                                line,
                                kind: ViolationKind::BufferOverflow,
                                summary: format!(
                                    "Concrete HIR replay {leaf} wrote {} bytes into capacity {}",
                                    src.len() + 1,
                                    block.capacity
                                ),
                                eval_detail: format!(
                                    "{leaf}(cap={}, len={})",
                                    block.capacity,
                                    src.len() + 1
                                ),
                            }));
                        }
                        block.content = Some(src);
                    }
                } else if axioms::is_c_bounded_mem_op(leaf)
                    && let (Some(KVal::Ptr(bid)), Some(n)) = (
                        arg_vals.first(),
                        arg_vals
                            .get(2)
                            .and_then(KVal::as_int)
                            .and_then(|v| usize::try_from(v).ok()),
                    )
                    && let Some(block) = self.heap.get(*bid)
                    && n > block.capacity
                {
                    return Err(Control::Fault(ConcreteFault {
                        file: self.graph.files[file_id].path.clone(),
                        line,
                        kind: ViolationKind::BufferOverflow,
                        summary: format!(
                            "Concrete HIR replay {leaf} wrote {n} bytes into capacity {}",
                            block.capacity
                        ),
                        eval_detail: format!("{leaf}(cap={}, n={n})", block.capacity),
                    }));
                } else if axioms::is_c_sprintf(leaf)
                    && let (Some(KVal::Ptr(bid)), Some(fmt)) =
                        (arg_vals.first(), arg_vals.get(1).and_then(KVal::as_str))
                {
                    let rest = KVal::List(arg_vals.iter().skip(2).cloned().collect());
                    let rendered = format_percent_concrete(fmt, &rest);
                    if let Some(block) = self.heap.get_mut(*bid) {
                        if rendered.len() >= block.capacity {
                            return Err(Control::Fault(ConcreteFault {
                                file: self.graph.files[file_id].path.clone(),
                                line,
                                kind: ViolationKind::BufferOverflow,
                                summary: format!(
                                    "Concrete HIR replay sprintf wrote {} bytes into capacity {}",
                                    rendered.len() + 1,
                                    block.capacity
                                ),
                                eval_detail: format!(
                                    "sprintf(cap={}, len={})",
                                    block.capacity,
                                    rendered.len() + 1
                                ),
                            }));
                        }
                        block.content = Some(rendered);
                    }
                }
                return Ok(KVal::Null);
            }
        }

        // 6. LANGUAGE STDLIB COERCIONS & PURE TRANSFORMS (exact real semantics!)
        if axioms::is_stdlib_int_parse(leaf) {
            let Some(v) = arg_vals.first() else {
                return Ok(KVal::Unknown);
            };
            if let Some(i) = v.as_int() {
                return Ok(KVal::Int(i));
            }
            if let Some(s) = self.resolve_c_str(v) {
                return match s.trim().parse::<i128>() {
                    Ok(parsed) => Ok(KVal::Int(parsed)),
                    Err(_) => Err(Control::Throw("ValueError".to_string())),
                };
            }
            return Ok(KVal::Unknown);
        }
        if axioms::is_stdlib_str_wrapper(leaf) {
            return Ok(match arg_vals.first() {
                Some(v) if v.as_str().is_some() => KVal::Str(v.as_str().unwrap_or("").to_string()),
                Some(KVal::Int(i)) => KVal::Str(i.to_string()),
                Some(KVal::SignedI32(i)) => KVal::Str(i.to_string()),
                Some(KVal::Bool(b)) => KVal::Str(b.to_string()),
                _ => KVal::Unknown,
            });
        }
        if axioms::is_stdlib_url_decode(leaf, &qual) {
            return Ok(arg_vals
                .first()
                .and_then(KVal::as_str)
                .map_or(KVal::Unknown, |s| KVal::Str(s.to_string())));
        }
        if axioms::is_stdlib_sprintf(leaf, &qual) {
            return Ok(if let Some(fmt) = arg_vals.first().and_then(KVal::as_str) {
                let rest = KVal::List(arg_vals.iter().skip(1).cloned().collect());
                KVal::Str(format_percent_concrete(fmt, &rest))
            } else {
                KVal::Unknown
            });
        }
        if axioms::is_ecma_json_parse(&qual) {
            return Ok(match arg_vals.first().and_then(KVal::as_str) {
                Some(s) => KVal::Record(Box::new(KVal::Str(s.to_string()))),
                _ => KVal::Unknown,
            });
        }
        if axioms::is_stdlib_html_escape_ext(leaf, &qual) {
            let Some(s) = arg_vals.first().and_then(KVal::as_str) else {
                return Ok(KVal::Unknown);
            };
            let escaped = s
                .replace('&', "&amp;")
                .replace('<', "&lt;")
                .replace('>', "&gt;")
                .replace('"', "&quot;")
                .replace('\'', "&#x27;");
            return Ok(KVal::Str(escaped));
        }
        if axioms::is_stdlib_shell_quote(&qual) {
            let Some(s) = arg_vals.first().and_then(KVal::as_str) else {
                return Ok(KVal::Unknown);
            };
            let quoted = format!("'{}'", s.replace('\'', "'\"'\"'"));
            return Ok(KVal::Str(quoted));
        }
        if axioms::is_stdlib_path_basename(leaf, &qual) {
            let Some(s) = arg_vals.first().and_then(KVal::as_str) else {
                return Ok(KVal::Unknown);
            };
            let base = s.replace('\\', "/");
            let last = base.rsplit('/').next().unwrap_or("").to_string();
            return Ok(KVal::Str(last));
        }
        if axioms::is_stdlib_path_join(&qual) {
            let mut parts = Vec::new();
            for v in &arg_vals {
                let Some(s) = v.as_str() else {
                    return Ok(KVal::Unknown);
                };
                parts.push(s);
            }
            return Ok(KVal::Str(parts.join("/")));
        }
        if let Some(s) = recv_val.as_str()
            && let Some(m) = axioms::classify_std_str_method(leaf)
        {
            match m {
                StdStrMethod::Trim => return Ok(KVal::Str(s.trim().to_string())),
                StdStrMethod::Lower => return Ok(KVal::Str(s.to_ascii_lowercase())),
                StdStrMethod::Upper => return Ok(KVal::Str(s.to_ascii_uppercase())),
                StdStrMethod::StartsWith => {
                    if let Some(pref) = arg_vals.first().and_then(KVal::as_str) {
                        return Ok(KVal::Bool(s.starts_with(pref)));
                    }
                }
                StdStrMethod::EndsWith => {
                    if let Some(suf) = arg_vals.first().and_then(KVal::as_str) {
                        return Ok(KVal::Bool(s.ends_with(suf)));
                    }
                }
                StdStrMethod::Contains => {
                    if let Some(sub) = arg_vals.first().and_then(KVal::as_str) {
                        return Ok(KVal::Bool(s.contains(sub)));
                    }
                }
                StdStrMethod::Concat => {
                    if let Some(other) = arg_vals.first().and_then(KVal::as_str) {
                        return Ok(KVal::Str(format!("{s}{other}")));
                    }
                }
                StdStrMethod::Replace => {
                    if let (Some(from), Some(to)) = (
                        arg_vals.first().and_then(KVal::as_str),
                        arg_vals.get(1).and_then(KVal::as_str),
                    ) {
                        return Ok(KVal::Str(s.replace(from, to)));
                    }
                }
                StdStrMethod::Substring => {
                    let chars: Vec<char> = s.chars().collect();
                    if let Some(start) = arg_vals
                        .first()
                        .and_then(KVal::as_int)
                        .and_then(|v| usize::try_from(v).ok())
                    {
                        let end = arg_vals
                            .get(1)
                            .and_then(KVal::as_int)
                            .and_then(|v| usize::try_from(v).ok())
                            .unwrap_or(chars.len())
                            .min(chars.len());
                        if start <= end {
                            let sub: String = chars[start..end].iter().collect();
                            return Ok(KVal::Str(sub));
                        }
                    }
                }
                StdStrMethod::CharAt => {
                    if let Some(idx) = arg_vals
                        .first()
                        .and_then(KVal::as_int)
                        .and_then(|v| usize::try_from(v).ok())
                        && let Some(ch) = s.chars().nth(idx)
                    {
                        return Ok(KVal::Str(ch.to_string()));
                    }
                }
                StdStrMethod::Format => {
                    return Ok(KVal::Str(format_brace_concrete(s, args, &arg_vals)));
                }
            }
        }

        // 7. POSIX / OS / W3C EXECUTION SINKS (recorded as concrete P1 observations!)
        let file_path = self.graph.files[file_id].path.clone();
        if axioms::is_stdlib_code_eval(lang, leaf, is_method)
            && let Some(s) = positional_kval(args, &arg_vals, 0).and_then(|v| self.resolve_c_str(v))
        {
            self.p1_obs.push(P1Observation {
                file: file_path,
                line,
                kind: ViolationKind::CodeInjection,
                value: s,
            });
            return Ok(KVal::Unknown);
        }
        let is_shell = axioms::is_stdlib_shell_call(lang, leaf, &qual)
            && (!qual.contains("subprocess") || has_shell_true_kw(args));
        if is_shell && let Some(s) = flatten_cmd_args_with_heap(self, &arg_vals) {
            self.p1_obs.push(P1Observation {
                file: file_path,
                line,
                kind: ViolationKind::CommandInjection,
                value: s,
            });
            return Ok(KVal::Unknown);
        }
        let is_file_method = axioms::is_stdlib_file_method(leaf) && is_method;
        let is_file_fn = axioms::is_stdlib_file_fn(lang, leaf, &qual, is_method);
        if is_file_method || is_file_fn {
            let p_str = if is_file_method {
                recv_val.as_str().map(ToOwned::to_owned)
            } else {
                positional_kval(args, &arg_vals, 0).and_then(|v| self.resolve_c_str(v))
            };
            if let Some(s) = p_str {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::PathTraversal,
                    value: s,
                });
            }
            return Ok(KVal::Unknown);
        }
        if (axioms::is_w3c_document_write(&qual)
            || axioms::is_stdlib_raw_output_sink(lang, leaf, &qual))
            && let Some(s) = positional_kval(args, &arg_vals, 0).and_then(|v| self.resolve_c_str(v))
        {
            self.p1_obs.push(P1Observation {
                file: file_path,
                line,
                kind: ViolationKind::CrossSiteScripting,
                value: s,
            });
            return Ok(KVal::Unknown);
        }

        // RFC 9110 header setter with literal `"Location"` header key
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

        // 8. GRAMMAR-INFERRED EXTERNAL SINKS (ZERO framework names!)
        // When ANY external/undefined call receives a concrete SQL or HTML string,
        // verify it purely via Ironoak's real SQL/HTML parsers!
        let primary_str = positional_kval(args, &arg_vals, 0)
            .and_then(|v| self.resolve_c_str(v))
            .or_else(|| {
                if positional_kval(args, &arg_vals, 0)
                    .and_then(KVal::as_int)
                    .is_some()
                {
                    positional_kval(args, &arg_vals, 1).and_then(|v| self.resolve_c_str(v))
                } else {
                    None
                }
            });
        if let Some(s) = primary_str {
            let non_html_ct = is_non_html_content_type(args);
            if is_concrete_sql_statement(&s) {
                self.p1_obs.push(P1Observation {
                    file: file_path.clone(),
                    line,
                    kind: ViolationKind::SqlInjection,
                    value: s.clone(),
                });
            }
            if !non_html_ct && contains_concrete_html_markup(&s) {
                self.p1_obs.push(P1Observation {
                    file: file_path,
                    line,
                    kind: ViolationKind::CrossSiteScripting,
                    value: s,
                });
            }
        }

        // 9. EXTERNAL RECORD ACCESSOR (e.g. `req.getParameter("k")`, `request.cookies.get("k")`,
        // `obj.sym_0("k")` — ZERO method name lists! Runs AFTER stdlib transforms & sinks.)
        if let KVal::Record(inner) = &recv_val
            && args.len() <= 2
            && axioms::classify_std_str_method(leaf).is_none()
            && !axioms::is_stdlib_file_method(leaf)
        {
            return Ok(KVal::Record(inner.clone()));
        }

        Ok(KVal::Unknown)
    }

    fn resolve_c_str(&self, val: &KVal) -> Option<String> {
        if let Some(s) = val.as_str() {
            return Some(s.to_string());
        }
        if let KVal::Ptr(bid) = val
            && let Some(b) = self.heap.get(*bid)
        {
            return b.content.clone();
        }
        None
    }

    fn check_ptr_deref(&self, file_id: usize, var: &str, line: u32, env: &Env) -> Control {
        let Some(v) = self.read_var(env, var) else {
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
        let cap = match self.read_var(env, &var) {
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

fn verify_p1_proof(
    graph: &CodeGraph,
    gf: &GraphFile,
    hir_fn: Option<&HirFn>,
    body: &[HirStmt],
    spec: LangSpec,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let atk_inputs = proof.attack_inputs.as_deref().unwrap_or(&[]);
    if proof.attack_inputs.is_none() && proof.attack_boundary_val.is_none() {
        return None;
    }

    // Run A: Concrete HIR replay on `x_benign`
    let mut vm_benign = KernelVm::new(graph, spec, proof, proof.boundary_val.as_ref());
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

    // Run B: Concrete HIR replay on `x_attack`
    let mut vm_attack = KernelVm::new(graph, spec, proof, proof.attack_boundary_val.as_ref());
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

    let (src, benign_txt, atk_txt) = summarize_diff_inputs(
        &proof.inputs,
        atk_inputs,
        proof.boundary_val.as_ref(),
        proof.attack_boundary_val.as_ref(),
    );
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
    hir_fn: Option<&HirFn>,
    body: &[HirStmt],
    spec: LangSpec,
    proof: &ProofObject,
) -> Option<VerifiedWitness> {
    let mut vm = KernelVm::new(graph, spec, proof, proof.boundary_val.as_ref());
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
    } else if let Some(bv) = &proof.boundary_val {
        WitnessInput::ConcreteValue {
            param: "boundary_io".to_string(),
            value: format_concrete_val(bv),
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

// --- Pure Formatting & Language Spec Helpers ---

fn eval_literal(lit: &HirLiteral) -> KVal {
    match lit {
        HirLiteral::Int(i) => KVal::Int(i128::from(*i)),
        HirLiteral::Bool(b) => KVal::Bool(*b),
        HirLiteral::Str(s) => KVal::Str(s.clone()),
        HirLiteral::Null => KVal::Null,
        _ => KVal::Unknown,
    }
}

fn flatten_cmd_args(arg_vals: &[KVal]) -> Option<String> {
    if let Some(s) = arg_vals.first().and_then(KVal::as_str) {
        return Some(s.to_string());
    }
    if let Some(KVal::List(elems)) = arg_vals.first() {
        let parts: Vec<&str> = elems.iter().filter_map(KVal::as_str).collect();
        if !parts.is_empty() {
            return Some(parts.join(" "));
        }
    }
    None
}

fn flatten_cmd_args_with_heap(vm: &KernelVm<'_>, arg_vals: &[KVal]) -> Option<String> {
    if let Some(first) = arg_vals.first() {
        if let Some(s) = vm.resolve_c_str(first) {
            // If multiple string args (e.g. `exec.Command("sh", "-c", cmd)`), join all string args.
            if arg_vals.len() > 1 {
                let mut parts = vec![s];
                for v in &arg_vals[1..] {
                    if let Some(p) = vm.resolve_c_str(v) {
                        parts.push(p);
                    }
                }
                return Some(parts.join(" "));
            }
            return Some(s);
        }
        if let KVal::List(elems) = first {
            let parts: Vec<String> = elems.iter().filter_map(|v| vm.resolve_c_str(v)).collect();
            if !parts.is_empty() {
                return Some(parts.join(" "));
            }
        }
    }
    None
}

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
        (KVal::StackAddr(x), KVal::StackAddr(y)) => x == y,
        _ => false,
    }
}

fn summarize_diff_inputs(
    benign: &[(String, ConcreteVal)],
    attack: &[(String, ConcreteVal)],
    b_bound: Option<&ConcreteVal>,
    a_bound: Option<&ConcreteVal>,
) -> (String, String, String) {
    for ((k, bv), (_, av)) in benign.iter().zip(attack.iter()) {
        if bv != av {
            return (k.clone(), format_concrete_val(bv), format_concrete_val(av));
        }
    }
    if let (Some(bv), Some(av)) = (b_bound, a_bound)
        && bv != av
    {
        return (
            "boundary_io".to_string(),
            format_concrete_val(bv),
            format_concrete_val(av),
        );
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

fn has_shell_true_kw(args: &[HirArg]) -> bool {
    args.iter().any(|a| {
        a.name.as_deref().is_some_and(axioms::is_shell_kwarg)
            && matches!(
                a.value,
                HirExpr::Lit {
                    value: HirLiteral::Bool(true),
                    ..
                }
            )
    })
}

fn is_non_html_content_type(args: &[HirArg]) -> bool {
    args.iter().any(|a| {
        a.name.as_deref().is_some_and(|kw| {
            matches!(
                &a.value,
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } if axioms::is_non_html_media_type(kw, s)
            )
        })
    })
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
                        KVal::Str(s) | KVal::StrBuf(s) => out.push_str(s),
                        KVal::Int(x) => out.push_str(&x.to_string()),
                        KVal::SignedI32(x) => out.push_str(&x.to_string()),
                        KVal::Record(inner) => {
                            if let Some(s) = inner.as_str() {
                                out.push_str(s);
                            }
                        }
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
                    KVal::Str(s) | KVal::StrBuf(s) => out.push_str(s),
                    KVal::Int(x) => out.push_str(&x.to_string()),
                    KVal::SignedI32(x) => out.push_str(&x.to_string()),
                    KVal::Record(inner) => {
                        if let Some(s) = inner.as_str() {
                            out.push_str(s);
                        }
                    }
                    _ => {}
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}
