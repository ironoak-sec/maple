//! Bounded deterministic concrete MIR interpreter (`MirVm`).

use std::collections::{BTreeMap, BTreeSet};

use maple_ir::{
    AllocKind, BlockId, Callee, GlobalId, LocalId, MirFn, MirInstKind, MirModule, MirTerm, MirType,
    Operand, Place, Rvalue,
};

use crate::libc_models::{self, FailureClass};
use crate::noninterf::is_external_input_call;
use crate::value::{ConcreteHeap, ConcreteRegion, ConcreteVal, eval_binop, eval_cast, eval_unop};
use crate::{FaultKind, ObservedFault};

pub const MAX_VM_STEPS: usize = 512;
pub const MAX_LOOP_ITERS: usize = 64;
pub const MAX_CALL_DEPTH: u8 = 4;
pub const MAX_REGIONS: usize = 128;

/// Failure-injection controls used to probe error-handling paths concretely.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FailureInjection {
    pub fail_call_span: Option<(u32, u32)>,
    pub fail_all_fallible: bool,
    pub snprintf_trunc_return: Option<i128>,
}

/// Logged outcome of a single conditional branch, used by the concolic flipper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchRecord {
    pub span: (u32, u32),
    pub cond_local: Option<LocalId>,
    pub taken: bool,
    pub then_bb: BlockId,
    pub else_bb: BlockId,
}

/// Complete telemetry returned by one concrete VM execution.
#[derive(Clone, Debug, Default)]
pub struct RunReport {
    pub observed: Vec<ObservedFault>,
    pub reached_target: bool,
    pub saw_unknown: bool,
    pub hit_step_limit: bool,
    pub injected_failure: bool,
    pub failed_call_name: Option<String>,
    pub failed_dst_uninit: bool,
    pub failed_dst_preinit: bool,
    pub failed_call_observed_from: Option<usize>,
    pub target_call_observed_from: Option<usize>,
    pub branched_on_param_after_fail: bool,
    pub wrong_sentinel_cmp: Option<(u32, u32, String)>,
    pub return_val: Option<ConcreteVal>,
    pub steps: usize,
    pub branches: Vec<BranchRecord>,
    pub param_names: Vec<String>,
}

pub(crate) struct CallFrame {
    pub(crate) locals: Vec<ConcreteVal>,
    pub(crate) addr_regions: BTreeMap<LocalId, usize>,
    injected_locals: BTreeMap<LocalId, FailureClass>,
    param_derived_locals: BTreeSet<LocalId>,
    cmp_origins: BTreeMap<LocalId, Option<LocalId>>,
    block_visits: BTreeMap<BlockId, usize>,
}

impl CallFrame {
    fn new(func: &MirFn, args: Vec<ConcreteVal>, seed_params: bool) -> Self {
        let mut locals = vec![ConcreteVal::Uninit; func.locals.len()];
        let mut param_derived_locals = BTreeSet::new();
        for (i, param_id) in func.params.iter().enumerate() {
            let val = args.get(i).cloned().unwrap_or(ConcreteVal::Unknown);
            if param_id.index() < locals.len() {
                locals[param_id.index()] = val;
            }
            if seed_params {
                param_derived_locals.insert(*param_id);
            }
        }
        Self {
            locals,
            addr_regions: BTreeMap::new(),
            injected_locals: BTreeMap::new(),
            param_derived_locals,
            cmp_origins: BTreeMap::new(),
            block_visits: BTreeMap::new(),
        }
    }
}

/// Deterministic concrete interpreter over lowered [`MirModule`]s.
pub struct MirVm<'a> {
    pub(crate) modules: &'a [MirModule],
    pub(crate) heap: ConcreteHeap,
    pub(crate) globals: BTreeMap<(u32, GlobalId), ConcreteVal>,
    pub(crate) observed: Vec<ObservedFault>,
    pub(crate) injection: FailureInjection,
    pub(crate) target_span: Option<(u32, u32)>,
    pub(crate) best_fail_call_span: Option<(u32, u32)>,
    pub(crate) reached_target: bool,
    pub(crate) saw_unknown: bool,
    pub(crate) hit_step_limit: bool,
    pub(crate) injected_failure: bool,
    pub(crate) failed_call_name: Option<String>,
    pub(crate) failed_dst_uninit: bool,
    pub(crate) failed_dst_preinit: bool,
    pub(crate) failed_call_observed_from: Option<usize>,
    pub(crate) target_call_observed_from: Option<usize>,
    pub(crate) branched_on_param_after_fail: bool,
    pub(crate) param_derived_regions: BTreeSet<usize>,
    pub(crate) wrong_sentinel_cmp: Option<(u32, u32, String)>,
    pub(crate) steps: usize,
    pub(crate) branches: Vec<BranchRecord>,
    pub(crate) initialized_globals: BTreeSet<u32>,
}

impl<'a> MirVm<'a> {
    pub fn new(
        modules: &'a [MirModule],
        injection: FailureInjection,
        target_span: Option<(u32, u32)>,
    ) -> Self {
        Self {
            modules,
            heap: ConcreteHeap::new(MAX_REGIONS),
            globals: BTreeMap::new(),
            observed: Vec::new(),
            injection,
            target_span,
            best_fail_call_span: None,
            reached_target: false,
            saw_unknown: false,
            hit_step_limit: false,
            injected_failure: false,
            failed_call_name: None,
            failed_dst_uninit: false,
            failed_dst_preinit: false,
            failed_call_observed_from: None,
            target_call_observed_from: None,
            branched_on_param_after_fail: false,
            param_derived_regions: BTreeSet::new(),
            wrong_sentinel_cmp: None,
            steps: 0,
            branches: Vec::new(),
            initialized_globals: BTreeSet::new(),
        }
    }

    /// Exposes mutable heap access for witness input initialization.
    pub fn heap_mut(&mut self) -> &mut ConcreteHeap {
        &mut self.heap
    }

    /// Allocates an initialized buffer region for a pointer parameter.
    pub fn alloc_param_buffer(
        &mut self,
        elem_bytes: usize,
        cap_elems: usize,
        init_str: Option<&str>,
        zeroed: bool,
    ) -> ConcreteVal {
        let default_val = if zeroed {
            ConcreteVal::Int(0, (elem_bytes.min(8) * 8) as u8, true)
        } else {
            ConcreteVal::Uninit
        };
        let init_len = if zeroed { cap_elems } else { 0 };
        let mut reg = ConcreteRegion::new(
            AllocKind::Param,
            elem_bytes,
            cap_elems,
            default_val,
            init_len,
            (0, 0),
        );
        if let Some(s) = init_str {
            let take = s.len().min(cap_elems.saturating_sub(1));
            reg.str_val = Some(s[..take].to_string());
            reg.init_len = take.saturating_add(1).min(cap_elems);
        }
        match self.heap.alloc(reg) {
            Some(region) => ConcreteVal::Ptr { region, offset: 0 },
            None => ConcreteVal::Unknown,
        }
    }

    /// Runs `func` from `BlockId(0)` with concrete `args`.
    pub fn run_fn(&mut self, func: &MirFn, args: Vec<ConcreteVal>) -> RunReport {
        if let Some(fail_span) = self.injection.fail_call_span {
            self.best_fail_call_span = find_tightest_call_span(func, fail_span);
        }
        self.init_module_globals(func.file_id);
        let return_val = self.exec_fn(func, args, 0);
        if self.heap.hit_region_limit {
            self.hit_step_limit = true;
        }
        let param_names = func
            .params
            .iter()
            .filter_map(|p| func.locals.get(p.index()).map(|l| l.name.clone()))
            .collect();
        RunReport {
            observed: self.observed.clone(),
            reached_target: self.reached_target,
            saw_unknown: self.saw_unknown,
            hit_step_limit: self.hit_step_limit,
            injected_failure: self.injected_failure,
            failed_call_name: self.failed_call_name.clone(),
            failed_dst_uninit: self.failed_dst_uninit,
            failed_dst_preinit: self.failed_dst_preinit,
            failed_call_observed_from: self.failed_call_observed_from,
            target_call_observed_from: self.target_call_observed_from,
            branched_on_param_after_fail: self.branched_on_param_after_fail,
            wrong_sentinel_cmp: self.wrong_sentinel_cmp.clone(),
            return_val,
            steps: self.steps,
            branches: self.branches.clone(),
            param_names,
        }
    }

    fn init_module_globals(&mut self, file_id: u32) {
        if !self.initialized_globals.insert(file_id) {
            return;
        }
        let Some(module) = self.modules.iter().find(|m| m.file_id == file_id) else {
            return;
        };
        for g in &module.globals {
            let val =
                match &g.init_const {
                    Some(op) => match op {
                        Operand::ConstInt(v, MirType::Int { bits, signed }) => {
                            ConcreteVal::Int(*v, *bits, *signed)
                        }
                        Operand::ConstInt(v, _) => ConcreteVal::Int(*v, 32, true),
                        Operand::ConstFloat(x, _) => ConcreteVal::Float(*x),
                        Operand::ConstBool(b) => ConcreteVal::Bool(*b),
                        Operand::ConstStr(s) => ConcreteVal::Str(s.clone()),
                        Operand::ConstNull => ConcreteVal::Null,
                        _ => ConcreteVal::Unknown,
                    },
                    None if g.is_static_array => {
                        let reg = ConcreteRegion::new(
                            AllocKind::Static,
                            1,
                            64,
                            ConcreteVal::Int(0, 8, true),
                            64,
                            g.span,
                        );
                        self.heap.alloc(reg).map_or(ConcreteVal::Unknown, |region| {
                            ConcreteVal::Ptr { region, offset: 0 }
                        })
                    }
                    None if matches!(g.name.as_str(), "stdin" | "stdout" | "stderr") => {
                        let reg = ConcreteRegion::new(
                            AllocKind::Static,
                            8,
                            1,
                            ConcreteVal::i32(1),
                            1,
                            g.span,
                        );
                        self.heap.alloc(reg).map_or(ConcreteVal::Unknown, |region| {
                            ConcreteVal::Ptr { region, offset: 0 }
                        })
                    }
                    None => ConcreteVal::Unknown,
                };
            self.globals.insert((file_id, g.id), val);
        }
    }

    fn exec_fn(&mut self, func: &MirFn, args: Vec<ConcreteVal>, depth: u8) -> Option<ConcreteVal> {
        if depth > MAX_CALL_DEPTH {
            self.hit_step_limit = true;
            return Some(ConcreteVal::Unknown);
        }
        if depth == 0 {
            for arg in &args {
                if let ConcreteVal::Ptr { region, .. } = arg {
                    self.param_derived_regions.insert(*region);
                }
            }
        }
        let mut frame = CallFrame::new(func, args, depth == 0);
        let mut bb_id = BlockId(0);

        loop {
            if self.steps >= MAX_VM_STEPS || self.heap.hit_region_limit {
                self.hit_step_limit = true;
                return None;
            }
            let visits = frame.block_visits.entry(bb_id).or_insert(0);
            *visits += 1;
            if *visits > MAX_LOOP_ITERS {
                self.hit_step_limit = true;
                return None;
            }
            let bb = func.blocks.get(bb_id.index())?;

            for inst in &bb.insts {
                self.steps += 1;
                if self.steps > MAX_VM_STEPS || self.heap.hit_region_limit {
                    self.hit_step_limit = true;
                    return None;
                }
                if let Some(target) = self.target_span
                    && spans_match(inst.span, target)
                {
                    self.reached_target = true;
                    if self.target_call_observed_from.is_none() {
                        self.target_call_observed_from = Some(self.observed.len());
                    }
                }
                self.exec_inst(func, &mut frame, inst.span, &inst.kind, depth);
            }

            self.steps += 1;
            match &bb.term {
                MirTerm::Goto(next) => bb_id = *next,
                MirTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    span,
                } => {
                    if let Some(target) = self.target_span
                        && spans_match(*span, target)
                    {
                        self.reached_target = true;
                    }
                    if self.injected_failure
                        && depth == 0
                        && operand_is_param_derived(
                            cond,
                            &frame.locals,
                            &frame.param_derived_locals,
                            &self.param_derived_regions,
                        )
                    {
                        self.branched_on_param_after_fail = true;
                    }
                    let val = self.eval_operand(func, &frame, cond, *span);
                    if matches!(val, ConcreteVal::Uninit) {
                        self.observed.push(ObservedFault {
                            kind: FaultKind::UninitRead,
                            span: *span,
                            detail: "branch condition reads uninitialized value".to_string(),
                        });
                        self.saw_unknown = true;
                        return None;
                    }
                    let Some(taken) = val.as_truthy() else {
                        self.saw_unknown = true;
                        return None;
                    };
                    let cond_local = match cond {
                        Operand::Copy(Place::Local(id)) => {
                            frame.cmp_origins.get(id).copied().flatten().or(Some(*id))
                        }
                        _ => None,
                    };
                    if depth == 0 && self.branches.len() < 64 {
                        self.branches.push(BranchRecord {
                            span: *span,
                            cond_local,
                            taken,
                            then_bb: *then_bb,
                            else_bb: *else_bb,
                        });
                    }
                    bb_id = if taken { *then_bb } else { *else_bb };
                }
                MirTerm::Return(op, span) => {
                    if let Some(target) = self.target_span
                        && spans_match(*span, target)
                    {
                        self.reached_target = true;
                    }
                    let ret = op
                        .as_ref()
                        .map(|o| self.eval_operand(func, &frame, o, *span));
                    if let Some(ConcreteVal::Ptr { region, .. }) = ret
                        && self
                            .heap
                            .get(region)
                            .is_some_and(|r| r.alloc_kind == AllocKind::Stack)
                    {
                        self.observed.push(ObservedFault {
                            kind: FaultKind::UseAfterFree,
                            span: *span,
                            detail: format!("returning pointer to stack region r{region}"),
                        });
                    }
                    return ret;
                }
                MirTerm::Unreachable => return None,
            }
        }
    }

    fn exec_inst(
        &mut self,
        func: &MirFn,
        frame: &mut CallFrame,
        span: (u32, u32),
        kind: &MirInstKind,
        depth: u8,
    ) {
        match kind {
            MirInstKind::Nop => {}
            MirInstKind::Assign { dest, rvalue } => {
                let param_dep = rvalue_is_param_derived(
                    rvalue,
                    &frame.locals,
                    &frame.param_derived_locals,
                    &self.param_derived_regions,
                );
                let (val, injected_cls, origin) = self.eval_rvalue(func, frame, rvalue, span);
                if matches!(val, ConcreteVal::Unknown) {
                    self.saw_unknown = true;
                }
                self.write_local(frame, *dest, val);
                if let Some(cls) = injected_cls {
                    frame.injected_locals.insert(*dest, cls);
                    frame.param_derived_locals.remove(dest);
                } else {
                    frame.injected_locals.remove(dest);
                    if param_dep {
                        frame.param_derived_locals.insert(*dest);
                    } else {
                        frame.param_derived_locals.remove(dest);
                    }
                }
                frame.cmp_origins.insert(*dest, origin);
            }
            MirInstKind::Store { place, value } => {
                let param_dep = operand_is_param_derived(
                    value,
                    &frame.locals,
                    &frame.param_derived_locals,
                    &self.param_derived_regions,
                );
                let val = self.eval_operand(func, frame, value, span);
                if param_dep {
                    match place {
                        Place::Local(id) => {
                            frame.param_derived_locals.insert(*id);
                        }
                        Place::Deref(inner) | Place::Field { base: inner, .. } => {
                            if let Place::Local(id) = inner.as_ref()
                                && let Some(ConcreteVal::Ptr { region, .. }) =
                                    frame.locals.get(id.index())
                            {
                                self.param_derived_regions.insert(*region);
                            }
                        }
                        Place::Index { base, .. } => {
                            if let Place::Local(id) = base.as_ref()
                                && let Some(ConcreteVal::Ptr { region, .. }) =
                                    frame.locals.get(id.index())
                            {
                                self.param_derived_regions.insert(*region);
                            }
                        }
                        _ => {}
                    }
                }
                self.write_place(func, frame, place, val, span);
            }
            MirInstKind::Call {
                dest,
                callee,
                args,
                is_new,
                ..
            } => {
                let leaf = match callee {
                    Callee::Direct(n) => callee_leaf(n),
                    Callee::Method { method, .. } => callee_leaf(method),
                    Callee::Indirect(_) => String::new(),
                };
                let ext_in = is_external_input_call(&leaf);
                let any_arg_param = args.iter().any(|a| {
                    operand_is_param_derived(
                        a,
                        &frame.locals,
                        &frame.param_derived_locals,
                        &self.param_derived_regions,
                    )
                });
                let arg_vals: Vec<ConcreteVal> = args
                    .iter()
                    .map(|a| self.eval_operand(func, frame, a, span))
                    .collect();
                if ext_in {
                    for av in &arg_vals {
                        if let ConcreteVal::Ptr { region, .. } = av {
                            self.param_derived_regions.insert(*region);
                        }
                    }
                }
                let fail_here = self.should_fail_call(span);
                let (ret, injected_cls) = self.exec_call(
                    func,
                    CallSite {
                        callee,
                        args: &arg_vals,
                        is_new: *is_new,
                        span,
                        fail_here,
                        depth,
                    },
                );
                if let Some(d) = dest {
                    self.write_local(frame, *d, ret);
                    if let Some(cls) = injected_cls {
                        frame.injected_locals.insert(*d, cls);
                        frame.param_derived_locals.remove(d);
                    } else {
                        frame.injected_locals.remove(d);
                        let is_fresh_alloc = matches!(
                            leaf.as_str(),
                            "malloc"
                                | "calloc"
                                | "realloc"
                                | "strdup"
                                | "fopen"
                                | "fdopen"
                                | "freopen"
                                | "tmpfile"
                        );
                        if ext_in || (!is_fresh_alloc && any_arg_param) {
                            frame.param_derived_locals.insert(*d);
                        } else {
                            frame.param_derived_locals.remove(d);
                        }
                    }
                    frame.cmp_origins.remove(d);
                }
            }
        }
    }

    fn should_fail_call(&self, span: (u32, u32)) -> bool {
        if self.injection.fail_all_fallible {
            return true;
        }
        if let Some(best) = self.best_fail_call_span {
            return span == best;
        }
        self.injection
            .fail_call_span
            .is_some_and(|target| spans_match(span, target))
    }

    fn exec_call(
        &mut self,
        caller: &MirFn,
        site: CallSite<'_>,
    ) -> (ConcreteVal, Option<FailureClass>) {
        let CallSite {
            callee,
            args,
            is_new,
            span,
            fail_here,
            depth,
        } = site;
        if is_new {
            let reg = ConcreteRegion::new(AllocKind::NewScalar, 8, 1, ConcreteVal::Uninit, 0, span);
            return match self.heap.alloc(reg) {
                Some(region) => (ConcreteVal::Ptr { region, offset: 0 }, None),
                None => (ConcreteVal::Unknown, None),
            };
        }
        let name = match callee {
            Callee::Direct(n) => n.as_str(),
            Callee::Method { method, .. } => method.as_str(),
            Callee::Indirect(_) => {
                self.saw_unknown = true;
                return (ConcreteVal::Unknown, None);
            }
        };
        let leaf = callee_leaf(name);

        if let Some(outcome) = libc_models::eval_libc_call(self, &leaf, args, span, fail_here) {
            return outcome;
        }

        if depth < MAX_CALL_DEPTH
            && let Some(target_fn) = self.resolve_workspace_callee(caller.file_id, name)
        {
            self.check_ptr_arg_type_compat(target_fn, args, span);
            let ret = self
                .exec_fn(target_fn, args.to_vec(), depth + 1)
                .unwrap_or(ConcreteVal::Unknown);
            return (ret, None);
        }

        self.saw_unknown = true;
        (ConcreteVal::Unknown, None)
    }

    fn resolve_workspace_callee(&self, caller_file: u32, name: &str) -> Option<&'a MirFn> {
        let leaf = name.rsplit("::").next().unwrap_or(name);
        if let Some(m) = self.modules.iter().find(|m| m.file_id == caller_file)
            && let Some(f) = m
                .functions
                .iter()
                .find(|f| f.qualified_name == name || f.name == leaf)
        {
            return Some(f);
        }
        for m in self.modules {
            if let Some(f) = m
                .functions
                .iter()
                .find(|f| f.qualified_name == name || f.name == leaf)
            {
                return Some(f);
            }
        }
        None
    }

    fn eval_rvalue(
        &mut self,
        func: &MirFn,
        frame: &mut CallFrame,
        rvalue: &Rvalue,
        span: (u32, u32),
    ) -> (ConcreteVal, Option<FailureClass>, Option<LocalId>) {
        match rvalue {
            Rvalue::Use(op) => {
                let val = self.eval_operand(func, frame, op, span);
                let inj = operand_local(op).and_then(|id| frame.injected_locals.get(&id).copied());
                let origin = operand_local(op)
                    .and_then(|id| frame.cmp_origins.get(&id).copied().flatten().or(Some(id)));
                (val, inj, origin)
            }
            Rvalue::Cast {
                operand, dst_ty, ..
            } => {
                let val = self.eval_operand(func, frame, operand, span);
                let inj =
                    operand_local(operand).and_then(|id| frame.injected_locals.get(&id).copied());
                let origin = operand_local(operand);
                (eval_cast(&val, dst_ty), inj, origin)
            }
            Rvalue::BinaryOp {
                op,
                left,
                right,
                ty,
            } => {
                let lv = self.eval_operand(func, frame, left, span);
                let rv = self.eval_operand(func, frame, right, span);
                self.check_wrong_sentinel_cmp(frame, *op, (left, &lv), (right, &rv), span);
                let res = eval_binop(*op, &lv, &rv, ty, span, &mut self.observed);
                let origin = operand_local(left)
                    .filter(|id| func.params.contains(id))
                    .or_else(|| operand_local(right).filter(|id| func.params.contains(id)))
                    .or_else(|| operand_local(left))
                    .or_else(|| operand_local(right));
                (res, None, origin)
            }
            Rvalue::UnaryOp { op, operand, ty } => {
                let val = self.eval_operand(func, frame, operand, span);
                let res = eval_unop(*op, &val, ty, span, &mut self.observed);
                let origin = operand_local(operand);
                (res, None, origin)
            }
            Rvalue::AddrOf(place) => (self.eval_addr_of(func, frame, place, span), None, None),
            Rvalue::SizeOf(ty) => {
                if matches!(ty, MirType::Ptr { .. }) {
                    // Pointer width is target-dependent (ILP32=4 vs LP64=8), so a single
                    // 64-bit run cannot soundly refute CWE-467 `sizeof(ptr)` overflows.
                    self.saw_unknown = true;
                }
                let v = match ty.byte_width() {
                    Some(b) if b > 0 => ConcreteVal::u64(b as u64),
                    _ => {
                        self.saw_unknown = true;
                        ConcreteVal::Unknown
                    }
                };
                (v, None, None)
            }
            Rvalue::Alloc {
                kind,
                count,
                elem_bytes,
                ..
            } => {
                let cnt = self.eval_operand(func, frame, count, span);
                let Some(n) = cnt.as_int() else {
                    self.saw_unknown = true;
                    return (ConcreteVal::Unknown, None, None);
                };
                if n < 0 {
                    self.observed.push(ObservedFault {
                        kind: FaultKind::IntUnderflow,
                        span,
                        detail: format!("negative allocation count {n}"),
                    });
                    return (ConcreteVal::Unknown, None, None);
                }
                let reg = ConcreteRegion::new(
                    *kind,
                    (*elem_bytes).max(1) as usize,
                    (n as usize).min(usize::MAX / 2),
                    ConcreteVal::Uninit,
                    0,
                    span,
                );
                let val =
                    self.heap
                        .alloc(reg)
                        .map_or(ConcreteVal::Unknown, |region| ConcreteVal::Ptr {
                            region,
                            offset: 0,
                        });
                (val, None, None)
            }
            Rvalue::StringConcat(ops) => {
                let mut buf = String::new();
                for o in ops {
                    match self.eval_operand(func, frame, o, span) {
                        ConcreteVal::Str(s) => buf.push_str(&s),
                        ConcreteVal::Int(v, _, _) => buf.push_str(&v.to_string()),
                        ConcreteVal::Bool(b) => buf.push_str(&b.to_string()),
                        _ => {
                            self.saw_unknown = true;
                            return (ConcreteVal::Unknown, None, None);
                        }
                    }
                }
                buf.truncate(crate::value::MAX_STR_LEN);
                (ConcreteVal::Str(buf), None, None)
            }
            Rvalue::ArrayLit(ops) => {
                let reg = ConcreteRegion::new(
                    AllocKind::Object,
                    8,
                    ops.len(),
                    ConcreteVal::Uninit,
                    ops.len(),
                    span,
                );
                let Some(region) = self.heap.alloc(reg) else {
                    return (ConcreteVal::Unknown, None, None);
                };
                let ptr = ConcreteVal::Ptr { region, offset: 0 };
                for (i, o) in ops.iter().enumerate() {
                    let v = self.eval_operand(func, frame, o, span);
                    self.heap
                        .write_index(&ptr, i as i64, v, span, &mut self.observed);
                }
                (ptr, None, None)
            }
            Rvalue::Format { .. }
            | Rvalue::MapLit(_)
            | Rvalue::Closure { .. }
            | Rvalue::RawExpr(_) => {
                self.saw_unknown = true;
                (ConcreteVal::Unknown, None, None)
            }
        }
    }

    fn check_wrong_sentinel_cmp(
        &mut self,
        frame: &CallFrame,
        op: ironoak_hir::BinOp,
        left_pair: (&Operand, &ConcreteVal),
        right_pair: (&Operand, &ConcreteVal),
        span: (u32, u32),
    ) {
        let (left, lv) = left_pair;
        let (right, rv) = right_pair;
        let check = |cls: FailureClass, other: &ConcreteVal, cmp: ironoak_hir::BinOp| {
            let is_null = matches!(other, ConcreteVal::Null);
            let int_c = other.as_int();
            libc_models::check_wrong_sentinel(cls, cmp, is_null, int_c)
        };
        let hit = if let Some(cls) =
            operand_local(left).and_then(|id| frame.injected_locals.get(&id).copied())
        {
            check(cls, rv, op)
        } else if let Some(cls) =
            operand_local(right).and_then(|id| frame.injected_locals.get(&id).copied())
        {
            libc_models::flip_cmp(op).and_then(|flipped| check(cls, lv, flipped))
        } else {
            None
        };
        if let Some(reason) = hit
            && self.wrong_sentinel_cmp.is_none()
        {
            self.wrong_sentinel_cmp = Some((span.0, span.1, reason.to_string()));
        }
    }
}

struct CallSite<'a> {
    callee: &'a Callee,
    args: &'a [ConcreteVal],
    is_new: bool,
    span: (u32, u32),
    fail_here: bool,
    depth: u8,
}

pub(crate) use crate::vm_mem::{callee_leaf, find_tightest_call_span, spans_match};
use crate::vm_mem::{operand_is_param_derived, operand_local, rvalue_is_param_derived};
