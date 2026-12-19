//! Place addressing, global/local reads & writes, and span helpers for [`MirVm`].

use std::collections::BTreeSet;

use maple_ir::{AllocKind, LocalId, MirFn, MirInstKind, MirType, Operand, Place, Rvalue};

use crate::value::{ConcreteRegion, ConcreteVal};
use crate::vm::{CallFrame, MirVm};

impl<'a> MirVm<'a> {
    pub(crate) fn eval_addr_of(
        &mut self,
        func: &MirFn,
        frame: &mut CallFrame,
        place: &Place,
        span: (u32, u32),
    ) -> ConcreteVal {
        match place {
            Place::Local(id) => {
                if let Some(ConcreteVal::Ptr { region, offset }) = frame.locals.get(id.index())
                    && self
                        .heap
                        .get(*region)
                        .is_some_and(|r| r.alloc_kind == AllocKind::Stack)
                {
                    return ConcreteVal::Ptr {
                        region: *region,
                        offset: *offset,
                    };
                }
                if let Some(&region) = frame.addr_regions.get(id) {
                    return ConcreteVal::Ptr { region, offset: 0 };
                }
                let cur = frame
                    .locals
                    .get(id.index())
                    .cloned()
                    .unwrap_or(ConcreteVal::Uninit);
                let init_len = usize::from(!matches!(cur, ConcreteVal::Uninit));
                let mut reg =
                    ConcreteRegion::new(AllocKind::Stack, 8, 1, cur.clone(), init_len, span);
                if init_len == 1 {
                    reg.elems.push(cur);
                }
                match self.heap.alloc(reg) {
                    Some(region) => {
                        frame.addr_regions.insert(*id, region);
                        ConcreteVal::Ptr { region, offset: 0 }
                    }
                    None => ConcreteVal::Unknown,
                }
            }
            Place::Index { base, index } => {
                let base_v = self.read_place(func, frame, base, span);
                let idx_v = self.eval_operand(func, frame, index, span);
                match (base_v, idx_v.as_int()) {
                    (ConcreteVal::Ptr { region, offset }, Some(i)) => ConcreteVal::Ptr {
                        region,
                        offset: offset.saturating_add(i as i64),
                    },
                    _ => ConcreteVal::Unknown,
                }
            }
            Place::Deref(inner) => self.read_place(func, frame, inner, span),
            Place::UnionAlias(inner) => self.eval_addr_of(func, frame, inner, span),
            Place::Global(_) | Place::Field { .. } => {
                self.saw_unknown = true;
                ConcreteVal::Unknown
            }
        }
    }

    pub(crate) fn eval_operand(
        &mut self,
        func: &MirFn,
        frame: &CallFrame,
        op: &Operand,
        span: (u32, u32),
    ) -> ConcreteVal {
        match op {
            Operand::Copy(place) => self.read_place(func, frame, place, span),
            Operand::ConstInt(v, MirType::Int { bits, signed }) => {
                ConcreteVal::Int(*v, *bits, *signed)
            }
            Operand::ConstInt(v, _) => ConcreteVal::Int(*v, 32, true),
            Operand::ConstFloat(x, _) => ConcreteVal::Float(*x),
            Operand::ConstBool(b) => ConcreteVal::Bool(*b),
            Operand::ConstStr(s) => ConcreteVal::Str(s.clone()),
            Operand::ConstNull => ConcreteVal::Null,
            Operand::ConstRegex { .. } | Operand::FnRef(_) => {
                self.saw_unknown = true;
                ConcreteVal::Unknown
            }
        }
    }

    fn read_place(
        &mut self,
        func: &MirFn,
        frame: &CallFrame,
        place: &Place,
        span: (u32, u32),
    ) -> ConcreteVal {
        match place {
            Place::Local(id) => {
                if let Some(&region) = frame.addr_regions.get(id) {
                    return self.heap.read_index(
                        &ConcreteVal::Ptr { region, offset: 0 },
                        0,
                        span,
                        &mut self.observed,
                    );
                }
                let val = frame
                    .locals
                    .get(id.index())
                    .cloned()
                    .unwrap_or(ConcreteVal::Unknown);
                if matches!(val, ConcreteVal::Unknown) {
                    self.saw_unknown = true;
                }
                val
            }
            Place::Global(gid) => {
                let val = self
                    .globals
                    .get(&(func.file_id, *gid))
                    .cloned()
                    .unwrap_or(ConcreteVal::Unknown);
                if matches!(val, ConcreteVal::Unknown) {
                    self.saw_unknown = true;
                }
                val
            }
            Place::Deref(inner) => {
                let ptr = self.read_place(func, frame, inner, span);
                self.heap.read_index(&ptr, 0, span, &mut self.observed)
            }
            Place::Index { base, index } => {
                let ptr = self.read_place(func, frame, base, span);
                let idx = self.eval_operand(func, frame, index, span);
                match idx.as_int() {
                    Some(i) => self
                        .heap
                        .read_index(&ptr, i as i64, span, &mut self.observed),
                    None => {
                        self.saw_unknown = true;
                        ConcreteVal::Unknown
                    }
                }
            }
            Place::Field { base, field } => {
                let ptr = self.read_place(func, frame, base, span);
                let val = self.heap.read_field(&ptr, field, span, &mut self.observed);
                if matches!(val, ConcreteVal::Unknown) {
                    self.saw_unknown = true;
                }
                val
            }
            Place::UnionAlias(inner) => self.read_place(func, frame, inner, span),
        }
    }

    pub(crate) fn write_local(&mut self, frame: &mut CallFrame, id: LocalId, val: ConcreteVal) {
        if let Some(&region) = frame.addr_regions.get(&id) {
            self.heap.write_index(
                &ConcreteVal::Ptr { region, offset: 0 },
                0,
                val,
                (0, 0),
                &mut self.observed,
            );
            return;
        }
        if id.index() < frame.locals.len() {
            frame.locals[id.index()] = val;
        }
    }

    pub(crate) fn write_place(
        &mut self,
        func: &MirFn,
        frame: &mut CallFrame,
        place: &Place,
        val: ConcreteVal,
        span: (u32, u32),
    ) {
        match place {
            Place::Local(id) => self.write_local(frame, *id, val),
            Place::Global(gid) => {
                self.globals.insert((func.file_id, *gid), val);
            }
            Place::Deref(inner) => {
                let ptr = self.read_place(func, frame, inner, span);
                if let ConcreteVal::Str(s) = &val {
                    if let ConcreteVal::Ptr { region, .. } = ptr
                        && let Some(reg) = self.heap.get_mut(region)
                        && reg.alloc_span == span
                        && reg.alloc_kind == AllocKind::Stack
                    {
                        reg.zero_init();
                    }
                    self.heap
                        .write_c_string(&ptr, s, None, span, &mut self.observed);
                } else {
                    self.heap
                        .write_index(&ptr, 0, val, span, &mut self.observed);
                }
            }
            Place::Index { base, index } => {
                let ptr = self.read_place(func, frame, base, span);
                let idx = self.eval_operand(func, frame, index, span);
                let Some(i) = idx.as_int() else {
                    self.saw_unknown = true;
                    return;
                };
                // ISO C §6.7.9p21: brace initializer `{0}` / partial init zero-fills stack array.
                if i == 0
                    && let ConcreteVal::Ptr { region, .. } = ptr
                    && let Some(reg) = self.heap.get_mut(region)
                    && reg.alloc_kind == AllocKind::Stack
                    && reg.alloc_span == span
                    && reg.init_len == 0
                {
                    reg.zero_init();
                }
                self.heap
                    .write_index(&ptr, i as i64, val, span, &mut self.observed);
            }
            Place::Field { base, field } => {
                let ptr = self.read_place(func, frame, base, span);
                self.heap
                    .write_field(&ptr, field, val, span, &mut self.observed);
            }
            Place::UnionAlias(inner) => self.write_place(func, frame, inner, val, span),
        }
    }

    /// Checks ISO C §6.5p7 strict-aliasing / incompatible scalar pointer argument passing (CWE-843).
    pub(crate) fn check_ptr_arg_type_compat(
        &mut self,
        target_fn: &MirFn,
        args: &[ConcreteVal],
        span: (u32, u32),
    ) {
        for (i, param_id) in target_fn.params.iter().enumerate() {
            let (Some(local), Some(ConcreteVal::Ptr { region, offset })) =
                (target_fn.locals.get(param_id.index()), args.get(i))
            else {
                continue;
            };
            let Some(reg) = self.heap.get(*region) else {
                continue;
            };
            if *offset < 0 || !reg.alive {
                continue;
            }
            let Some(tn) = local.type_name.as_deref() else {
                continue;
            };
            if tn.matches('*').count() != 1 || reg.alloc_kind != AllocKind::Stack {
                continue;
            }
            let base = tn
                .replace("const", "")
                .replace("volatile", "")
                .replace('*', "")
                .trim()
                .to_ascii_lowercase();
            let param_is_float = matches!(base.as_str(), "float" | "double" | "long double");
            let param_is_int = matches!(
                base.as_str(),
                "int" | "short" | "long" | "long long" | "unsigned" | "unsigned int"
            );
            if !param_is_float && !param_is_int {
                continue;
            }
            let slot_val = reg.elems.get(*offset as usize).unwrap_or(&reg.default_val);
            let mismatch = (param_is_int && matches!(slot_val, ConcreteVal::Float(_)))
                || (param_is_float && matches!(slot_val, ConcreteVal::Int(..)));
            if mismatch {
                self.observed.push(crate::ObservedFault {
                    kind: crate::FaultKind::BufferOverflow,
                    span,
                    detail: format!("incompatible pointer argument passed as '{tn}'"),
                });
            }
        }
    }
}

pub(crate) fn operand_local(op: &Operand) -> Option<LocalId> {
    match op {
        Operand::Copy(Place::Local(id)) => Some(*id),
        _ => None,
    }
}

pub(crate) fn place_is_param_derived(
    place: &Place,
    locals: &[ConcreteVal],
    param_locals: &BTreeSet<LocalId>,
    param_regions: &BTreeSet<usize>,
) -> bool {
    match place {
        Place::Local(id) => param_locals.contains(id),
        Place::Global(_) => false,
        Place::Deref(inner) | Place::Field { base: inner, .. } | Place::UnionAlias(inner) => {
            if place_is_param_derived(inner, locals, param_locals, param_regions) {
                return true;
            }
            matches!(
                inner.as_ref(),
                Place::Local(id)
                    if matches!(locals.get(id.index()), Some(ConcreteVal::Ptr { region, .. }) if param_regions.contains(region))
            )
        }
        Place::Index { base, index } => {
            place_is_param_derived(base, locals, param_locals, param_regions)
                || operand_is_param_derived(index, locals, param_locals, param_regions)
        }
    }
}

pub(crate) fn operand_is_param_derived(
    op: &Operand,
    locals: &[ConcreteVal],
    param_locals: &BTreeSet<LocalId>,
    param_regions: &BTreeSet<usize>,
) -> bool {
    matches!(
        op,
        Operand::Copy(p) if place_is_param_derived(p, locals, param_locals, param_regions)
    )
}

pub(crate) fn rvalue_is_param_derived(
    rv: &Rvalue,
    locals: &[ConcreteVal],
    param_locals: &BTreeSet<LocalId>,
    param_regions: &BTreeSet<usize>,
) -> bool {
    let op_d = |o: &Operand| operand_is_param_derived(o, locals, param_locals, param_regions);
    match rv {
        Rvalue::Use(o) | Rvalue::Cast { operand: o, .. } | Rvalue::UnaryOp { operand: o, .. } => {
            op_d(o)
        }
        Rvalue::BinaryOp { left, right, .. } => op_d(left) || op_d(right),
        Rvalue::AddrOf(p) => place_is_param_derived(p, locals, param_locals, param_regions),
        Rvalue::Alloc { count, .. } => op_d(count),
        Rvalue::StringConcat(ops) | Rvalue::ArrayLit(ops) => ops.iter().any(op_d),
        Rvalue::Format { fmt, args } => op_d(fmt) || args.iter().any(op_d),
        Rvalue::MapLit(pairs) => pairs
            .iter()
            .any(|(k, v)| k.as_ref().is_some_and(op_d) || op_d(v)),
        Rvalue::Closure { captures, .. } => captures.iter().any(|c| param_locals.contains(c)),
        Rvalue::SizeOf(_) | Rvalue::RawExpr(_) => false,
    }
}

/// Returns the lowercase leaf identifier of a callee name.
pub(crate) fn callee_leaf(name: &str) -> String {
    let tail = name
        .rsplit([':', '.'])
        .next()
        .unwrap_or(name)
        .trim_start_matches('_');
    tail.to_ascii_lowercase()
}

/// True when `exec_span` equals or tightly encloses a non-empty `target_span`.
pub(crate) fn spans_match(exec_span: (u32, u32), target_span: (u32, u32)) -> bool {
    if exec_span == target_span {
        return true;
    }
    exec_span.0 <= target_span.0
        && target_span.1 <= exec_span.1
        && target_span.0 < target_span.1
        && exec_span.0 < exec_span.1
}

/// Finds the narrowest `MirInstKind::Call` span matching `target`.
pub(crate) fn find_tightest_call_span(func: &MirFn, target: (u32, u32)) -> Option<(u32, u32)> {
    let mut best: Option<(u32, u32)> = None;
    for bb in &func.blocks {
        for inst in &bb.insts {
            if !matches!(inst.kind, MirInstKind::Call { .. }) {
                continue;
            }
            if spans_match(inst.span, target) {
                let width = inst.span.1.saturating_sub(inst.span.0);
                let replace = best.is_none_or(|b| width < b.1.saturating_sub(b.0));
                if replace {
                    best = Some(inst.span);
                }
            }
        }
    }
    best
}
