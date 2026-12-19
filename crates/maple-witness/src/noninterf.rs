//! Local MIR causal-footprint and non-interference helpers for soundness checks.

use std::collections::BTreeSet;

use maple_ir::{
    AllocKind, Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, Operand, Place, Rvalue,
};

use crate::vm::{MAX_CALL_DEPTH, callee_leaf, spans_match};

/// Tightest call site matching a candidate `WrongReturnCheck` span.
pub(crate) struct TargetCallInfo<'a> {
    pub(crate) leaf: String,
    pub(crate) args: &'a [Operand],
    pub(crate) discarded: bool,
    pub(crate) bb_idx: usize,
    pub(crate) inst_idx: usize,
}

/// Returns `true` when `msg` indicates an incorrect failure-sentinel check (CWE-253)
/// or an unchecked Win32 handle rather than a harmless discarded return value.
pub(crate) fn is_wrong_sentinel_message(msg: &str) -> bool {
    msg.contains("Incorrect return check")
        || msg.contains("Unchecked Win32 handle")
        || msg.to_ascii_lowercase().contains("wrong sentinel")
}

/// Pure output / closing / seek calls with no out-buffer populated for reads
/// and no pointer return value.
pub(crate) fn is_output_only_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "printf"
            | "vprintf"
            | "fprintf"
            | "vfprintf"
            | "puts"
            | "fputs"
            | "putchar"
            | "fputc"
            | "putc"
            | "fwrite"
            | "write"
            | "fflush"
            | "fclose"
            | "fseek"
            | "fseeko"
            | "fsetpos"
            | "rewind"
    )
}

/// Pure allocation / open calls whose discarded return value cannot be
/// dereferenced or corrupt any subsequent sink under failure injection.
/// (`realloc` is intentionally excluded because discarding it can strand or
/// invalidate the caller's existing pointer.)
pub(crate) fn is_pure_discarded_alloc_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "malloc" | "calloc" | "strdup" | "fopen" | "fdopen" | "tmpfile"
    )
}

/// Fallible reader calls whose failure leaves destination buffers untouched.
pub(crate) fn is_reader_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "fgets" | "fread" | "scanf" | "fscanf" | "sscanf" | "read" | "recv" | "recvfrom"
    )
}

/// External input calls that introduce unconstrained runtime values.
pub(crate) fn is_external_input_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "scanf"
            | "fscanf"
            | "sscanf"
            | "vscanf"
            | "vfscanf"
            | "vsscanf"
            | "fgets"
            | "gets"
            | "getchar"
            | "fgetc"
            | "getc"
            | "fread"
            | "read"
            | "pread"
            | "recv"
            | "recvfrom"
            | "recvmsg"
            | "getenv"
            | "secure_getenv"
            | "getline"
            | "getdelim"
            | "getopt"
            | "getopt_long"
    )
}

/// Returns `true` if `func` (or any transitively resolved workspace callee within
/// [`MAX_CALL_DEPTH`]) invokes an external input call.
pub(crate) fn has_external_input_call(modules: &[MirModule], func: &MirFn) -> bool {
    let mut visited = BTreeSet::new();
    has_external_input_rec(modules, func, 0, &mut visited)
}

fn has_external_input_rec(
    modules: &[MirModule],
    func: &MirFn,
    depth: u8,
    visited: &mut BTreeSet<(u32, u32)>,
) -> bool {
    if !visited.insert((func.file_id, func.id.0)) {
        return false;
    }
    for bb in &func.blocks {
        for inst in &bb.insts {
            let MirInstKind::Call { callee, .. } = &inst.kind else {
                continue;
            };
            let raw = match callee {
                Callee::Direct(n) => n.as_str(),
                Callee::Method { method, .. } => method.as_str(),
                Callee::Indirect(_) => continue,
            };
            let leaf = callee_leaf(raw);
            if is_external_input_call(&leaf) {
                return true;
            }
            if depth < MAX_CALL_DEPTH
                && let Some(target) = resolve_callee(modules, func.file_id, raw)
                && has_external_input_rec(modules, target, depth + 1, visited)
            {
                return true;
            }
        }
    }
    false
}

fn resolve_callee<'a>(modules: &'a [MirModule], caller_file: u32, name: &str) -> Option<&'a MirFn> {
    let leaf = name.rsplit("::").next().unwrap_or(name);
    if let Some(m) = modules.iter().find(|m| m.file_id == caller_file)
        && let Some(f) = m
            .functions
            .iter()
            .find(|f| f.qualified_name == name || f.name == leaf)
    {
        return Some(f);
    }
    for m in modules {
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

/// Locates the narrowest [`MirInstKind::Call`] matching `target_span`.
pub(crate) fn target_call_info(
    func: &MirFn,
    target_span: (u32, u32),
) -> Option<TargetCallInfo<'_>> {
    let mut best: Option<(u32, TargetCallInfo<'_>)> = None;
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            if let MirInstKind::Call {
                dest, callee, args, ..
            } = &inst.kind
                && spans_match(inst.span, target_span)
            {
                let leaf = match callee {
                    Callee::Direct(n) => callee_leaf(n),
                    Callee::Method { method, .. } => callee_leaf(method),
                    Callee::Indirect(_) => continue,
                };
                let w = inst.span.1.saturating_sub(inst.span.0);
                if best.as_ref().is_none_or(|(bw, _)| w < *bw) {
                    let discarded = dest.is_none_or(|d| !local_is_read_in_fn(func, d));
                    best = Some((
                        w,
                        TargetCallInfo {
                            leaf,
                            args,
                            discarded,
                            bb_idx,
                            inst_idx,
                        },
                    ));
                }
            }
        }
    }
    best.map(|(_, info)| info)
}

/// Returns `true` if `id` is read or has its address taken anywhere in `func`.
pub(crate) fn local_is_read_in_fn(func: &MirFn, id: LocalId) -> bool {
    func.blocks.iter().any(|bb| {
        let in_insts = bb.insts.iter().any(|inst| match &inst.kind {
            MirInstKind::Nop => false,
            MirInstKind::Assign { rvalue, .. } => rvalue_uses_local(rvalue, id),
            MirInstKind::Store { place, value } => {
                store_target_reads_local(place, id) || operand_uses_local(value, id)
            }
            MirInstKind::Call { callee, args, .. } => {
                let in_callee = matches!(
                    callee,
                    Callee::Indirect(op) | Callee::Method { receiver: op, .. }
                        if operand_uses_local(op, id)
                );
                in_callee || args.iter().any(|a| operand_uses_local(a, id))
            }
        });
        let in_term = match &bb.term {
            MirTerm::Branch { cond, .. } => operand_uses_local(cond, id),
            MirTerm::Return(Some(op), _) => operand_uses_local(op, id),
            MirTerm::Goto(_) | MirTerm::Return(None, _) | MirTerm::Unreachable => false,
        };
        in_insts || in_term
    })
}

fn store_target_reads_local(place: &Place, id: LocalId) -> bool {
    match place {
        Place::Local(_) | Place::Global(_) => false,
        Place::Deref(inner) | Place::Field { base: inner, .. } | Place::UnionAlias(inner) => {
            place_uses_local(inner, id)
        }
        Place::Index { base, index } => place_uses_local(base, id) || operand_uses_local(index, id),
    }
}

fn place_uses_local(place: &Place, id: LocalId) -> bool {
    match place {
        Place::Local(l) => *l == id,
        Place::Global(_) => false,
        Place::Deref(inner) | Place::Field { base: inner, .. } | Place::UnionAlias(inner) => {
            place_uses_local(inner, id)
        }
        Place::Index { base, index } => place_uses_local(base, id) || operand_uses_local(index, id),
    }
}

fn operand_uses_local(op: &Operand, id: LocalId) -> bool {
    matches!(op, Operand::Copy(p) if place_uses_local(p, id))
}

fn rvalue_uses_local(rv: &Rvalue, id: LocalId) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Cast { operand: op, .. }
        | Rvalue::UnaryOp { operand: op, .. } => operand_uses_local(op, id),
        Rvalue::BinaryOp { left, right, .. } => {
            operand_uses_local(left, id) || operand_uses_local(right, id)
        }
        Rvalue::AddrOf(p) => place_uses_local(p, id),
        Rvalue::Alloc { count, .. } => operand_uses_local(count, id),
        Rvalue::StringConcat(ops) | Rvalue::ArrayLit(ops) => {
            ops.iter().any(|o| operand_uses_local(o, id))
        }
        Rvalue::Format { fmt, args } => {
            operand_uses_local(fmt, id) || args.iter().any(|o| operand_uses_local(o, id))
        }
        Rvalue::MapLit(pairs) => pairs.iter().any(|(k, v)| {
            k.as_ref().is_some_and(|op| operand_uses_local(op, id)) || operand_uses_local(v, id)
        }),
        Rvalue::Closure { captures, .. } => captures.contains(&id),
        Rvalue::SizeOf(_) | Rvalue::RawExpr(_) => false,
    }
}

/// Sound dead-store check: returns `true` if every destination buffer/scalar written by a
/// discarded reader call (`fgets`/`fread`/`scanf`/`fscanf`/`sscanf`) is never read anywhere
/// in `func` outside its initialization/assignment before the call.
pub(crate) fn all_reader_dsts_dead(func: &MirFn, call: &TargetCallInfo<'_>) -> bool {
    let dst_ops: &[Operand] = match call.leaf.as_str() {
        "fgets" | "fread" => call.args.first().map_or(&[], std::slice::from_ref),
        "read" | "recv" | "recvfrom" => call.args.get(1).map_or(&[], std::slice::from_ref),
        "scanf" => call.args.get(1..).unwrap_or(&[]),
        "fscanf" | "sscanf" => call.args.get(2..).unwrap_or(&[]),
        _ => return false,
    };
    if dst_ops.is_empty() {
        return false;
    }
    dst_ops.iter().all(|op| {
        let Some((base, is_addr_of_scalar)) = resolve_dst_local(func, op) else {
            return false;
        };
        if func.params.contains(&base) {
            return false;
        }
        // Only assert dead when no instruction other than the target call (or taking `&base`
        // strictly for the target call) references `base` in `func`.
        let mut refs_target = false;
        let mut used_elsewhere = false;
        for (bi, bb) in func.blocks.iter().enumerate() {
            for (ii, inst) in bb.insts.iter().enumerate() {
                if bi == call.bb_idx && ii == call.inst_idx {
                    refs_target = true;
                    continue;
                }
                if is_addr_of_scalar
                    && let MirInstKind::Assign {
                        dest,
                        rvalue: Rvalue::AddrOf(Place::Local(inner)),
                    } = &inst.kind
                    && *inner == base
                    && only_used_by_call(func, *dest, call.bb_idx, call.inst_idx)
                {
                    continue;
                }
                let uses_base = match &inst.kind {
                    MirInstKind::Nop => false,
                    MirInstKind::Assign { rvalue, .. } => rvalue_uses_local(rvalue, base),
                    MirInstKind::Store { place, value } => {
                        store_target_reads_local(place, base) || operand_uses_local(value, base)
                    }
                    MirInstKind::Call { callee, args, .. } => {
                        matches!(
                            callee,
                            Callee::Indirect(op) | Callee::Method { receiver: op, .. }
                                if operand_uses_local(op, base)
                        ) || args.iter().any(|a| operand_uses_local(a, base))
                    }
                };
                if uses_base {
                    used_elsewhere = true;
                }
            }
            let in_term = match &bb.term {
                MirTerm::Branch { cond, .. } => operand_uses_local(cond, base),
                MirTerm::Return(Some(op), _) => operand_uses_local(op, base),
                MirTerm::Goto(_) | MirTerm::Return(None, _) | MirTerm::Unreachable => false,
            };
            if in_term {
                used_elsewhere = true;
            }
        }
        refs_target && !used_elsewhere
    })
}

fn only_used_by_call(func: &MirFn, id: LocalId, call_bb: usize, call_ii: usize) -> bool {
    func.blocks.iter().enumerate().all(|(bi, bb)| {
        let ok_insts = bb.insts.iter().enumerate().all(|(ii, inst)| {
            if bi == call_bb && ii == call_ii {
                return true;
            }
            match &inst.kind {
                MirInstKind::Nop => true,
                MirInstKind::Assign { rvalue, .. } => !rvalue_uses_local(rvalue, id),
                MirInstKind::Store { place, value } => {
                    !store_target_reads_local(place, id) && !operand_uses_local(value, id)
                }
                MirInstKind::Call { callee, args, .. } => {
                    !matches!(
                        callee,
                        Callee::Indirect(op) | Callee::Method { receiver: op, .. }
                            if operand_uses_local(op, id)
                    ) && !args.iter().any(|a| operand_uses_local(a, id))
                }
            }
        });
        let ok_term = match &bb.term {
            MirTerm::Branch { cond, .. } => !operand_uses_local(cond, id),
            MirTerm::Return(Some(op), _) => !operand_uses_local(op, id),
            MirTerm::Goto(_) | MirTerm::Return(None, _) | MirTerm::Unreachable => true,
        };
        ok_insts && ok_term
    })
}

/// Sound dominating-MIR fallback proving all reader destination buffers/vars are
/// explicitly initialized before `call` when unrelated control flow blocked VM reach.
pub(crate) fn all_reader_dsts_definitely_preinit(func: &MirFn, call: &TargetCallInfo<'_>) -> bool {
    let dst_ops: &[Operand] = match call.leaf.as_str() {
        "fgets" | "fread" => call.args.first().map_or(&[], std::slice::from_ref),
        "read" | "recv" | "recvfrom" => call.args.get(1).map_or(&[], std::slice::from_ref),
        "scanf" => call.args.get(1..).unwrap_or(&[]),
        "fscanf" | "sscanf" => call.args.get(2..).unwrap_or(&[]),
        _ => return false,
    };
    if dst_ops.is_empty() {
        return false;
    }
    dst_ops
        .iter()
        .all(|op| dst_op_definitely_preinit(func, call, op))
}

fn dst_op_definitely_preinit(func: &MirFn, call: &TargetCallInfo<'_>, op: &Operand) -> bool {
    let Some((base, is_addr_of_scalar)) = resolve_dst_local(func, op) else {
        return false;
    };
    if func.params.contains(&base) {
        return false;
    }
    if is_addr_of_scalar {
        return scalar_definitely_init_before(func, call, base);
    }
    buffer_definitely_init_before(func, call, base)
}

fn resolve_dst_local(func: &MirFn, op: &Operand) -> Option<(LocalId, bool)> {
    let &Operand::Copy(Place::Local(mut cur)) = op else {
        return None;
    };
    for _ in 0..8 {
        let mut unique_rv: Option<&Rvalue> = None;
        let mut assign_count = 0usize;
        for bb in &func.blocks {
            for inst in &bb.insts {
                if let MirInstKind::Assign { dest, rvalue } = &inst.kind
                    && *dest == cur
                {
                    assign_count += 1;
                    unique_rv = Some(rvalue);
                }
            }
        }
        if assign_count != 1 {
            return Some((cur, false));
        }
        match unique_rv {
            Some(Rvalue::AddrOf(Place::Local(inner))) => return Some((*inner, true)),
            Some(Rvalue::Use(Operand::Copy(Place::Local(src))))
            | Some(Rvalue::Cast {
                operand: Operand::Copy(Place::Local(src)),
                ..
            }) => cur = *src,
            _ => return Some((cur, false)),
        }
    }
    None
}

fn dominating_insts<'a>(
    func: &'a MirFn,
    call: &TargetCallInfo<'_>,
) -> impl Iterator<Item = &'a maple_ir::MirInst> {
    let entry = if call.bb_idx != 0 {
        func.blocks.first().map_or(&[][..], |b| &b.insts[..])
    } else {
        &[][..]
    };
    let same_bb = func
        .blocks
        .get(call.bb_idx)
        .map_or(&[][..], |b| &b.insts[..call.inst_idx]);
    entry.iter().chain(same_bb.iter())
}

fn is_const_operand(op: &Operand) -> bool {
    matches!(
        op,
        Operand::ConstInt(..)
            | Operand::ConstFloat(..)
            | Operand::ConstBool(_)
            | Operand::ConstStr(_)
            | Operand::ConstNull
    )
}

fn is_definite_init_rvalue(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Cast { operand: op, .. }
        | Rvalue::UnaryOp { operand: op, .. } => is_const_operand(op),
        Rvalue::BinaryOp { left, right, .. } => is_const_operand(left) && is_const_operand(right),
        Rvalue::SizeOf(_) => true,
        _ => false,
    }
}

fn scalar_definitely_init_before(func: &MirFn, call: &TargetCallInfo<'_>, target: LocalId) -> bool {
    dominating_insts(func, call).any(|inst| match &inst.kind {
        MirInstKind::Assign { dest, rvalue } => *dest == target && is_definite_init_rvalue(rvalue),
        MirInstKind::Store {
            place: Place::Local(l),
            value,
        } => *l == target && is_const_operand(value),
        _ => false,
    })
}

fn buffer_definitely_init_before(func: &MirFn, call: &TargetCallInfo<'_>, target: LocalId) -> bool {
    let mut stack_alloc: Option<((u32, u32), Option<i128>)> = None;
    let mut initialized = false;
    for inst in dominating_insts(func, call) {
        match &inst.kind {
            MirInstKind::Assign {
                dest,
                rvalue:
                    Rvalue::Alloc {
                        kind: AllocKind::Stack,
                        count,
                        elem_bytes,
                        ..
                    },
            } if *dest == target => {
                let total_bytes = match count {
                    Operand::ConstInt(n, _) if *n > 0 => {
                        n.checked_mul((*elem_bytes).max(1) as i128)
                    }
                    _ => None,
                };
                stack_alloc = Some((inst.span, total_bytes));
            }
            MirInstKind::Store { place, value } => {
                let Some((alloc_span, _)) = stack_alloc else {
                    continue;
                };
                if inst.span != alloc_span {
                    continue;
                }
                let brace_zero = matches!(
                    place,
                    Place::Index { base, index }
                        if matches!(base.as_ref(), Place::Local(l) if *l == target)
                            && matches!(index.as_ref(), Operand::ConstInt(0, _))
                );
                let str_init = matches!(
                    (place, value),
                    (Place::Deref(base), Operand::ConstStr(_))
                        if matches!(base.as_ref(), Place::Local(l) if *l == target)
                );
                if brace_zero || str_init {
                    initialized = true;
                }
            }
            MirInstKind::Call { callee, args, .. } => {
                let Callee::Direct(n) = callee else {
                    continue;
                };
                if callee_leaf(n) == "memset"
                    && let (
                        Some(dst_arg),
                        Some(Operand::ConstInt(0, _)),
                        Some(Operand::ConstInt(sz, _)),
                    ) = (args.first(), args.get(1), args.get(2))
                    && let Some((_, Some(total_bytes))) = stack_alloc
                    && *sz >= total_bytes
                    && resolve_dst_local(func, dst_arg).is_some_and(|(l, _)| l == target)
                {
                    initialized = true;
                }
                if callee_leaf(n) == "free"
                    && args
                        .first()
                        .and_then(|a| resolve_dst_local(func, a))
                        .is_some_and(|(l, _)| l == target)
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    initialized
}
