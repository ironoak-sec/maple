//! Pure-ISA x86_64 GAS Assembly Abstract Interpreter (Dual-Interval + Pointer Typestate).
//!
//! Zero external tools, zero framework/stdlib dictionaries, `#![forbid(unsafe_code)]`.
//! Uses only x86_64 hardware instruction semantics and `maple_core::axioms::{is_c_alloc, is_c_free}`:
//! - Layer A `CWE-415`: Double free (`asm_double_free`)
//! - Layer A `CWE-416`: Use-after-free dereference / call arg, including 1-hop intra-file `MustFree` summaries (`asm_use_after_free`)
//! - Layer A `CWE-476`: Guaranteed NULL pointer dereference (`asm_null_deref`)
//! - Layer A `CWE-369`: Division by guaranteed exact zero (`asm_div_zero`)
//! - Layer A `CWE-125`/`CWE-787`: Stack-frame fixed array indexed loop/constant OOB (`asm_stack_oob`)

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::Span;
use maple_core::axioms::{is_c_alloc, is_c_free};
use maple_core::{AnalysisLayer, RawDoc, ViolationKind};

use crate::epistemic::RawFinding;

// Pure x86_64 GAS ISA mnemonics, directives, and register bank encodings (Intel/AMD64 SDM).
const DIR_SECTION: &[u8] = b".section";
const DIR_TEXT: &[u8] = b".text";
const DIR_LONG: &[u8] = b".long";
const DIR_QUAD: &[u8] = b".quad";
const DIR_SHORT: &[u8] = b".short";
const DIR_BYTE: &[u8] = b".byte";
const DIR_ZERO: &[u8] = b".zero";
const DIR_SPACE: &[u8] = b".space";
const SEC_TEXT_SUB: &[u8] = b"__text";
const SEC_TEXT_ELF: &[u8] = b".text";

const OP_MOVQ: &[u8] = b"movq";
const OP_MOVL: &[u8] = b"movl";
const OP_MOVW: &[u8] = b"movw";
const OP_MOVB: &[u8] = b"movb";
const OP_MOVSLQ: &[u8] = b"movslq";
const OP_MOVZBL: &[u8] = b"movzbl";
const OP_MOVSBL: &[u8] = b"movsbl";
const OP_LEAQ: &[u8] = b"leaq";
const OP_XORL: &[u8] = b"xorl";
const OP_XORQ: &[u8] = b"xorq";
const OP_ADDL: &[u8] = b"addl";
const OP_ADDQ: &[u8] = b"addq";
const OP_SUBL: &[u8] = b"subl";
const OP_SUBQ: &[u8] = b"subq";
const OP_CMPL: &[u8] = b"cmpl";
const OP_CMPQ: &[u8] = b"cmpq";
const OP_TESTL: &[u8] = b"testl";
const OP_TESTQ: &[u8] = b"testq";
const OP_IDIVL: &[u8] = b"idivl";
const OP_IDIVQ: &[u8] = b"idivq";
const OP_DIVL: &[u8] = b"divl";
const OP_DIVQ: &[u8] = b"divq";
const OP_CALLQ: &[u8] = b"callq";
const OP_CALL: &[u8] = b"call";
const OP_RETQ: &[u8] = b"retq";
const OP_RET: &[u8] = b"ret";
const OP_JMP: &[u8] = b"jmp";
const OP_JE: &[u8] = b"je";
const OP_JZ: &[u8] = b"jz";
const OP_JNE: &[u8] = b"jne";
const OP_JNZ: &[u8] = b"jnz";
const OP_JG: &[u8] = b"jg";
const OP_JGE: &[u8] = b"jge";
const OP_JL: &[u8] = b"jl";
const OP_JLE: &[u8] = b"jle";
const OP_JA: &[u8] = b"ja";
const OP_JAE: &[u8] = b"jae";
const OP_JB: &[u8] = b"jb";
const OP_JBE: &[u8] = b"jbe";

const REG_RBP: &[u8] = b"%rbp";
const REG_RIP: &[u8] = b"%rip";

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Reg {
    Rax,
    Rbx,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

impl Reg {
    fn parse(tok: &str) -> Option<Self> {
        let b = tok.trim().as_bytes();
        if b.len() < 3 || b[0] != b'%' {
            return None;
        }
        match &b[1..] {
            [b'r' | b'e', b'a', b'x'] | [b'a', b'x' | b'l'] => Some(Self::Rax),
            [b'r' | b'e', b'b', b'x'] | [b'b', b'x' | b'l'] => Some(Self::Rbx),
            [b'r' | b'e', b'c', b'x'] | [b'c', b'x' | b'l'] => Some(Self::Rcx),
            [b'r' | b'e', b'd', b'x'] | [b'd', b'x' | b'l'] => Some(Self::Rdx),
            [b'r' | b'e', b's', b'i'] | [b's', b'i'] | [b's', b'i', b'l'] => Some(Self::Rsi),
            [b'r' | b'e', b'd', b'i'] | [b'd', b'i'] | [b'd', b'i', b'l'] => Some(Self::Rdi),
            [b'r', b'8'] | [b'r', b'8', b'd' | b'w' | b'b'] => Some(Self::R8),
            [b'r', b'9'] | [b'r', b'9', b'd' | b'w' | b'b'] => Some(Self::R9),
            [b'r', b'1', b'0'] | [b'r', b'1', b'0', b'd' | b'w' | b'b'] => Some(Self::R10),
            [b'r', b'1', b'1'] | [b'r', b'1', b'1', b'd' | b'w' | b'b'] => Some(Self::R11),
            [b'r', b'1', b'2'] | [b'r', b'1', b'2', b'd' | b'w' | b'b'] => Some(Self::R12),
            [b'r', b'1', b'3'] | [b'r', b'1', b'3', b'd' | b'w' | b'b'] => Some(Self::R13),
            [b'r', b'1', b'4'] | [b'r', b'1', b'4', b'd' | b'w' | b'b'] => Some(Self::R14),
            [b'r', b'1', b'5'] | [b'r', b'1', b'5', b'd' | b'w' | b'b'] => Some(Self::R15),
            _ => None,
        }
    }

    fn is_caller_saved(self) -> bool {
        matches!(
            self,
            Self::Rax
                | Self::Rcx
                | Self::Rdx
                | Self::Rsi
                | Self::Rdi
                | Self::R8
                | Self::R9
                | Self::R10
                | Self::R11
        )
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum PtrState {
    Unknown,
    Null,
    MaybeNullHeap(u32),
    LiveHeap(u32),
    Freed(u32),
    StackSlot(i64),
}

impl PtrState {
    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Null, Self::LiveHeap(id) | Self::MaybeNullHeap(id))
            | (Self::LiveHeap(id) | Self::MaybeNullHeap(id), Self::Null) => Self::MaybeNullHeap(id),
            (Self::LiveHeap(id), Self::MaybeNullHeap(id2))
            | (Self::MaybeNullHeap(id), Self::LiveHeap(id2))
                if id == id2 =>
            {
                Self::MaybeNullHeap(id)
            }
            _ => Self::Unknown,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AsmVal {
    ptr: PtrState,
    int_val: Option<i128>,
    loop_hi: Option<i128>,
    from_slot: Option<i64>,
    const_sym: Option<String>,
}

impl Default for AsmVal {
    fn default() -> Self {
        Self::unknown()
    }
}

impl AsmVal {
    fn unknown() -> Self {
        Self {
            ptr: PtrState::Unknown,
            int_val: None,
            loop_hi: None,
            from_slot: None,
            const_sym: None,
        }
    }

    fn exact_int(v: i128) -> Self {
        Self {
            ptr: if v == 0 {
                PtrState::Null
            } else {
                PtrState::Unknown
            },
            int_val: Some(v),
            loop_hi: None,
            from_slot: None,
            const_sym: None,
        }
    }

    fn join(&self, other: &Self) -> Self {
        Self {
            ptr: self.ptr.join(other.ptr),
            int_val: if self.int_val == other.int_val {
                self.int_val
            } else {
                None
            },
            loop_hi: match (self.loop_hi, other.loop_hi) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            },
            from_slot: if self.from_slot == other.from_slot {
                self.from_slot
            } else {
                None
            },
            const_sym: if self.const_sym == other.const_sym {
                self.const_sym.clone()
            } else {
                None
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CmpTarget {
    Slot(i64),
    Reg(Reg),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CmpState {
    target: CmpTarget,
    imm: i128,
}

#[derive(Clone, Debug)]
struct FrameState {
    reachable: bool,
    regs: BTreeMap<Reg, AsmVal>,
    slots: BTreeMap<i64, AsmVal>,
    addr_taken_slots: BTreeSet<i64>,
    stack_arrays: BTreeMap<i64, usize>,
    last_cmp: Option<CmpState>,
    next_alloc_id: u32,
}

impl FrameState {
    fn new() -> Self {
        Self {
            reachable: true,
            regs: BTreeMap::new(),
            slots: BTreeMap::new(),
            addr_taken_slots: BTreeSet::new(),
            stack_arrays: BTreeMap::new(),
            last_cmp: None,
            next_alloc_id: 1,
        }
    }

    fn fresh_id(&mut self) -> u32 {
        let id = self.next_alloc_id;
        self.next_alloc_id = self.next_alloc_id.wrapping_add(1).max(1);
        id
    }

    fn get_reg(&self, r: Reg) -> AsmVal {
        self.regs.get(&r).cloned().unwrap_or_default()
    }

    fn get_slot(&self, off: i64) -> AsmVal {
        self.slots.get(&off).cloned().unwrap_or_default()
    }

    fn mark_alloc_freed(&mut self, aid: u32) {
        for v in self.regs.values_mut() {
            if matches!(v.ptr, PtrState::LiveHeap(id) | PtrState::MaybeNullHeap(id) if id == aid) {
                v.ptr = PtrState::Freed(aid);
            }
        }
        for v in self.slots.values_mut() {
            if matches!(v.ptr, PtrState::LiveHeap(id) | PtrState::MaybeNullHeap(id) if id == aid) {
                v.ptr = PtrState::Freed(aid);
            }
        }
    }

    fn join(&self, other: &Self) -> Self {
        if !self.reachable {
            return other.clone();
        }
        if !other.reachable {
            return self.clone();
        }
        let mut regs = BTreeMap::new();
        for (&r, v1) in &self.regs {
            if let Some(v2) = other.regs.get(&r) {
                regs.insert(r, v1.join(v2));
            }
        }
        let mut slots = BTreeMap::new();
        for (&k, v1) in &self.slots {
            if let Some(v2) = other.slots.get(&k) {
                slots.insert(k, v1.join(v2));
            }
        }
        let mut stack_arrays = self.stack_arrays.clone();
        for (&k, &sz) in &other.stack_arrays {
            stack_arrays.entry(k).or_insert(sz);
        }
        Self {
            reachable: true,
            regs,
            slots,
            addr_taken_slots: self
                .addr_taken_slots
                .union(&other.addr_taken_slots)
                .copied()
                .collect(),
            stack_arrays,
            last_cmp: None,
            next_alloc_id: self.next_alloc_id.max(other.next_alloc_id),
        }
    }
}

#[derive(Clone, Debug)]
struct AsmInst<'a> {
    line: u32,
    op: &'a str,
    ops: Vec<&'a str>,
}

#[derive(Clone, Debug)]
struct AsmBlock<'a> {
    label: String,
    insts: Vec<AsmInst<'a>>,
}

#[derive(Clone, Debug)]
struct AsmFn<'a> {
    name: String,
    blocks: Vec<AsmBlock<'a>>,
}

#[derive(Clone, Debug)]
enum MemOperand {
    RbpSlot(i64),
    RbpIndexed {
        base_off: i64,
        idx_reg: Reg,
        scale: i128,
    },
    RegDeref(Reg),
    RipSym(String),
}

/// Analyzes an x86_64 GAS assembly document (`RawDoc`) with pure ISA abstract interpretation.
pub fn analyze_asm_doc(doc: &RawDoc) -> Vec<RawFinding> {
    let const_sizes = collect_const_array_sizes(&doc.source);
    let fns = parse_asm_functions(&doc.source);
    if fns.is_empty() {
        return Vec::new();
    }

    // Phase 1: 1-hop intra-file `MustFree` summaries (functions that unconditionally free `%rdi`).
    let mut must_free_rdi: BTreeSet<String> = BTreeSet::new();
    for f in &fns {
        if fn_unconditionally_frees_rdi(f) {
            must_free_rdi.insert(f.name.clone());
        }
    }

    // Phase 2: Analyze each function over its basic-block CFG.
    let mut findings = Vec::new();
    for f in &fns {
        analyze_asm_fn(f, &must_free_rdi, &const_sizes, &mut findings);
    }
    findings
}

fn collect_const_array_sizes(source: &str) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    let mut cur_label: Option<String> = None;
    let mut cur_bytes: usize = 0;

    for raw_line in source.lines() {
        let line = strip_asm_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(lbl) = line.strip_suffix(':') {
            if let Some(prev) = cur_label.take()
                && cur_bytes > 0
            {
                out.insert(prev, cur_bytes);
            }
            cur_label = Some(lbl.trim().to_string());
            cur_bytes = 0;
            continue;
        }
        if cur_label.is_none() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let Some(dir) = parts.next() else {
            continue;
        };
        let db = dir.as_bytes();
        if db == DIR_LONG {
            cur_bytes += 4;
        } else if db == DIR_QUAD {
            cur_bytes += 8;
        } else if db == DIR_SHORT {
            cur_bytes += 2;
        } else if db == DIR_BYTE {
            cur_bytes += 1;
        } else if db == DIR_ZERO || db == DIR_SPACE {
            if let Some(arg) = parts.next()
                && let Ok(n) = arg.trim_end_matches(',').parse::<usize>()
            {
                cur_bytes += n;
            }
        } else if db.starts_with(b".") && db == DIR_SECTION {
            if let Some(prev) = cur_label.take()
                && cur_bytes > 0
            {
                out.insert(prev, cur_bytes);
            }
            cur_bytes = 0;
        }
    }
    if let Some(prev) = cur_label
        && cur_bytes > 0
    {
        out.insert(prev, cur_bytes);
    }
    out
}

fn parse_asm_functions(source: &str) -> Vec<AsmFn<'_>> {
    let mut fns: Vec<AsmFn<'_>> = Vec::new();
    let mut in_text = true;

    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = (idx + 1) as u32;
        let line = strip_asm_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        let bytes = line.as_bytes();
        if bytes.starts_with(DIR_SECTION) {
            in_text = bytes.windows(SEC_TEXT_SUB.len()).any(|w| w == SEC_TEXT_SUB)
                || bytes.windows(SEC_TEXT_ELF.len()).any(|w| w == SEC_TEXT_ELF);
            continue;
        }
        if bytes == DIR_TEXT {
            in_text = true;
            continue;
        }
        if !in_text {
            continue;
        }
        if let Some(lbl_raw) = line.strip_suffix(':') {
            let lbl = lbl_raw.trim();
            if lbl.is_empty() || lbl.starts_with('.') {
                continue;
            }
            let is_local_bb = matches!(
                lbl.as_bytes(),
                [b'L', b'B', b'B', ..] | [b'L', b't', b'm', b'p', ..] | [b'L', b'_', ..]
            );
            if is_local_bb {
                if let Some(cur_fn) = fns.last_mut() {
                    cur_fn.blocks.push(AsmBlock {
                        label: lbl.to_string(),
                        insts: Vec::new(),
                    });
                }
            } else {
                fns.push(AsmFn {
                    name: lbl.to_string(),
                    blocks: vec![AsmBlock {
                        label: lbl.to_string(),
                        insts: Vec::new(),
                    }],
                });
            }
            continue;
        }
        if bytes[0] == b'.' {
            continue;
        }
        let Some(cur_fn) = fns.last_mut() else {
            continue;
        };
        let Some(cur_bb) = cur_fn.blocks.last_mut() else {
            continue;
        };
        if let Some((op, rest)) = split_op_and_operands(line) {
            let ops = split_operands(rest);
            cur_bb.insts.push(AsmInst {
                line: line_no,
                op,
                ops,
            });
        }
    }
    fns
}

fn fn_unconditionally_frees_rdi(f: &AsmFn<'_>) -> bool {
    let Some(entry) = f.blocks.first() else {
        return false;
    };
    let mut rdi_slots: BTreeSet<i64> = BTreeSet::new();
    let mut rdi_regs: BTreeSet<Reg> = BTreeSet::new();
    rdi_regs.insert(Reg::Rdi);

    for inst in &entry.insts {
        let op = inst.op.as_bytes();
        // Stop before any branch to guarantee unconditional execution on entry block.
        if is_branch_op(op) || op == OP_RETQ || op == OP_RET {
            return false;
        }
        if op == OP_MOVQ && inst.ops.len() == 2 {
            let src = inst.ops[0];
            let dst = inst.ops[1];
            let src_has_rdi = Reg::parse(src).is_some_and(|r| rdi_regs.contains(&r))
                || matches!(parse_mem_operand(src), Some(MemOperand::RbpSlot(off)) if rdi_slots.contains(&off));
            if let Some(dr) = Reg::parse(dst) {
                if src_has_rdi {
                    rdi_regs.insert(dr);
                } else {
                    rdi_regs.remove(&dr);
                }
            } else if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(dst) {
                if src_has_rdi {
                    rdi_slots.insert(off);
                } else {
                    rdi_slots.remove(&off);
                }
            }
        } else if (op == OP_CALLQ || op == OP_CALL) && inst.ops.len() == 1 {
            let sym = inst.ops[0].trim().trim_start_matches('_');
            if is_c_free(sym) && rdi_regs.contains(&Reg::Rdi) {
                return true;
            }
            rdi_regs.retain(|r| !r.is_caller_saved());
        }
    }
    false
}

fn analyze_asm_fn(
    f: &AsmFn<'_>,
    must_free_rdi: &BTreeSet<String>,
    const_sizes: &BTreeMap<String, usize>,
    findings: &mut Vec<RawFinding>,
) {
    let n_bb = f.blocks.len();
    if n_bb == 0 {
        return;
    }
    let mut lbl_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        lbl_to_idx.insert(bb.label.as_str(), i);
    }

    let mut in_states: Vec<Option<FrameState>> = vec![None; n_bb];
    in_states[0] = Some(FrameState::new());

    // Bounded 2-pass forward propagation over basic blocks (handles loops + merges in O(N)).
    for pass in 0..2 {
        let emit = pass == 1;
        for bb_idx in 0..n_bb {
            let Some(mut st) = in_states[bb_idx].clone() else {
                continue;
            };
            if !st.reachable {
                continue;
            }
            let bb = &f.blocks[bb_idx];
            let mut fell_through = true;

            for inst in &bb.insts {
                if !st.reachable {
                    fell_through = false;
                    break;
                }
                let op = inst.op.as_bytes();
                if op == OP_RETQ || op == OP_RET {
                    fell_through = false;
                    break;
                }
                if op == OP_JMP {
                    if let Some(target) = inst.ops.first()
                        && let Some(&t_idx) = lbl_to_idx.get(target.trim())
                    {
                        merge_in_state(&mut in_states[t_idx], &st);
                    }
                    fell_through = false;
                    break;
                }
                if is_cond_branch_op(op) {
                    let target_idx = inst
                        .ops
                        .first()
                        .and_then(|t| lbl_to_idx.get(t.trim()).copied());
                    let (taken_st, fall_st) = split_cond_branch(op, &st, bb_idx, f);
                    if let Some(t_idx) = target_idx
                        && taken_st.reachable
                    {
                        merge_in_state(&mut in_states[t_idx], &taken_st);
                    }
                    st = fall_st;
                    continue;
                }
                exec_asm_inst(inst, &mut st, must_free_rdi, const_sizes, emit, findings);
            }
            if fell_through && st.reachable && bb_idx + 1 < n_bb {
                merge_in_state(&mut in_states[bb_idx + 1], &st);
            }
        }
    }
}

fn merge_in_state(slot: &mut Option<FrameState>, incoming: &FrameState) {
    if !incoming.reachable {
        return;
    }
    match slot {
        Some(prev) => *prev = prev.join(incoming),
        None => *slot = Some(incoming.clone()),
    }
}

fn split_cond_branch(
    op: &[u8],
    st: &FrameState,
    bb_idx: usize,
    f: &AsmFn<'_>,
) -> (FrameState, FrameState) {
    let mut taken = st.clone();
    let mut fall = st.clone();
    let Some(ref cmp) = st.last_cmp else {
        return (taken, fall);
    };

    let cur_val = match cmp.target {
        CmpTarget::Slot(off) => st.get_slot(off),
        CmpTarget::Reg(r) => st.get_reg(r),
    };

    // Static fold when exact integer/Null value is compared against immediate.
    let static_taken: Option<bool> = cur_val.int_val.map(|v| {
        if op == OP_JE || op == OP_JZ {
            v == cmp.imm
        } else if op == OP_JNE || op == OP_JNZ {
            v != cmp.imm
        } else if op == OP_JG {
            v > cmp.imm
        } else if op == OP_JGE {
            v >= cmp.imm
        } else if op == OP_JL {
            v < cmp.imm
        } else if op == OP_JLE {
            v <= cmp.imm
        } else if op == OP_JA {
            (v as u128) > (cmp.imm as u128)
        } else if op == OP_JAE {
            (v as u128) >= (cmp.imm as u128)
        } else if op == OP_JB {
            (v as u128) < (cmp.imm as u128)
        } else if op == OP_JBE {
            (v as u128) <= (cmp.imm as u128)
        } else {
            false
        }
    });

    if let Some(is_taken) = static_taken {
        // Don't statically prune a loop back-edge header whose counter increments inside the loop!
        let is_loop_hdr =
            matches!(cmp.target, CmpTarget::Slot(off) if block_has_backedge_inc(bb_idx, off, f));
        if !is_loop_hdr {
            if is_taken {
                fall.reachable = false;
            } else {
                taken.reachable = false;
            }
        }
    }

    // Refine pointer Null / NonNull on `cmpq $0, slot` / `testq %r, %r`.
    if cmp.imm == 0 && (op == OP_JE || op == OP_JZ || op == OP_JNE || op == OP_JNZ) {
        let taken_is_null = op == OP_JE || op == OP_JZ;
        refine_ptr_null(&mut taken, &cmp.target, taken_is_null);
        refine_ptr_null(&mut fall, &cmp.target, !taken_is_null);
    }

    // Counted ascending loop induction bound: `cmpl $K, -off(%rbp); jg/jge L_exit` with `+1` step!
    if let CmpTarget::Slot(off) = cmp.target
        && (op == OP_JG || op == OP_JGE)
        && block_has_backedge_inc(bb_idx, off, f)
    {
        let max_in_body = if op == OP_JG { cmp.imm } else { cmp.imm - 1 };
        if max_in_body >= 0 {
            let entry = fall.slots.entry(off).or_default();
            entry.loop_hi = Some(max_in_body);
            entry.int_val = None;
        }
    }

    (taken, fall)
}

fn block_has_backedge_inc(bb_idx: usize, slot_off: i64, f: &AsmFn<'_>) -> bool {
    let hdr_lbl = f.blocks[bb_idx].label.as_str();
    for bb in &f.blocks[bb_idx..] {
        let mut jumps_back = false;
        let mut writes_slot = false;
        for inst in &bb.insts {
            let op = inst.op.as_bytes();
            if op == OP_JMP && inst.ops.first().is_some_and(|t| t.trim() == hdr_lbl) {
                jumps_back = true;
            }
            if op == OP_MOVL
                && inst.ops.len() == 2
                && matches!(parse_mem_operand(inst.ops[1]), Some(MemOperand::RbpSlot(o)) if o == slot_off)
            {
                writes_slot = true;
            }
        }
        if jumps_back && writes_slot {
            return true;
        }
    }
    false
}

fn refine_ptr_null(st: &mut FrameState, target: &CmpTarget, is_null: bool) {
    let slot_opt = match *target {
        CmpTarget::Slot(off) => Some(off),
        CmpTarget::Reg(r) => st.get_reg(r).from_slot,
    };
    if let CmpTarget::Reg(r) = *target {
        let v = st.regs.entry(r).or_default();
        apply_null_refinement(v, is_null);
    }
    if let Some(off) = slot_opt {
        let v = st.slots.entry(off).or_default();
        apply_null_refinement(v, is_null);
    }
}

fn apply_null_refinement(v: &mut AsmVal, is_null: bool) {
    if is_null {
        v.ptr = PtrState::Null;
        v.int_val = Some(0);
    } else {
        if let PtrState::MaybeNullHeap(aid) = v.ptr {
            v.ptr = PtrState::LiveHeap(aid);
        } else if v.ptr == PtrState::Null {
            v.ptr = PtrState::Unknown;
        }
        if v.int_val == Some(0) {
            v.int_val = None;
        }
    }
}

fn exec_asm_inst(
    inst: &AsmInst<'_>,
    st: &mut FrameState,
    must_free_rdi: &BTreeSet<String>,
    const_sizes: &BTreeMap<String, usize>,
    emit: bool,
    findings: &mut Vec<RawFinding>,
) {
    let op = inst.op.as_bytes();
    let line = inst.line;

    // 1. Call instructions (`callq _malloc`, `callq _free`, intra-file `MustFree` callees).
    if (op == OP_CALLQ || op == OP_CALL) && inst.ops.len() == 1 {
        let raw_sym = inst.ops[0].trim();
        let sym = raw_sym.trim_start_matches('_');
        let rdi = st.get_reg(Reg::Rdi);

        if is_c_alloc(sym) {
            let aid = st.fresh_id();
            clobber_caller_saved(st);
            st.regs.insert(
                Reg::Rax,
                AsmVal {
                    ptr: PtrState::MaybeNullHeap(aid),
                    int_val: None,
                    loop_hi: None,
                    from_slot: None,
                    const_sym: None,
                },
            );
            return;
        }
        if is_c_free(sym) || must_free_rdi.contains(raw_sym) {
            match rdi.ptr {
                PtrState::Freed(_) => {
                    if emit {
                        let is_direct_free = is_c_free(sym);
                        findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: if is_direct_free {
                                ViolationKind::DoubleFree
                            } else {
                                ViolationKind::UseAfterFree
                            },
                            rule_tag: if is_direct_free {
                                "asm_double_free".to_string()
                            } else {
                                "asm_use_after_free".to_string()
                            },
                            span: Span::new(0, 0),
                            line_override: Some(line),
                            message: format!(
                                "Layer A x86_64 ISA: `{raw_sym}` invoked on already-freed pointer in `%rdi`"
                            ),
                        });
                    }
                }
                PtrState::LiveHeap(aid) | PtrState::MaybeNullHeap(aid) => {
                    st.mark_alloc_freed(aid);
                }
                _ => {}
            }
            clobber_caller_saved(st);
            return;
        }
        // Any other call: check if a Freed pointer is passed directly in `%rdi`/`%rsi`/`%rdx`.
        if emit {
            for arg_r in [Reg::Rdi, Reg::Rsi, Reg::Rdx] {
                if matches!(st.get_reg(arg_r).ptr, PtrState::Freed(_)) {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UseAfterFree,
                        rule_tag: "asm_use_after_free".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message: format!("Layer A x86_64 ISA: freed pointer passed to `{raw_sym}`"),
                    });
                    break;
                }
            }
        }
        // Havoc address-taken stack slots (callee could write via `&slot`).
        for &off in &st.addr_taken_slots {
            st.slots.insert(off, AsmVal::unknown());
        }
        clobber_caller_saved(st);
        return;
    }

    // 2. Integer division (`idivl`/`idivq`/`divl`/`divq`).
    if (op == OP_IDIVL || op == OP_IDIVQ || op == OP_DIVL || op == OP_DIVQ) && inst.ops.len() == 1 {
        let denom = eval_asm_operand(inst.ops[0], st);
        if emit && denom.int_val == Some(0) {
            findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::DivisionByZero,
                rule_tag: "asm_div_zero".to_string(),
                span: Span::new(0, 0),
                line_override: Some(line),
                message: "Layer A x86_64 ISA: integer division by guaranteed exact zero"
                    .to_string(),
            });
        }
        st.regs.insert(Reg::Rax, AsmVal::unknown());
        st.regs.insert(Reg::Rdx, AsmVal::unknown());
        return;
    }

    // 3. `leaq` computes address (NOT a memory dereference!).
    if op == OP_LEAQ && inst.ops.len() == 2 {
        if let Some(dst_r) = Reg::parse(inst.ops[1]) {
            let mut av = AsmVal::unknown();
            if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(inst.ops[0]) {
                av.ptr = PtrState::StackSlot(off);
                st.addr_taken_slots.insert(off);
            } else if let Some(MemOperand::RipSym(sym)) = parse_mem_operand(inst.ops[0]) {
                av.const_sym = Some(sym);
            }
            st.regs.insert(dst_r, av);
        }
        return;
    }

    // 4. `xorl %reg, %reg` / `xorq %reg, %reg` zeroes register!
    if (op == OP_XORL || op == OP_XORQ) && inst.ops.len() == 2 {
        if let (Some(r1), Some(r2)) = (Reg::parse(inst.ops[0]), Reg::parse(inst.ops[1])) {
            if r1 == r2 {
                st.regs.insert(r2, AsmVal::exact_int(0));
            } else {
                st.regs.insert(r2, AsmVal::unknown());
            }
        }
        return;
    }

    // 5. Compare / test instructions set `last_cmp`.
    if (op == OP_CMPL || op == OP_CMPQ) && inst.ops.len() == 2 {
        if let Some(imm) = parse_imm(inst.ops[0]) {
            if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(inst.ops[1]) {
                st.last_cmp = Some(CmpState {
                    target: CmpTarget::Slot(off),
                    imm,
                });
            } else if let Some(r) = Reg::parse(inst.ops[1]) {
                st.last_cmp = Some(CmpState {
                    target: CmpTarget::Reg(r),
                    imm,
                });
            }
        } else {
            st.last_cmp = None;
        }
        return;
    }
    if (op == OP_TESTL || op == OP_TESTQ) && inst.ops.len() == 2 {
        if let (Some(r1), Some(r2)) = (Reg::parse(inst.ops[0]), Reg::parse(inst.ops[1]))
            && r1 == r2
        {
            st.last_cmp = Some(CmpState {
                target: CmpTarget::Reg(r1),
                imm: 0,
            });
        } else {
            st.last_cmp = None;
        }
        return;
    }

    // 6. Arithmetic (`addl`/`addq`/`subl`/`subq`).
    if (op == OP_ADDL || op == OP_ADDQ || op == OP_SUBL || op == OP_SUBQ) && inst.ops.len() == 2 {
        let src_v = eval_asm_operand(inst.ops[0], st);
        if let Some(dst_r) = Reg::parse(inst.ops[1]) {
            let cur = st.get_reg(dst_r);
            let next_int = match (cur.int_val, src_v.int_val) {
                (Some(a), Some(b)) => Some(if op == OP_ADDL || op == OP_ADDQ {
                    a.saturating_add(b)
                } else {
                    a.saturating_sub(b)
                }),
                _ => None,
            };
            st.regs.insert(
                dst_r,
                AsmVal {
                    ptr: PtrState::Unknown,
                    int_val: next_int,
                    loop_hi: None,
                    from_slot: None,
                    const_sym: None,
                },
            );
        }
        return;
    }

    // 7. Data movement (`movq`/`movl`/`movw`/`movb`/`movslq`/`movzbl`/`movsbl`).
    if (op == OP_MOVQ
        || op == OP_MOVL
        || op == OP_MOVW
        || op == OP_MOVB
        || op == OP_MOVSLQ
        || op == OP_MOVZBL
        || op == OP_MOVSBL)
        && inst.ops.len() == 2
    {
        let src = inst.ops[0];
        let dst = inst.ops[1];

        // Check memory dereferences on BOTH source (read) and destination (write)!
        if emit {
            check_mem_deref(src, false, line, st, findings);
            check_mem_deref(dst, true, line, st, findings);
        }

        let mut val = eval_asm_operand(src, st);
        if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(src) {
            val.from_slot = Some(off);
        }
        if let Some(MemOperand::RipSym(sym)) = parse_mem_operand(src) {
            val.const_sym = Some(sym);
        }

        if let Some(dst_r) = Reg::parse(dst) {
            st.regs.insert(dst_r, val);
        } else if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(dst) {
            // Detect fixed `.const` array initialization copied onto the stack frame (`castle_125-1.S`)!
            if let Some(ref sym) = val.const_sym
                && !sym.contains('+')
                && let Some(&sz) = const_sizes.get(sym)
                && sz >= 8
            {
                st.stack_arrays.insert(off, sz);
            }
            st.slots.insert(off, val);
        }
    }
}

fn check_mem_deref(
    operand: &str,
    is_write: bool,
    line: u32,
    st: &FrameState,
    findings: &mut Vec<RawFinding>,
) {
    match parse_mem_operand(operand) {
        Some(MemOperand::RegDeref(r)) => {
            let rv = st.get_reg(r);
            match rv.ptr {
                PtrState::Freed(_) => {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UseAfterFree,
                        rule_tag: "asm_use_after_free".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message: "Layer A x86_64 ISA: memory dereference of freed heap pointer"
                            .to_string(),
                    });
                }
                PtrState::Null => {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::NullDeref,
                        rule_tag: "asm_null_deref".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message:
                            "Layer A x86_64 ISA: memory dereference of guaranteed NULL pointer"
                                .to_string(),
                    });
                }
                _ => {}
            }
        }
        Some(MemOperand::RbpIndexed {
            base_off,
            idx_reg,
            scale,
        }) => {
            if let Some(&arr_bytes) = st.stack_arrays.get(&base_off) {
                let iv = st.get_reg(idx_reg);
                let oob_idx = if let Some(hi) = iv.loop_hi
                    && hi >= 0
                    && hi.saturating_mul(scale) >= arr_bytes as i128
                {
                    Some(hi)
                } else if let Some(exact) = iv.int_val
                    && (exact < 0 || exact.saturating_mul(scale) >= arr_bytes as i128)
                {
                    Some(exact)
                } else {
                    None
                };
                if let Some(bad_idx) = oob_idx {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: if is_write {
                            ViolationKind::BufferOverflow
                        } else {
                            ViolationKind::OutOfBoundsRead
                        },
                        rule_tag: "asm_stack_oob".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message: format!(
                            "Layer A x86_64 ISA: stack array index {bad_idx} (scale {scale}) exceeds {arr_bytes}-byte frame slot"
                        ),
                    });
                }
            }
        }
        _ => {}
    }
}

fn eval_asm_operand(operand: &str, st: &FrameState) -> AsmVal {
    if let Some(imm) = parse_imm(operand) {
        return AsmVal::exact_int(imm);
    }
    if let Some(r) = Reg::parse(operand) {
        return st.get_reg(r);
    }
    if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(operand) {
        return st.get_slot(off);
    }
    AsmVal::unknown()
}

fn clobber_caller_saved(st: &mut FrameState) {
    st.regs.retain(|r, _| !r.is_caller_saved());
    st.last_cmp = None;
}

fn parse_imm(s: &str) -> Option<i128> {
    let raw = s.trim().strip_prefix('$')?;
    if matches!(raw.as_bytes(), [b'0', b'x' | b'X', ..]) {
        i128::from_str_radix(&raw[2..], 16).ok()
    } else {
        raw.parse::<i128>().ok()
    }
}

fn parse_mem_operand(s: &str) -> Option<MemOperand> {
    let t = s.trim();
    let lp = t.find('(')?;
    let rp = t.rfind(')')?;
    if rp <= lp {
        return None;
    }
    let disp_s = t[..lp].trim();
    let inner = t[lp + 1..rp].trim();
    let parts: Vec<&str> = inner.split(',').map(str::trim).collect();

    if parts.len() == 1 && parts[0].as_bytes() == REG_RIP {
        return Some(MemOperand::RipSym(disp_s.to_string()));
    }
    if parts.len() == 1 && parts[0].as_bytes() == REG_RBP {
        let off = if disp_s.is_empty() {
            0
        } else {
            disp_s.parse::<i64>().ok()?
        };
        return Some(MemOperand::RbpSlot(off));
    }
    if parts.len() >= 2 && parts[0].as_bytes() == REG_RBP {
        let base_off = disp_s.parse::<i64>().ok()?;
        let idx_reg = Reg::parse(parts[1])?;
        let scale = parts
            .get(2)
            .and_then(|sc| sc.parse::<i128>().ok())
            .unwrap_or(1);
        return Some(MemOperand::RbpIndexed {
            base_off,
            idx_reg,
            scale,
        });
    }
    if let Some(r) = Reg::parse(parts[0]) {
        return Some(MemOperand::RegDeref(r));
    }
    None
}

fn strip_asm_comment(line: &str) -> &str {
    let mut in_str = false;
    let b = line.as_bytes();
    for (i, &c) in b.iter().enumerate() {
        if c == b'"' {
            in_str = !in_str;
        } else if !in_str && (c == b'#' || (c == b'/' && i + 1 < b.len() && b[i + 1] == b'/')) {
            return &line[..i];
        }
    }
    line
}

fn split_op_and_operands(line: &str) -> Option<(&str, &str)> {
    let t = line.trim();
    if t.is_empty() {
        return None;
    }
    match t.find(|c: char| c.is_ascii_whitespace()) {
        Some(idx) => Some((&t[..idx], t[idx..].trim())),
        None => Some((t, "")),
    }
}

fn split_operands(rest: &str) -> Vec<&str> {
    if rest.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(rest[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(rest[start..].trim());
    out
}

fn is_cond_branch_op(op: &[u8]) -> bool {
    op == OP_JE
        || op == OP_JZ
        || op == OP_JNE
        || op == OP_JNZ
        || op == OP_JG
        || op == OP_JGE
        || op == OP_JL
        || op == OP_JLE
        || op == OP_JA
        || op == OP_JAE
        || op == OP_JB
        || op == OP_JBE
}

fn is_branch_op(op: &[u8]) -> bool {
    op == OP_JMP || is_cond_branch_op(op)
}
