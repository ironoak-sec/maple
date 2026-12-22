//! Pure-ISA x86_64 GAS Assembly Abstract Interpreter (Dual-Interval + Pointer Typestate).
//!
//! Zero external tools, zero framework/stdlib dictionaries, `#![forbid(unsafe_code)]`.
//! Uses only x86_64 hardware instruction semantics (`maple_core::axioms::AsmOp`/`AsmDir`)
//! and `maple_core::axioms::{is_c_alloc, is_c_free}`:
//! - Layer A `CWE-415`: Double free (`asm_double_free`)
//! - Layer A `CWE-416`: Use-after-free dereference / call arg, including 1-hop intra-file `MustFree` summaries (`asm_use_after_free`)
//! - Layer A `CWE-476`: Guaranteed NULL pointer dereference (`asm_null_deref`)
//! - Layer A `CWE-369`: Division by guaranteed exact zero (`asm_div_zero`)
//! - Layer A `CWE-125`/`CWE-787`: Stack-frame fixed array indexed loop/constant OOB (`asm_stack_oob`)

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::Span;
use maple_core::axioms::{
    AsmDir, AsmOp, is_c_alloc, is_c_free, is_c_noreturn, is_gas_rbp, is_gas_rip,
    is_gas_text_section_line, parse_gas_directive, parse_x86_64_op,
};
use maple_core::{AnalysisLayer, RawDoc, ViolationKind};

use crate::csmi::{
    FmtSlotKind, apply_format_template, check_sql_template_breakout, parse_format_literal,
};
use crate::domain::{AbstractVal, CharSet, DualAlphabet, Provenance, StringTemplate};
use crate::epistemic::RawFinding;
use crate::tier1_oracles::{check_ldap_filter_breakout, check_xpath_predicate_breakout};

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

    fn is_32bit_tok(tok: &str) -> bool {
        let b = tok.trim().as_bytes();
        if b.len() < 3 || b[0] != b'%' {
            return false;
        }
        b[1] == b'e' || (b[1] == b'r' && b.last() == Some(&b'd'))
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
    /// Return value of an external 2+-arg SysV AMD64 call before any dominating `cmpq $0`/`testq` null check.
    MaybeNullExt,
    LiveHeap(u32),
    /// Non-null checked heap on one path and NULL on another (safe to skip deref check; leaks if unfreed!).
    NullOrLive(u32),
    Freed(u32),
    /// Freed on one path and NULL on another (safe: neither NULL nor Freed is a leak or double-free).
    NullOrFreed(u32),
    /// Still live on one feasible path and freed on another (asymmetric-exit CWE-401 leak!).
    LiveAndFreed(u32),
    StackSlot(i64),
}

impl PtrState {
    fn alloc_id(self) -> Option<u32> {
        match self {
            Self::MaybeNullHeap(id)
            | Self::LiveHeap(id)
            | Self::NullOrLive(id)
            | Self::Freed(id)
            | Self::NullOrFreed(id)
            | Self::LiveAndFreed(id) => Some(id),
            _ => None,
        }
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Null, Self::LiveHeap(id) | Self::NullOrLive(id))
            | (Self::LiveHeap(id) | Self::NullOrLive(id), Self::Null) => Self::NullOrLive(id),
            (Self::LiveHeap(id), Self::NullOrLive(id2))
            | (Self::NullOrLive(id), Self::LiveHeap(id2))
                if id == id2 =>
            {
                Self::NullOrLive(id)
            }
            (Self::Null, Self::MaybeNullHeap(id)) | (Self::MaybeNullHeap(id), Self::Null) => {
                Self::MaybeNullHeap(id)
            }
            (Self::LiveHeap(id) | Self::NullOrLive(id), Self::MaybeNullHeap(id2))
            | (Self::MaybeNullHeap(id), Self::LiveHeap(id2) | Self::NullOrLive(id2))
                if id == id2 =>
            {
                Self::MaybeNullHeap(id)
            }
            (Self::Null, Self::Freed(id) | Self::NullOrFreed(id))
            | (Self::Freed(id) | Self::NullOrFreed(id), Self::Null) => Self::NullOrFreed(id),
            (Self::Freed(id), Self::NullOrFreed(id2))
            | (Self::NullOrFreed(id), Self::Freed(id2))
                if id == id2 =>
            {
                Self::NullOrFreed(id)
            }
            (
                Self::LiveHeap(id) | Self::NullOrLive(id),
                Self::Freed(id2) | Self::NullOrFreed(id2),
            )
            | (
                Self::Freed(id) | Self::NullOrFreed(id),
                Self::LiveHeap(id2) | Self::NullOrLive(id2),
            ) if id == id2 => Self::LiveAndFreed(id),
            (
                Self::LiveAndFreed(id),
                Self::Null
                | Self::Freed(_)
                | Self::NullOrFreed(_)
                | Self::LiveHeap(_)
                | Self::NullOrLive(_),
            )
            | (
                Self::Null
                | Self::Freed(_)
                | Self::NullOrFreed(_)
                | Self::LiveHeap(_)
                | Self::NullOrLive(_),
                Self::LiveAndFreed(id),
            ) => Self::LiveAndFreed(id),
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
    heap_offset_nonzero: bool,
    /// When loaded via an indexed stack-slot array (`movq -800(%rbp,%rax,8), %rdi`) in a small counted loop
    /// where two distinct indices hold the same `LiveHeap(aid)`, records `Some(aid)` for double-free detection.
    loop_dup_free_aid: Option<u32>,
    /// True iff value is an unmodified copy of entry argument `%edi`/`%rdi` (detects `f(n--)` self-recursion).
    is_orig_param0: bool,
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
            heap_offset_nonzero: false,
            loop_dup_free_aid: None,
            is_orig_param0: false,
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
            heap_offset_nonzero: false,
            loop_dup_free_aid: None,
            is_orig_param0: false,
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
            heap_offset_nonzero: self.heap_offset_nonzero || other.heap_offset_nonzero,
            loop_dup_free_aid: if self.loop_dup_free_aid == other.loop_dup_free_aid {
                self.loop_dup_free_aid
            } else {
                None
            },
            is_orig_param0: self.is_orig_param0 && other.is_orig_param0,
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
    /// Stack slots written on one incoming branch of a join but uninitialized on another.
    maybe_uninit_slots: BTreeSet<i64>,
    addr_taken_slots: BTreeSet<i64>,
    stack_arrays: BTreeMap<i64, usize>,
    /// Active M1 anchored-regex character-set mask narrowed in this function (`CharSet::ALL` initially).
    regex_mask: CharSet,
    /// Allocation byte size for `LiveHeap(aid)` / `MaybeNullHeap(aid)` when allocated with a constant size.
    alloc_sizes: BTreeMap<u32, i128>,
    last_cmp: Option<CmpState>,
    next_alloc_id: u32,
}

impl FrameState {
    fn new() -> Self {
        Self {
            reachable: true,
            regs: BTreeMap::new(),
            slots: BTreeMap::new(),
            maybe_uninit_slots: BTreeSet::new(),
            addr_taken_slots: BTreeSet::new(),
            stack_arrays: BTreeMap::new(),
            regex_mask: CharSet::ALL,
            alloc_sizes: BTreeMap::new(),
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
            if matches!(
                v.ptr,
                PtrState::LiveHeap(id) | PtrState::MaybeNullHeap(id) | PtrState::NullOrLive(id)
                    if id == aid
            ) {
                v.ptr = PtrState::Freed(aid);
            }
        }
        for v in self.slots.values_mut() {
            if matches!(
                v.ptr,
                PtrState::LiveHeap(id) | PtrState::MaybeNullHeap(id) | PtrState::NullOrLive(id)
                    if id == aid
            ) {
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
        let mut maybe_uninit_slots: BTreeSet<i64> = self
            .maybe_uninit_slots
            .union(&other.maybe_uninit_slots)
            .copied()
            .collect();
        for (&k, v1) in &self.slots {
            if let Some(v2) = other.slots.get(&k) {
                slots.insert(k, v1.join(v2));
            } else {
                maybe_uninit_slots.insert(k);
            }
        }
        for &k in other.slots.keys() {
            if !self.slots.contains_key(&k) {
                maybe_uninit_slots.insert(k);
            }
        }
        let mut stack_arrays = self.stack_arrays.clone();
        for (&k, &sz) in &other.stack_arrays {
            stack_arrays.entry(k).or_insert(sz);
        }
        let mut alloc_sizes = self.alloc_sizes.clone();
        for (&k, &sz) in &other.alloc_sizes {
            alloc_sizes.entry(k).or_insert(sz);
        }
        Self {
            reachable: true,
            regs,
            slots,
            maybe_uninit_slots,
            addr_taken_slots: self
                .addr_taken_slots
                .union(&other.addr_taken_slots)
                .copied()
                .collect(),
            stack_arrays,
            regex_mask: self.regex_mask.union(other.regex_mask),
            alloc_sizes,
            last_cmp: None,
            next_alloc_id: self.next_alloc_id.max(other.next_alloc_id),
        }
    }
}

#[derive(Clone, Debug)]
struct AsmInst<'a> {
    line: u32,
    op: Option<AsmOp>,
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
    let const_strings = collect_const_strings(&doc.source);
    let fns = parse_asm_functions(&doc.source);
    if fns.is_empty() {
        return Vec::new();
    }

    // Phase 1: 1-hop intra-file `MustFree`, `SwapPtrs`, and defined-function symbol set.
    let mut defined_fns: BTreeSet<String> = BTreeSet::new();
    let mut must_free_rdi: BTreeSet<String> = BTreeSet::new();
    let mut swap_rdi_rsi: BTreeSet<String> = BTreeSet::new();
    for f in &fns {
        defined_fns.insert(f.name.clone());
        if fn_unconditionally_frees_rdi(f) {
            must_free_rdi.insert(f.name.clone());
        } else if fn_swaps_rdi_rsi(f) {
            swap_rdi_rsi.insert(f.name.clone());
        }
    }

    // Phase 2: Analyze each function over its basic-block CFG.
    let mut findings = Vec::new();
    for f in &fns {
        analyze_asm_fn(
            f,
            &defined_fns,
            &must_free_rdi,
            &swap_rdi_rsi,
            &const_sizes,
            &const_strings,
            &mut findings,
        );
    }
    findings
}

fn collect_const_strings(source: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut cur_label: Option<String> = None;
    for raw_line in source.lines() {
        let line = strip_asm_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(lbl) = line.strip_suffix(':') {
            cur_label = Some(lbl.trim().to_string());
            continue;
        }
        if let Some(ref lbl) = cur_label
            && line.starts_with('.')
            && let Some(q1) = line.find('"')
            && let Some(q2) = line.rfind('"')
            && q2 > q1
        {
            let unescaped = unescape_gas_str(&line[q1 + 1..q2]);
            out.entry(lbl.clone()).or_insert(unescaped);
            cur_label = None;
        }
    }
    out
}

fn unescape_gas_str(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some('\'') => out.push('\''),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => break,
            }
        } else {
            out.push(c);
        }
    }
    out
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
        match parse_gas_directive(dir) {
            Some(AsmDir::Long) => cur_bytes += 4,
            Some(AsmDir::Quad) => cur_bytes += 8,
            Some(AsmDir::Short) => cur_bytes += 2,
            Some(AsmDir::Byte) => cur_bytes += 1,
            Some(AsmDir::Zero) => {
                if let Some(arg) = parts.next()
                    && let Ok(n) = arg.trim_end_matches(',').parse::<usize>()
                {
                    cur_bytes += n;
                }
            }
            Some(AsmDir::Section) => {
                if let Some(prev) = cur_label.take()
                    && cur_bytes > 0
                {
                    out.insert(prev, cur_bytes);
                }
                cur_bytes = 0;
            }
            _ => {}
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
        let first_tok = line.split_whitespace().next().unwrap_or("");
        if let Some(dir) = parse_gas_directive(first_tok) {
            match dir {
                AsmDir::Section => in_text = is_gas_text_section_line(line),
                AsmDir::Text => in_text = true,
                _ => {}
            }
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
        if line.starts_with('.') {
            continue;
        }
        let Some(cur_fn) = fns.last_mut() else {
            continue;
        };
        let Some(cur_bb) = cur_fn.blocks.last_mut() else {
            continue;
        };
        if let Some((op_s, rest)) = split_op_and_operands(line) {
            let op = parse_x86_64_op(op_s);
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
        let Some(op) = inst.op else { continue };
        if is_branch_op(op) || op == AsmOp::Ret {
            return false;
        }
        if op == AsmOp::MovQ && inst.ops.len() == 2 {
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
        } else if op == AsmOp::Call && inst.ops.len() == 1 {
            let sym = inst.ops[0].trim().trim_start_matches('_');
            if is_c_free(sym) && rdi_regs.contains(&Reg::Rdi) {
                return true;
            }
            rdi_regs.retain(|r| !r.is_caller_saved());
        }
    }
    false
}

fn fn_swaps_rdi_rsi(f: &AsmFn<'_>) -> bool {
    if f.blocks.len() != 1 {
        return false;
    }
    let entry = &f.blocks[0];
    let mut rdi_slots: BTreeSet<i64> = BTreeSet::new();
    let mut rsi_slots: BTreeSet<i64> = BTreeSet::new();
    let mut rdi_regs: BTreeSet<Reg> = BTreeSet::from([Reg::Rdi]);
    let mut rsi_regs: BTreeSet<Reg> = BTreeSet::from([Reg::Rsi]);
    let mut deref_rdi_regs: BTreeSet<Reg> = BTreeSet::new();
    let mut deref_rsi_regs: BTreeSet<Reg> = BTreeSet::new();
    let mut deref_rdi_slots: BTreeSet<i64> = BTreeSet::new();
    let mut deref_rsi_slots: BTreeSet<i64> = BTreeSet::new();
    let mut wrote_rsi_to_rdi = false;
    let mut wrote_rdi_to_rsi = false;

    for inst in &entry.insts {
        let Some(op) = inst.op else { continue };
        if op == AsmOp::Call || is_branch_op(op) {
            return false;
        }
        if op == AsmOp::MovQ && inst.ops.len() == 2 {
            let src = inst.ops[0];
            let dst = inst.ops[1];
            let src_is_rdi = Reg::parse(src).is_some_and(|r| rdi_regs.contains(&r))
                || matches!(parse_mem_operand(src), Some(MemOperand::RbpSlot(off)) if rdi_slots.contains(&off));
            let src_is_rsi = Reg::parse(src).is_some_and(|r| rsi_regs.contains(&r))
                || matches!(parse_mem_operand(src), Some(MemOperand::RbpSlot(off)) if rsi_slots.contains(&off));
            let src_is_deref_rdi = Reg::parse(src).is_some_and(|r| deref_rdi_regs.contains(&r))
                || matches!(parse_mem_operand(src), Some(MemOperand::RbpSlot(off)) if deref_rdi_slots.contains(&off))
                || matches!(parse_mem_operand(src), Some(MemOperand::RegDeref(r)) if rdi_regs.contains(&r));
            let src_is_deref_rsi = Reg::parse(src).is_some_and(|r| deref_rsi_regs.contains(&r))
                || matches!(parse_mem_operand(src), Some(MemOperand::RbpSlot(off)) if deref_rsi_slots.contains(&off))
                || matches!(parse_mem_operand(src), Some(MemOperand::RegDeref(r)) if rsi_regs.contains(&r));

            if let Some(dr) = Reg::parse(dst) {
                rdi_regs.remove(&dr);
                rsi_regs.remove(&dr);
                deref_rdi_regs.remove(&dr);
                deref_rsi_regs.remove(&dr);
                if src_is_rdi {
                    rdi_regs.insert(dr);
                }
                if src_is_rsi {
                    rsi_regs.insert(dr);
                }
                if src_is_deref_rdi {
                    deref_rdi_regs.insert(dr);
                }
                if src_is_deref_rsi {
                    deref_rsi_regs.insert(dr);
                }
            } else if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(dst) {
                rdi_slots.remove(&off);
                rsi_slots.remove(&off);
                deref_rdi_slots.remove(&off);
                deref_rsi_slots.remove(&off);
                if src_is_rdi {
                    rdi_slots.insert(off);
                }
                if src_is_rsi {
                    rsi_slots.insert(off);
                }
                if src_is_deref_rdi {
                    deref_rdi_slots.insert(off);
                }
                if src_is_deref_rsi {
                    deref_rsi_slots.insert(off);
                }
            } else if let Some(MemOperand::RegDeref(r)) = parse_mem_operand(dst) {
                if rdi_regs.contains(&r) && src_is_deref_rsi {
                    wrote_rsi_to_rdi = true;
                }
                if rsi_regs.contains(&r) && src_is_deref_rdi {
                    wrote_rdi_to_rsi = true;
                }
            }
        }
    }
    wrote_rsi_to_rdi && wrote_rdi_to_rsi
}

#[derive(Default)]
struct FnAsmMeta {
    written_slots: BTreeSet<i64>,
    written_ranges: Vec<(i64, i64)>,
    indexed_written_bases: BTreeSet<i64>,
    addr_taken_slots: BTreeSet<i64>,
    freed_allocs: BTreeSet<u32>,
    escaped_allocs: BTreeSet<u32>,
    returned_allocs: BTreeSet<u32>,
    alloc_lines: BTreeMap<u32, u32>,
    reported_leaks: BTreeSet<u32>,
    must_enter_loops: BTreeSet<usize>,
    loop_freed_allocs: BTreeMap<usize, BTreeSet<u32>>,
    reported_self_rec: bool,
    is_single_arg: bool,
}

fn check_uncond_self_recursion(
    f: &AsmFn<'_>,
    lbl_to_idx: &BTreeMap<&str, usize>,
    findings: &mut Vec<RawFinding>,
) {
    let mut cur_idx = 0usize;
    let mut visited = BTreeSet::new();
    while visited.insert(cur_idx) && cur_idx < f.blocks.len() {
        let bb = &f.blocks[cur_idx];
        let mut jumped = false;
        for inst in &bb.insts {
            let Some(op) = inst.op else { continue };
            if is_cond_branch_op(op) || op == AsmOp::Ret {
                return;
            }
            if op == AsmOp::Call && inst.ops.len() == 1 {
                let raw_sym = inst.ops[0].trim();
                let sym = raw_sym.trim_start_matches('_');
                if raw_sym == f.name {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UnconditionalRecursion,
                        rule_tag: "asm_uncond_recursion".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(inst.line),
                        message: format!(
                            "Layer A x86_64 ISA: `{raw_sym}` recursively calls itself with zero dominating base-case exit"
                        ),
                    });
                    return;
                }
                if is_c_noreturn(sym) {
                    return;
                }
            }
            if op == AsmOp::Jmp {
                if let Some(target) = inst.ops.first()
                    && let Some(&next_idx) = lbl_to_idx.get(target.trim())
                {
                    cur_idx = next_idx;
                    jumped = true;
                    break;
                }
                return;
            }
        }
        if !jumped {
            cur_idx += 1;
        }
    }
}

fn check_asm_infinite_loops(
    f: &AsmFn<'_>,
    lbl_to_idx: &BTreeMap<&str, usize>,
    in_states: &[Option<FrameState>],
    findings: &mut Vec<RawFinding>,
) {
    let mut reported_hdrs = BTreeSet::new();
    for (back_idx, bb) in f.blocks.iter().enumerate() {
        let Some(last) = bb.insts.last() else {
            continue;
        };
        if last.op != Some(AsmOp::Jmp) {
            continue;
        }
        let Some(target) = last.ops.first() else {
            continue;
        };
        let Some(&hdr_idx) = lbl_to_idx.get(target.trim()) else {
            continue;
        };
        if hdr_idx > back_idx || !reported_hdrs.insert(hdr_idx) {
            continue;
        }
        let mut has_ret_or_noreturn = false;
        let mut exit_branches: Vec<(usize, AsmOp, Option<CmpState>)> = Vec::new();
        let mut loop_written_slots: BTreeSet<i64> = BTreeSet::new();
        let mut loop_addr_taken: BTreeSet<i64> = BTreeSet::new();

        for (bi, lbb) in f.blocks[hdr_idx..=back_idx].iter().enumerate() {
            let mut local_cmp: Option<CmpState> = None;
            for inst in &lbb.insts {
                let Some(op) = inst.op else { continue };
                if op == AsmOp::Ret {
                    has_ret_or_noreturn = true;
                }
                if op == AsmOp::Call && inst.ops.len() == 1 {
                    let sym = inst.ops[0].trim().trim_start_matches('_');
                    if is_c_noreturn(sym) {
                        has_ret_or_noreturn = true;
                    }
                }
                if op == AsmOp::Jmp {
                    let t_idx = inst
                        .ops
                        .first()
                        .and_then(|t| lbl_to_idx.get(t.trim()).copied());
                    if t_idx.is_none_or(|t| t > back_idx || t < hdr_idx) {
                        has_ret_or_noreturn = true;
                    }
                }
                if op == AsmOp::LeaQ
                    && inst.ops.len() == 2
                    && let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(inst.ops[0])
                {
                    loop_addr_taken.insert(off);
                }
                if matches!(op, AsmOp::Mov | AsmOp::MovQ | AsmOp::MovL)
                    && inst.ops.len() == 2
                    && let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(inst.ops[1])
                {
                    loop_written_slots.insert(off);
                }
                if op == AsmOp::Cmp && inst.ops.len() == 2 {
                    if let Some(imm) = parse_imm(inst.ops[0])
                        && let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(inst.ops[1])
                    {
                        local_cmp = Some(CmpState {
                            target: CmpTarget::Slot(off),
                            imm,
                        });
                    } else {
                        local_cmp = None;
                    }
                }
                if is_cond_branch_op(op) {
                    let t_idx = inst
                        .ops
                        .first()
                        .and_then(|t| lbl_to_idx.get(t.trim()).copied());
                    if t_idx.is_none_or(|t| t > back_idx || t < hdr_idx) {
                        exit_branches.push((hdr_idx + bi, op, local_cmp.clone()));
                    }
                }
            }
        }
        if has_ret_or_noreturn {
            continue;
        }
        if exit_branches.is_empty() {
            findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::InfiniteLoop,
                rule_tag: "asm_infinite_loop".to_string(),
                span: Span::new(0, 0),
                line_override: Some(last.line),
                message: "Layer A x86_64 ISA: unconditional loop backedge with zero exit branches"
                    .to_string(),
            });
            continue;
        }
        if exit_branches.len() == 1
            && let (
                eb_bb,
                eb_op,
                Some(CmpState {
                    target: CmpTarget::Slot(off),
                    imm,
                }),
            ) = &exit_branches[0]
            && *eb_bb == hdr_idx
            && !loop_written_slots.contains(off)
            && !loop_addr_taken.contains(off)
            && let Some(Some(entry_st)) = in_states.get(hdr_idx)
            && !entry_st.addr_taken_slots.contains(off)
            && let Some(v) = entry_st.get_slot(*off).int_val
        {
            let exits_immediately = match eb_op {
                AsmOp::Je => v == *imm,
                AsmOp::Jne => v != *imm,
                AsmOp::Jg => v > *imm,
                AsmOp::Jge => v >= *imm,
                AsmOp::Jl => v < *imm,
                AsmOp::Jle => v <= *imm,
                AsmOp::Ja => (v as u128) > (*imm as u128),
                AsmOp::Jae => (v as u128) >= (*imm as u128),
                AsmOp::Jb => (v as u128) < (*imm as u128),
                AsmOp::Jbe => (v as u128) <= (*imm as u128),
                _ => true,
            };
            if !exits_immediately {
                findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::InfiniteLoop,
                    rule_tag: "asm_infinite_loop_invariant".to_string(),
                    span: Span::new(0, 0),
                    line_override: Some(last.line),
                    message: "Layer A x86_64 ISA: loop exit condition depends on loop-invariant stack slot that never exits".to_string(),
                });
            }
        }
    }
}

fn analyze_asm_fn(
    f: &AsmFn<'_>,
    defined_fns: &BTreeSet<String>,
    must_free_rdi: &BTreeSet<String>,
    swap_rdi_rsi: &BTreeSet<String>,
    const_sizes: &BTreeMap<String, usize>,
    const_strings: &BTreeMap<String, String>,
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

    check_uncond_self_recursion(f, &lbl_to_idx, findings);

    let mut meta = FnAsmMeta::default();
    let entry_reads_multi_arg = f.blocks[0].insts.iter().any(|inst| {
        matches!(inst.op, Some(AsmOp::Mov | AsmOp::MovQ | AsmOp::MovL))
            && inst.ops.len() == 2
            && matches!(
                Reg::parse(inst.ops[0]),
                Some(Reg::Rsi | Reg::Rdx | Reg::Rcx)
            )
            && matches!(parse_mem_operand(inst.ops[1]), Some(MemOperand::RbpSlot(_)))
    });
    meta.is_single_arg = !entry_reads_multi_arg;
    for bb in &f.blocks {
        for inst in &bb.insts {
            let Some(op) = inst.op else {
                // Unknown instruction writing a stack slot (e.g. `movss`, `stosq`, `addl $1, -4(%rbp)`):
                if let Some(last_op) = inst.ops.last() {
                    match parse_mem_operand(last_op) {
                        Some(MemOperand::RbpSlot(off)) => {
                            meta.written_slots.insert(off);
                            meta.written_ranges.push((off, off + 8));
                        }
                        Some(MemOperand::RbpIndexed { base_off, .. }) => {
                            meta.written_slots.insert(base_off);
                            meta.indexed_written_bases.insert(base_off);
                        }
                        _ => {}
                    }
                }
                continue;
            };
            if op == AsmOp::LeaQ
                && inst.ops.len() == 2
                && let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(inst.ops[0])
            {
                meta.addr_taken_slots.insert(off);
            }
            if matches!(
                op,
                AsmOp::Mov | AsmOp::MovQ | AsmOp::MovL | AsmOp::Add | AsmOp::Sub | AsmOp::Xor
            ) && inst.ops.len() == 2
            {
                let width = match op {
                    AsmOp::MovQ => 8,
                    AsmOp::MovL => 4,
                    AsmOp::Mov => 2,
                    _ => 8,
                };
                match parse_mem_operand(inst.ops[1]) {
                    Some(MemOperand::RbpSlot(off)) => {
                        meta.written_slots.insert(off);
                        meta.written_ranges.push((off, off + width));
                    }
                    Some(MemOperand::RbpIndexed { base_off, .. }) => {
                        meta.written_slots.insert(base_off);
                        meta.indexed_written_bases.insert(base_off);
                    }
                    _ => {}
                }
            }
        }
    }

    let mut in_states: Vec<Option<FrameState>> = vec![None; n_bb];
    let mut entry_st = FrameState::new();
    let mut p0 = AsmVal::unknown();
    p0.is_orig_param0 = true;
    entry_st.regs.insert(Reg::Rdi, p0);
    in_states[0] = Some(entry_st);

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
                if inst.op == Some(AsmOp::Ret) {
                    let ret_aid = st.get_reg(Reg::Rax).ptr.alloc_id();
                    if let Some(aid) = ret_aid {
                        meta.returned_allocs.insert(aid);
                        meta.escaped_allocs.insert(aid);
                    }
                    if emit {
                        check_asm_leaks_on_ret(&st, &mut meta, inst.line, findings);
                    }
                    fell_through = false;
                    break;
                }
                if inst.op == Some(AsmOp::Jmp) {
                    if let Some(target) = inst.ops.first()
                        && let Some(&t_idx) = lbl_to_idx.get(target.trim())
                    {
                        merge_in_state(&mut in_states[t_idx], &st);
                    }
                    fell_through = false;
                    break;
                }
                if let Some(cond_op) = inst.op
                    && is_cond_branch_op(cond_op)
                {
                    let target_idx = inst
                        .ops
                        .first()
                        .and_then(|t| lbl_to_idx.get(t.trim()).copied());
                    let (mut taken_st, fall_st) =
                        split_cond_branch(cond_op, &st, bb_idx, f, &mut meta);
                    if meta.must_enter_loops.contains(&bb_idx)
                        && let Some(freed_in_loop) = meta.loop_freed_allocs.get(&bb_idx)
                    {
                        for &aid in freed_in_loop {
                            for v in taken_st
                                .slots
                                .values_mut()
                                .chain(taken_st.regs.values_mut())
                            {
                                if v.ptr == PtrState::LiveAndFreed(aid) {
                                    v.ptr = PtrState::Freed(aid);
                                }
                            }
                        }
                    }
                    if let Some(t_idx) = target_idx
                        && taken_st.reachable
                    {
                        merge_in_state(&mut in_states[t_idx], &taken_st);
                    }
                    st = fall_st;
                    continue;
                }
                let mut ictx = AsmInstCtx {
                    fn_name: &f.name,
                    bb_idx,
                    defined_fns,
                    must_free_rdi,
                    swap_rdi_rsi,
                    const_sizes,
                    const_strings,
                    meta: &mut meta,
                    emit,
                };
                exec_asm_inst(inst, &mut st, &mut ictx, findings);
            }
            if fell_through && st.reachable && bb_idx + 1 < n_bb {
                merge_in_state(&mut in_states[bb_idx + 1], &st);
            }
        }
    }

    check_asm_infinite_loops(f, &lbl_to_idx, &in_states, findings);
}

fn check_asm_leaks_on_ret(
    st: &FrameState,
    meta: &mut FnAsmMeta,
    ret_line: u32,
    findings: &mut Vec<RawFinding>,
) {
    let ret_aid = st.get_reg(Reg::Rax).ptr.alloc_id();
    for v in st.slots.values().chain(st.regs.values()) {
        match v.ptr {
            PtrState::LiveAndFreed(aid)
                if Some(aid) != ret_aid
                    && !meta.returned_allocs.contains(&aid)
                    && meta.reported_leaks.insert(aid) =>
            {
                let line = meta.alloc_lines.get(&aid).copied().unwrap_or(ret_line);
                findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::MemoryLeak,
                    rule_tag: "asm_heap_leak_asym".to_string(),
                    span: Span::new(0, 0),
                    line_override: Some(line),
                    message: "Layer A x86_64 ISA: heap allocation freed on one path leaks on an asymmetric exit path".to_string(),
                });
            }
            PtrState::LiveHeap(aid) | PtrState::NullOrLive(aid)
                if Some(aid) != ret_aid
                    && !meta.returned_allocs.contains(&aid)
                    && !meta.escaped_allocs.contains(&aid)
                    && !meta.freed_allocs.contains(&aid)
                    && meta.reported_leaks.insert(aid) =>
            {
                let line = meta.alloc_lines.get(&aid).copied().unwrap_or(ret_line);
                findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::MemoryLeak,
                    rule_tag: "asm_heap_leak_non_escaping".to_string(),
                    span: Span::new(0, 0),
                    line_override: Some(line),
                    message: "Layer A x86_64 ISA: non-escaping heap allocation reaches `retq` without deallocation".to_string(),
                });
            }
            _ => {}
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
    op: AsmOp,
    st: &FrameState,
    bb_idx: usize,
    f: &AsmFn<'_>,
    meta: &mut FnAsmMeta,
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

    let static_taken: Option<bool> = cur_val.int_val.map(|v| match op {
        AsmOp::Je => v == cmp.imm,
        AsmOp::Jne => v != cmp.imm,
        AsmOp::Jg => v > cmp.imm,
        AsmOp::Jge => v >= cmp.imm,
        AsmOp::Jl => v < cmp.imm,
        AsmOp::Jle => v <= cmp.imm,
        AsmOp::Ja => (v as u128) > (cmp.imm as u128),
        AsmOp::Jae => (v as u128) >= (cmp.imm as u128),
        AsmOp::Jb => (v as u128) < (cmp.imm as u128),
        AsmOp::Jbe => (v as u128) <= (cmp.imm as u128),
        _ => false,
    });

    if let Some(is_taken) = static_taken {
        let is_loop_hdr =
            matches!(cmp.target, CmpTarget::Slot(off) if block_has_backedge_inc(bb_idx, off, f));
        if !is_loop_hdr {
            if is_taken {
                fall.reachable = false;
            } else {
                taken.reachable = false;
            }
        } else if !is_taken {
            meta.must_enter_loops.insert(bb_idx);
            taken.reachable = false;
        }
    }

    if cmp.imm == 0 && matches!(op, AsmOp::Je | AsmOp::Jne) {
        let taken_is_null = op == AsmOp::Je;
        refine_ptr_null(&mut taken, &cmp.target, taken_is_null);
        refine_ptr_null(&mut fall, &cmp.target, !taken_is_null);
    }

    if let CmpTarget::Slot(off) = cmp.target
        && matches!(op, AsmOp::Jg | AsmOp::Jge)
        && block_has_backedge_inc(bb_idx, off, f)
    {
        let max_in_body = if op == AsmOp::Jg {
            cmp.imm
        } else {
            cmp.imm - 1
        };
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
            if inst.op == Some(AsmOp::Jmp) && inst.ops.first().is_some_and(|t| t.trim() == hdr_lbl)
            {
                jumps_back = true;
            }
            if inst.op == Some(AsmOp::MovL)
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
        } else if matches!(v.ptr, PtrState::Null | PtrState::MaybeNullExt) {
            v.ptr = PtrState::Unknown;
        }
        if v.int_val == Some(0) {
            v.int_val = None;
        }
    }
}

struct AsmInstCtx<'a> {
    fn_name: &'a str,
    bb_idx: usize,
    defined_fns: &'a BTreeSet<String>,
    must_free_rdi: &'a BTreeSet<String>,
    swap_rdi_rsi: &'a BTreeSet<String>,
    const_sizes: &'a BTreeMap<String, usize>,
    const_strings: &'a BTreeMap<String, String>,
    meta: &'a mut FnAsmMeta,
    emit: bool,
}
fn exec_asm_inst(
    inst: &AsmInst<'_>,
    st: &mut FrameState,
    ictx: &mut AsmInstCtx<'_>,
    findings: &mut Vec<RawFinding>,
) {
    let line = inst.line;
    let emit = ictx.emit;
    let Some(op) = inst.op else {
        // Unrecognized x86_64 instruction (e.g. `andq`, `shlq`, `imull`, `movss`):
        // conservatively clobber AT&T destination operand so stale `from_slot`/`int_val` never leak!
        if let Some(dst) = inst.ops.last() {
            if let Some(dr) = Reg::parse(dst) {
                st.regs.insert(dr, AsmVal::unknown());
            } else if let Some(MemOperand::RbpSlot(off)) = parse_mem_operand(dst) {
                st.slots.insert(off, AsmVal::unknown());
                st.maybe_uninit_slots.remove(&off);
            }
        }
        return;
    };
    match op {
        AsmOp::Call if inst.ops.len() == 1 => {
            let raw_sym = inst.ops[0].trim();
            let sym = raw_sym.trim_start_matches('_');
            let rdi = st.get_reg(Reg::Rdi);

            if is_c_alloc(sym) {
                let aid = st.fresh_id();
                let alloc_sz = rdi.int_val;
                ictx.meta.alloc_lines.insert(aid, line);
                clobber_caller_saved(st);
                if let Some(sz) = alloc_sz
                    && sz > 0
                {
                    st.alloc_sizes.insert(aid, sz);
                }
                st.regs.insert(
                    Reg::Rax,
                    AsmVal {
                        ptr: PtrState::MaybeNullHeap(aid),
                        int_val: None,
                        loop_hi: None,
                        from_slot: None,
                        const_sym: None,
                        heap_offset_nonzero: false,
                        loop_dup_free_aid: None,
                        is_orig_param0: false,
                    },
                );
                return;
            }
            if emit
                && raw_sym == ictx.fn_name
                && rdi.is_orig_param0
                && ictx.meta.is_single_arg
                && !ictx.meta.reported_self_rec
            {
                ictx.meta.reported_self_rec = true;
                findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UnconditionalRecursion,
                    rule_tag: "asm_self_rec_unchanged_param".to_string(),
                    span: Span::new(0, 0),
                    line_override: Some(line),
                    message: format!(
                        "Layer A x86_64 ISA: `{raw_sym}` recursively invokes itself with unmodified `%rdi`/`%edi` argument"
                    ),
                });
            }
            if is_c_free(sym) || ictx.must_free_rdi.contains(raw_sym) {
                let is_direct_free = is_c_free(sym);
                if emit
                    && is_direct_free
                    && rdi.heap_offset_nonzero
                    && matches!(rdi.ptr, PtrState::LiveHeap(_) | PtrState::MaybeNullHeap(_))
                {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::FreeNonBasePointer,
                        rule_tag: "asm_free_non_base".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message: format!(
                            "Layer A x86_64 ISA: `{raw_sym}` invoked on non-base heap pointer in `%rdi`"
                        ),
                    });
                }
                if emit && is_direct_free && rdi.loop_dup_free_aid.is_some() {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::DoubleFree,
                        rule_tag: "asm_double_free_loop_alias".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message: format!(
                            "Layer A x86_64 ISA: `{raw_sym}` frees aliased stack-array heap pointer multiple times in loop"
                        ),
                    });
                }
                match rdi.ptr {
                    PtrState::Freed(_) => {
                        if emit {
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
                    PtrState::LiveHeap(aid)
                    | PtrState::MaybeNullHeap(aid)
                    | PtrState::NullOrLive(aid) => {
                        ictx.meta.freed_allocs.insert(aid);
                        if ictx.meta.must_enter_loops.contains(&ictx.bb_idx) {
                            ictx.meta
                                .loop_freed_allocs
                                .entry(ictx.bb_idx)
                                .or_default()
                                .insert(aid);
                        }
                        st.mark_alloc_freed(aid);
                    }
                    _ => {}
                }
                clobber_caller_saved(st);
                return;
            }
            if ictx.swap_rdi_rsi.contains(raw_sym) {
                let rsi = st.get_reg(Reg::Rsi);
                if let (PtrState::StackSlot(o1), PtrState::StackSlot(o2)) = (rdi.ptr, rsi.ptr) {
                    let v1 = st.get_slot(o1);
                    let v2 = st.get_slot(o2);
                    st.slots.insert(o1, v2);
                    st.slots.insert(o2, v1);
                    clobber_caller_saved(st);
                    return;
                }
            }
            if is_c_noreturn(sym) {
                st.reachable = false;
                return;
            }
            // M1 Anchored Regex Literal Narrowing in x86_64: passing `^...$` `.cstring` literal narrows `st.regex_mask`.
            for arg_r in [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx] {
                if let Some(ref sym_name) = st.get_reg(arg_r).const_sym
                    && let Some(lit) = ictx.const_strings.get(sym_name)
                    && let Some(mask) = CharSet::from_anchored_regex_literal(lit)
                {
                    st.regex_mask = st.regex_mask.intersect(mask);
                }
            }

            // SysV AMD64 variadic format calls (`%al == 0`):
            // - FORTIFY `sprintf(dst, 0, obj_sz, fmt_in_%rcx, src_in_%r8)` -> unbounded `%s` into fixed <= 64B buffer
            // - FORTIFY `snprintf(dst, sz, 0, obj_sz, fmt_in_%r8, arg_in_%r9)` -> CSMI M2a+M3 SQL/LDAP/XPath oracles!
            if emit && st.get_reg(Reg::Rax).int_val == Some(0) {
                let rcx_fmt = st
                    .get_reg(Reg::Rcx)
                    .const_sym
                    .and_then(|s| ictx.const_strings.get(&s));
                let r8_fmt = st
                    .get_reg(Reg::R8)
                    .const_sym
                    .and_then(|s| ictx.const_strings.get(&s));
                if st.get_reg(Reg::Rsi).int_val == Some(0)
                    && let Some(fmt_str) = rcx_fmt
                    && let Some((_, slots)) = parse_format_literal(fmt_str)
                    && slots.contains(&FmtSlotKind::StringLike)
                {
                    let dst_small_stack = st
                        .get_reg(Reg::Rdx)
                        .int_val
                        .is_some_and(|n| (1..=64).contains(&n));
                    let dst_small_heap = rdi
                        .ptr
                        .alloc_id()
                        .and_then(|aid| st.alloc_sizes.get(&aid).copied())
                        .is_some_and(|n| (1..=64).contains(&n));
                    if dst_small_stack || dst_small_heap {
                        findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::BufferOverflow,
                            rule_tag: "asm_unbounded_sprintf_s".to_string(),
                            span: Span::new(0, 0),
                            line_override: Some(line),
                            message: format!(
                                "Layer A x86_64 ISA: unbounded `%s` format copy via `{raw_sym}` into fixed-size buffer"
                            ),
                        });
                    }
                }
                let (csmi_fmt, csmi_arg_reg) = if st.get_reg(Reg::Rdx).int_val == Some(0) {
                    if r8_fmt.is_some() {
                        (r8_fmt, Reg::R9)
                    } else {
                        (rcx_fmt, Reg::R8)
                    }
                } else if rcx_fmt.is_some() {
                    (rcx_fmt, Reg::R8)
                } else {
                    (r8_fmt, Reg::R9)
                };
                let arg_is_const_lit = st
                    .get_reg(csmi_arg_reg)
                    .const_sym
                    .as_ref()
                    .and_then(|s| ictx.const_strings.get(s));
                if let Some(fmt_str) = csmi_fmt
                    && arg_is_const_lit.is_none()
                    && let Some((_, slots)) = parse_format_literal(fmt_str)
                    && slots.contains(&FmtSlotKind::StringLike)
                {
                    let mut hole_arg = AbstractVal::unknown();
                    hole_arg.str_val = StringTemplate::Unknown {
                        alphabet: DualAlphabet::from_may(st.regex_mask),
                        provenance: Provenance::FreshExt,
                        excluded: BTreeSet::new(),
                        passed_opaque_call: false,
                        param_idx: None,
                    };
                    let args_vec = vec![hole_arg; slots.len()];
                    if let Some(tpl) = apply_format_template(fmt_str, &args_vec) {
                        let mut csmi_out = Vec::new();
                        check_sql_template_breakout(&tpl, Span::new(0, 0), &mut csmi_out);
                        check_ldap_filter_breakout(&tpl, Span::new(0, 0), &mut csmi_out);
                        check_xpath_predicate_breakout(&tpl, Span::new(0, 0), &mut csmi_out);
                        for mut f in csmi_out {
                            f.line_override = Some(line);
                            findings.push(f);
                        }
                    }
                }
            }

            // SysV AMD64 variadic print (`%rdi` = rodata literal, `%al` = 0) and FORTIFY copy (`%rdx` = -1)
            // never take heap ownership or free their arguments.
            let is_sysv_variadic_fmt =
                st.get_reg(Reg::Rdi).const_sym.is_some() && st.get_reg(Reg::Rax).int_val == Some(0);
            let is_fortify_copy = st.get_reg(Reg::Rdx).int_val == Some(-1);
            if !is_sysv_variadic_fmt && !is_fortify_copy {
                for arg_r in [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9] {
                    if let Some(aid) = st.get_reg(arg_r).ptr.alloc_id() {
                        ictx.meta.escaped_allocs.insert(aid);
                    }
                }
            }
            if emit {
                for arg_r in [Reg::Rdi, Reg::Rsi, Reg::Rdx] {
                    if matches!(st.get_reg(arg_r).ptr, PtrState::Freed(_)) {
                        findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UseAfterFree,
                            rule_tag: "asm_use_after_free".to_string(),
                            span: Span::new(0, 0),
                            line_override: Some(line),
                            message: format!(
                                "Layer A x86_64 ISA: freed pointer passed to `{raw_sym}`"
                            ),
                        });
                        break;
                    }
                }
            }
            let ext_multi_arg = !ictx.defined_fns.contains(raw_sym)
                && !is_sysv_variadic_fmt
                && !is_fortify_copy
                && st.regs.contains_key(&Reg::Rdi)
                && st.regs.contains_key(&Reg::Rsi);
            for &off in &st.addr_taken_slots {
                st.slots.insert(off, AsmVal::unknown());
            }
            clobber_caller_saved(st);
            if ext_multi_arg {
                let mut ret_v = AsmVal::unknown();
                ret_v.ptr = PtrState::MaybeNullExt;
                st.regs.insert(Reg::Rax, ret_v);
            }
        }
        AsmOp::Div if inst.ops.len() == 1 => {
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
        }
        AsmOp::LeaQ if inst.ops.len() == 2 => {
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
        }
        AsmOp::Xor if inst.ops.len() == 2 => {
            if let (Some(r1), Some(r2)) = (Reg::parse(inst.ops[0]), Reg::parse(inst.ops[1])) {
                if r1 == r2 {
                    st.regs.insert(r2, AsmVal::exact_int(0));
                } else {
                    st.regs.insert(r2, AsmVal::unknown());
                }
            }
        }
        AsmOp::Cmp if inst.ops.len() == 2 => {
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
        }
        AsmOp::Test if inst.ops.len() == 2 => {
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
        }
        AsmOp::Add | AsmOp::Sub if inst.ops.len() == 2 => {
            let src_v = eval_asm_operand(inst.ops[0], st);
            if let Some(dst_r) = Reg::parse(inst.ops[1]) {
                let cur = st.get_reg(dst_r);
                let next_int = match (cur.int_val, src_v.int_val) {
                    (Some(a), Some(b)) => {
                        let res = if op == AsmOp::Add {
                            a.saturating_add(b)
                        } else {
                            a.saturating_sub(b)
                        };
                        if emit
                            && Reg::is_32bit_tok(inst.ops[1])
                            && (res > i32::MAX as i128 || res < i32::MIN as i128)
                        {
                            findings.push(RawFinding {
                                layer: AnalysisLayer::CoreDualWpds,
                                violation: ViolationKind::SignedIntOverflow,
                                rule_tag: "asm_signed_int_overflow".to_string(),
                                span: Span::new(0, 0),
                                line_override: Some(line),
                                message: format!(
                                    "Layer A x86_64 ISA: 32-bit integer arithmetic overflows i32 range ({res})"
                                ),
                            });
                        }
                        Some(res)
                    }
                    _ => None,
                };
                let (next_ptr, next_off_nz) =
                    if matches!(cur.ptr, PtrState::LiveHeap(_) | PtrState::MaybeNullHeap(_)) {
                        let delta_nz = src_v.int_val.is_none_or(|v| v != 0);
                        (cur.ptr, cur.heap_offset_nonzero || delta_nz)
                    } else {
                        (PtrState::Unknown, false)
                    };
                st.regs.insert(
                    dst_r,
                    AsmVal {
                        ptr: next_ptr,
                        int_val: next_int,
                        loop_hi: None,
                        from_slot: None,
                        const_sym: None,
                        heap_offset_nonzero: next_off_nz,
                        loop_dup_free_aid: None,
                        is_orig_param0: false,
                    },
                );
            }
        }
        AsmOp::Mov | AsmOp::MovQ | AsmOp::MovL if inst.ops.len() == 2 => {
            let src = inst.ops[0];
            let dst = inst.ops[1];
            if emit {
                check_mem_deref(src, false, line, st, ictx.meta, findings);
                check_mem_deref(dst, true, line, st, ictx.meta, findings);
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
                if let Some(ref sym) = val.const_sym
                    && !sym.contains('+')
                    && let Some(&sz) = ictx.const_sizes.get(sym)
                    && sz >= 8
                {
                    st.stack_arrays.insert(off, sz);
                }
                if emit
                    && let Some(prev) = st.slots.get(&off)
                    && let PtrState::LiveHeap(old_aid) = prev.ptr
                    && val.ptr.alloc_id() != Some(old_aid)
                    && !ictx.meta.escaped_allocs.contains(&old_aid)
                    && !ictx.meta.freed_allocs.contains(&old_aid)
                    && !st
                        .slots
                        .iter()
                        .any(|(&k, ov)| k != off && ov.ptr.alloc_id() == Some(old_aid))
                    && !st
                        .regs
                        .values()
                        .any(|ov| ov.ptr.alloc_id() == Some(old_aid))
                    && ictx.meta.reported_leaks.insert(old_aid)
                {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::MemoryLeak,
                        rule_tag: "asm_heap_leak_overwrite".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message: format!(
                            "Layer A x86_64 ISA: overwriting live unfreed heap pointer in stack slot {off}(%rbp)"
                        ),
                    });
                }
                st.slots.insert(off, val);
                st.maybe_uninit_slots.remove(&off);
            } else if matches!(
                parse_mem_operand(dst),
                Some(MemOperand::RegDeref(_) | MemOperand::RipSym(_))
            ) && let Some(aid) = val.ptr.alloc_id()
            {
                ictx.meta.escaped_allocs.insert(aid);
            }
        }
        _ => {}
    }
}

fn check_mem_deref(
    operand: &str,
    is_write: bool,
    line: u32,
    st: &FrameState,
    meta: &FnAsmMeta,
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
                PtrState::MaybeNullHeap(_) => {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::NullDeref,
                        rule_tag: "asm_unchecked_alloc_deref".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message:
                            "Layer A x86_64 ISA: memory dereference of unchecked allocator return pointer"
                                .to_string(),
                    });
                }
                PtrState::MaybeNullExt => {
                    findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::NullDeref,
                        rule_tag: "asm_unchecked_ext_ptr_deref".to_string(),
                        span: Span::new(0, 0),
                        line_override: Some(line),
                        message:
                            "Layer A x86_64 ISA: memory dereference of unchecked external call return pointer"
                                .to_string(),
                    });
                }
                _ => {}
            }
        }
        Some(MemOperand::RbpSlot(off)) if !is_write && off < 0 => {
            let covered_by_addr = meta.addr_taken_slots.iter().any(|&a| a <= off);
            let covered_by_indexed = meta.indexed_written_bases.iter().any(|&b| b <= off);
            let covered_by_prev_write = meta
                .written_ranges
                .iter()
                .any(|&(lo, hi)| off >= lo && off < hi);
            let never_written = !covered_by_prev_write
                && !covered_by_addr
                && !covered_by_indexed
                && !st.stack_arrays.contains_key(&off);
            let cond_uninit = st.maybe_uninit_slots.contains(&off)
                && !covered_by_addr
                && !covered_by_indexed
                && !st.stack_arrays.contains_key(&off);
            if never_written || cond_uninit {
                findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UninitRead,
                    rule_tag: "asm_uninit_stack_read".to_string(),
                    span: Span::new(0, 0),
                    line_override: Some(line),
                    message: format!(
                        "Layer A x86_64 ISA: read from uninitialized stack frame slot {off}(%rbp)"
                    ),
                });
            }
        }
        Some(MemOperand::RbpIndexed {
            base_off,
            idx_reg,
            scale,
        }) => {
            if !is_write
                && base_off < 0
                && !meta.written_slots.contains(&base_off)
                && !meta.indexed_written_bases.iter().any(|&b| b <= base_off)
                && !meta.addr_taken_slots.iter().any(|&a| a <= base_off)
                && !st.stack_arrays.contains_key(&base_off)
            {
                findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UninitRead,
                    rule_tag: "asm_uninit_stack_read".to_string(),
                    span: Span::new(0, 0),
                    line_override: Some(line),
                    message: format!(
                        "Layer A x86_64 ISA: indexed read from uninitialized stack frame array at {base_off}(%rbp)"
                    ),
                });
            }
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
    if let Some(MemOperand::RbpIndexed {
        base_off,
        idx_reg,
        scale,
    }) = parse_mem_operand(operand)
    {
        let iv = st.get_reg(idx_reg);
        if let Some(exact) = iv.int_val
            && let Some(off) = i64::try_from(exact.saturating_mul(scale)).ok()
        {
            return st.get_slot(base_off.saturating_add(off));
        }
        if let Some(hi) = iv.loop_hi
            && (1..=8).contains(&hi)
        {
            let mut seen_aids: BTreeSet<u32> = BTreeSet::new();
            let mut dup_aid: Option<u32> = None;
            for k in 0..=hi {
                if let Ok(off) = i64::try_from(k.saturating_mul(scale))
                    && let PtrState::LiveHeap(aid) | PtrState::MaybeNullHeap(aid) =
                        st.get_slot(base_off.saturating_add(off)).ptr
                    && !seen_aids.insert(aid)
                {
                    dup_aid = Some(aid);
                    break;
                }
            }
            if let Some(aid) = dup_aid {
                let mut av = AsmVal::unknown();
                av.loop_dup_free_aid = Some(aid);
                return av;
            }
            if seen_aids.len() == 1
                && let Some(&sole_aid) = seen_aids.iter().next()
            {
                let mut av = AsmVal::unknown();
                av.ptr = PtrState::LiveHeap(sole_aid);
                return av;
            }
        }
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

    if parts.len() == 1 && is_gas_rip(parts[0]) {
        return Some(MemOperand::RipSym(disp_s.to_string()));
    }
    if parts.len() == 1 && is_gas_rbp(parts[0]) {
        let off = if disp_s.is_empty() {
            0
        } else {
            disp_s.parse::<i64>().ok()?
        };
        return Some(MemOperand::RbpSlot(off));
    }
    if parts.len() >= 2 && is_gas_rbp(parts[0]) {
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

fn is_cond_branch_op(op: AsmOp) -> bool {
    matches!(
        op,
        AsmOp::Je
            | AsmOp::Jne
            | AsmOp::Jg
            | AsmOp::Jge
            | AsmOp::Jl
            | AsmOp::Jle
            | AsmOp::Ja
            | AsmOp::Jae
            | AsmOp::Jb
            | AsmOp::Jbe
    )
}

fn is_branch_op(op: AsmOp) -> bool {
    op == AsmOp::Jmp || is_cond_branch_op(op)
}
