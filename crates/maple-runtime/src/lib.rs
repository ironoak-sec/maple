//! Safe Rust host bindings for Maple's hand-written AArch64 NEON (`asm/aarch64.S`)
//! and x86_64 SSE2 (`asm/x86_64.S`) assembly SAST runtime.
//!
//! This crate is the ONLY crate in the Maple workspace permitted to contain `unsafe`,
//! strictly scoped to the five audited `extern "C"` assembly entrypoints.

use core::mem::{align_of, offset_of, size_of};
use core::ptr;

pub use maple_abi::*;

// -----------------------------------------------------------------------------
// Compile-time C-ABI layout parity assertions (synchronized with include/maple.h
// and asm/{aarch64,x86_64}.S)
// -----------------------------------------------------------------------------

const _: () = {
    // MapleCharSet128
    assert!(size_of::<MapleCharSet128>() == 16);
    assert!(align_of::<MapleCharSet128>() == 16);
    assert!(offset_of!(MapleCharSet128, lo) == 0);
    assert!(offset_of!(MapleCharSet128, hi) == 8);

    // MapleSlot
    assert!(size_of::<MapleSlot>() == 32);
    assert!(align_of::<MapleSlot>() == 16);
    assert!(offset_of!(MapleSlot, taint) == 0);
    assert!(offset_of!(MapleSlot, val) == 8);
    assert!(offset_of!(MapleSlot, charset) == 16);

    // MapleInst
    assert!(size_of::<MapleInst>() == 16);
    assert!(align_of::<MapleInst>() == 8);
    assert!(offset_of!(MapleInst, op) == 0);
    assert!(offset_of!(MapleInst, aux) == 1);
    assert!(offset_of!(MapleInst, dst) == 2);
    assert!(offset_of!(MapleInst, src1) == 4);
    assert!(offset_of!(MapleInst, src2) == 6);
    assert!(offset_of!(MapleInst, imm) == 8);

    // MapleBlock
    assert!(size_of::<MapleBlock>() == 16);
    assert!(align_of::<MapleBlock>() == 4);
    assert!(offset_of!(MapleBlock, inst_start) == 0);
    assert!(offset_of!(MapleBlock, inst_len) == 4);
    assert!(offset_of!(MapleBlock, succ_true) == 8);
    assert!(offset_of!(MapleBlock, succ_false) == 12);

    // MapleKeyEntry
    assert!(size_of::<MapleKeyEntry>() == 40);
    assert!(align_of::<MapleKeyEntry>() == 8);
    assert!(offset_of!(MapleKeyEntry, obj_id) == 0);
    assert!(offset_of!(MapleKeyEntry, occupied) == 4);
    assert!(offset_of!(MapleKeyEntry, key_hash) == 8);
    assert!(offset_of!(MapleKeyEntry, taint) == 16);
    assert!(offset_of!(MapleKeyEntry, charset_lo) == 24);
    assert!(offset_of!(MapleKeyEntry, charset_hi) == 32);

    // MapleHit
    assert!(size_of::<MapleHit>() == 48);
    assert!(align_of::<MapleHit>() == 8);
    assert!(offset_of!(MapleHit, rule_id) == 0);
    assert!(offset_of!(MapleHit, inst_idx) == 4);
    assert!(offset_of!(MapleHit, var_id) == 8);
    assert!(offset_of!(MapleHit, origin_inst) == 12);
    assert!(offset_of!(MapleHit, taint_mask) == 16);
    assert!(offset_of!(MapleHit, sink_mask) == 24);
    assert!(offset_of!(MapleHit, charset_lo) == 32);
    assert!(offset_of!(MapleHit, charset_hi) == 40);

    // MapleFuncSummary
    assert!(size_of::<MapleFuncSummary>() == 384);
    assert!(align_of::<MapleFuncSummary>() == 16);
    assert!(offset_of!(MapleFuncSummary, param_to_ret) == 0);
    assert!(offset_of!(MapleFuncSummary, param_to_sink) == 64);
    assert!(offset_of!(MapleFuncSummary, sink_rule_id) == 128);
    assert!(offset_of!(MapleFuncSummary, ret_sources) == 160);
    assert!(offset_of!(MapleFuncSummary, guard_clear_mask) == 168);
    assert!(offset_of!(MapleFuncSummary, param_to_receiver) == 176);
    assert!(offset_of!(MapleFuncSummary, flags) == 184);
    assert!(offset_of!(MapleFuncSummary, num_params) == 188);
    assert!(offset_of!(MapleFuncSummary, param_charset_out) == 192);
    assert!(offset_of!(MapleFuncSummary, param_typestate_out) == 320);

    // MapleSummaryEdge
    assert!(size_of::<MapleSummaryEdge>() == 32);
    assert!(align_of::<MapleSummaryEdge>() == 8);
    assert!(offset_of!(MapleSummaryEdge, caller_idx) == 0);
    assert!(offset_of!(MapleSummaryEdge, callee_idx) == 4);
    assert!(offset_of!(MapleSummaryEdge, arg_param_map) == 8);
    assert!(offset_of!(MapleSummaryEdge, ret_reaches_caller_ret) == 16);
    assert!(offset_of!(MapleSummaryEdge, pad) == 20);
    assert!(offset_of!(MapleSummaryEdge, arg_sanitize_mask) == 24);

    // MapleSolveCtx
    assert!(size_of::<MapleSolveCtx>() == 144);
    assert!(align_of::<MapleSolveCtx>() == 8);
    assert!(offset_of!(MapleSolveCtx, abi_version) == 0);
    assert!(offset_of!(MapleSolveCtx, num_blocks) == 4);
    assert!(offset_of!(MapleSolveCtx, num_vars) == 8);
    assert!(offset_of!(MapleSolveCtx, num_insts) == 12);
    assert!(offset_of!(MapleSolveCtx, blocks) == 16);
    assert!(offset_of!(MapleSolveCtx, insts) == 24);
    assert!(offset_of!(MapleSolveCtx, summaries) == 32);
    assert!(offset_of!(MapleSolveCtx, num_summaries) == 40);
    assert!(offset_of!(MapleSolveCtx, max_iters) == 44);
    assert!(offset_of!(MapleSolveCtx, in_states) == 48);
    assert!(offset_of!(MapleSolveCtx, out_states) == 56);
    assert!(offset_of!(MapleSolveCtx, origins) == 64);
    assert!(offset_of!(MapleSolveCtx, block_reach) == 72);
    assert!(offset_of!(MapleSolveCtx, key_table) == 80);
    assert!(offset_of!(MapleSolveCtx, key_cap) == 88);
    assert!(offset_of!(MapleSolveCtx, hit_cap) == 92);
    assert!(offset_of!(MapleSolveCtx, hits) == 96);
    assert!(offset_of!(MapleSolveCtx, hit_count) == 104);
    assert!(offset_of!(MapleSolveCtx, iters_run) == 108);
    assert!(offset_of!(MapleSolveCtx, out_summary) == 112);
    assert!(offset_of!(MapleSolveCtx, charset_masks) == 120);
    assert!(offset_of!(MapleSolveCtx, num_charset_masks) == 128);
    assert!(offset_of!(MapleSolveCtx, pad_v2) == 132);
    assert!(offset_of!(MapleSolveCtx, reserved) == 136);

    // MapleMnetView
    assert!(size_of::<MapleMnetView>() == 48);
    assert!(align_of::<MapleMnetView>() == 8);
    assert!(offset_of!(MapleMnetView, w1) == 0);
    assert!(offset_of!(MapleMnetView, b1) == 8);
    assert!(offset_of!(MapleMnetView, w2) == 16);
    assert!(offset_of!(MapleMnetView, b2) == 24);
    assert!(offset_of!(MapleMnetView, input_dim) == 32);
    assert!(offset_of!(MapleMnetView, hidden_dim) == 36);
    assert!(offset_of!(MapleMnetView, num_classes) == 40);
    assert!(offset_of!(MapleMnetView, shift1) == 44);

    // MapleNeedle
    assert!(size_of::<MapleNeedle>() == 16);
    assert!(align_of::<MapleNeedle>() == 4);
    assert!(offset_of!(MapleNeedle, bytes) == 0);
    assert!(offset_of!(MapleNeedle, len) == 8);
    assert!(offset_of!(MapleNeedle, bit_index) == 9);
    assert!(offset_of!(MapleNeedle, flags) == 10);
    assert!(offset_of!(MapleNeedle, pad) == 12);
};

// -----------------------------------------------------------------------------
// Raw Assembly Runtime FFI Declarations
// -----------------------------------------------------------------------------

unsafe extern "C" {
    fn maple_index_lines(
        src: *const u8,
        len: usize,
        out_offsets: *mut u32,
        cap: usize,
        out_count: *mut usize,
    ) -> i32;

    fn maple_scan_bytes(
        src: *const u8,
        len: usize,
        needles: *const MapleNeedle,
        num_needles: usize,
        out_mask: *mut u64,
    ) -> i32;

    fn maple_compose_summaries(
        edges: *const MapleSummaryEdge,
        num_edges: u32,
        summaries: *mut MapleFuncSummary,
        num_funcs: u32,
    ) -> i32;

    fn maple_solve_cfg(ctx: *mut MapleSolveCtx) -> i32;

    fn maple_infer_int8(
        model: *const MapleMnetView,
        features: *const u16,
        num_feats: u32,
        out_logits: *mut i32,
    ) -> i32;
}

// -----------------------------------------------------------------------------
// Safe Host API
// -----------------------------------------------------------------------------

/// Indexes newline start offsets in `src` directly into caller-owned `buf` using
/// the vectorized AArch64 NEON / x86_64 SSE2 assembly kernel.
///
/// Always writes `0` (line 1 start offset) at index `0`, followed by `i + 1` for
/// each `\n` byte at index `i`. Returns the number of line offsets written, or
/// `Err(MAPLE_ERR_LINE_CAP)` if `buf` is too small.
pub fn index_lines_into(src: &[u8], buf: &mut [u32]) -> Result<usize, i32> {
    let mut count: usize = 0;
    let src_ptr = if src.is_empty() {
        ptr::null()
    } else {
        src.as_ptr()
    };
    let buf_ptr = if buf.is_empty() {
        ptr::null_mut()
    } else {
        buf.as_mut_ptr()
    };
    // SAFETY: `src_ptr` is valid for `src.len()` bytes (or null when len == 0);
    // `buf_ptr` is valid for `buf.len()` `u32` elements (or null when cap == 0);
    // `count` is a valid aligned `usize` out-pointer.
    let rc = unsafe { maple_index_lines(src_ptr, src.len(), buf_ptr, buf.len(), &mut count) };
    if rc == MAPLE_OK { Ok(count) } else { Err(rc) }
}

/// Indexes newline start offsets in `src` into `out`, automatically growing `out`
/// as needed and reusing its backing allocation across files.
pub fn index_lines(src: &[u8], out: &mut Vec<u32>) -> Result<(), i32> {
    let min_cap = (src.len() / 32).max(16);
    if out.len() < min_cap {
        out.resize(min_cap, 0);
    }
    loop {
        match index_lines_into(src, out.as_mut_slice()) {
            Ok(count) => {
                out.truncate(count);
                return Ok(());
            }
            Err(MAPLE_ERR_LINE_CAP) => {
                let next_cap = out.len().saturating_mul(2).min(src.len().saturating_add(1));
                if next_cap <= out.len() {
                    return Err(MAPLE_ERR_LINE_CAP);
                }
                out.resize(next_cap, 0);
            }
            Err(code) => return Err(code),
        }
    }
}

/// Scans `src` for up to 64 signature needles (`len in 1..=8`) using the vectorized
/// AArch64 NEON / x86_64 SSE2 first-byte prefilter, returning a 64-bit hit bitmask.
pub fn scan_bytes(src: &[u8], needles: &[MapleNeedle]) -> Result<u64, i32> {
    let mut mask: u64 = 0;
    let src_ptr = if src.is_empty() {
        ptr::null()
    } else {
        src.as_ptr()
    };
    let needles_ptr = if needles.is_empty() {
        ptr::null()
    } else {
        needles.as_ptr()
    };
    // SAFETY: `src_ptr` is valid for `src.len()` bytes; `needles_ptr` is valid for
    // `needles.len()` `MapleNeedle` structs; `mask` is a valid `u64` out-pointer.
    let rc = unsafe { maple_scan_bytes(src_ptr, src.len(), needles_ptr, needles.len(), &mut mask) };
    if rc == MAPLE_OK { Ok(mask) } else { Err(rc) }
}

/// Performs fixed-point Kleene bit-matrix composition across the inter-procedural
/// call graph `edges`, updating `summaries` in place.
pub fn compose_summaries(
    edges: &[MapleSummaryEdge],
    summaries: &mut [MapleFuncSummary],
) -> Result<(), i32> {
    let num_edges = u32::try_from(edges.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_funcs = u32::try_from(summaries.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let edges_ptr = if edges.is_empty() {
        ptr::null()
    } else {
        edges.as_ptr()
    };
    let sum_ptr = if summaries.is_empty() {
        ptr::null_mut()
    } else {
        summaries.as_mut_ptr()
    };
    // SAFETY: `edges_ptr` is valid for `num_edges` elements and `sum_ptr` is uniquely
    // borrowed for `num_funcs` elements.
    let rc = unsafe { maple_compose_summaries(edges_ptr, num_edges, sum_ptr, num_funcs) };
    if rc == MAPLE_OK { Ok(()) } else { Err(rc) }
}

/// Evaluates a quantized 2-layer INT8 sparse-feature MLP (`hidden_dim = 32`,
/// `num_classes = MAPLE_MNET_NUM_CLASSES = 24`) using Maple's hand-written
/// AArch64 NEON / x86_64 SSE2 assembly kernel (`maple_infer_int8`), returning
/// the 24 exact `i32` class logits.
pub fn infer_int8(
    w1: &[i8],
    b1: &[i32; MAPLE_MNET_HIDDEN_DIM as usize],
    w2: &[i8],
    b2: &[i32; MAPLE_MNET_NUM_CLASSES as usize],
    input_dim: u32,
    shift1: u32,
    features: &[u16],
) -> Result<[i32; MAPLE_MNET_NUM_CLASSES as usize], i32> {
    if input_dim == 0 || shift1 > 31 {
        return Err(MAPLE_ERR_BAD_CFG);
    }
    let expected_w1 = (input_dim as usize)
        .checked_mul(MAPLE_MNET_HIDDEN_DIM as usize)
        .ok_or(MAPLE_ERR_BAD_CFG)?;
    let expected_w2 = (MAPLE_MNET_NUM_CLASSES as usize) * (MAPLE_MNET_HIDDEN_DIM as usize);
    if w1.len() != expected_w1 || w2.len() != expected_w2 {
        return Err(MAPLE_ERR_BAD_CFG);
    }
    let num_feats = u32::try_from(features.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let features_ptr = if features.is_empty() {
        ptr::null()
    } else {
        features.as_ptr()
    };

    let model = MapleMnetView {
        w1: w1.as_ptr(),
        b1: b1.as_ptr(),
        w2: w2.as_ptr(),
        b2: b2.as_ptr(),
        input_dim,
        hidden_dim: MAPLE_MNET_HIDDEN_DIM,
        num_classes: MAPLE_MNET_NUM_CLASSES,
        shift1,
    };

    let mut out_logits = [0i32; MAPLE_MNET_NUM_CLASSES as usize];
    // SAFETY: `model` points to valid `w1` (`input_dim * 32` i8), `b1` (32 i32),
    // `w2` (`24 * 32` i8), and `b2` (24 i32); `features_ptr` is valid for `num_feats`
    // elements (or null when `num_feats == 0`); `out_logits` is valid for 24 i32 writes;
    // and `maple_infer_int8` strictly bounds-checks every feature index against `input_dim`.
    let rc = unsafe { maple_infer_int8(&model, features_ptr, num_feats, out_logits.as_mut_ptr()) };
    if rc == MAPLE_OK {
        Ok(out_logits)
    } else {
        Err(rc)
    }
}

/// Reusable per-worker zero-allocation arena backing `maple_solve_cfg`.
///
/// Instantiate one `SolverScratch` per worker thread and pass it to `solve_cfg`
/// across thousands of functions to avoid repeated heap allocations.
#[derive(Clone, Debug)]
pub struct SolverScratch {
    in_states: Vec<MapleSlot>,
    out_states: Vec<MapleSlot>,
    origins: Vec<u32>,
    block_reach: Vec<u8>,
    key_table: Vec<MapleKeyEntry>,
    hits: Vec<MapleHit>,
    last_blocks: usize,
    last_vars: usize,
    last_hit_count: usize,
}

impl Default for SolverScratch {
    fn default() -> Self {
        Self::new()
    }
}

impl SolverScratch {
    /// Creates a reusable scratch arena with sensible default capacities
    /// (`key_cap = 256`, `hit_cap = 1024`).
    pub fn new() -> Self {
        Self::with_capacities(0, 0, 0, 256, 1024)
    }

    /// Creates a reusable scratch arena pre-sized with explicit capacities.
    pub fn with_capacities(
        max_slots: usize,
        max_blocks: usize,
        max_vars: usize,
        key_cap: usize,
        hit_cap: usize,
    ) -> Self {
        Self {
            in_states: vec![MapleSlot::default(); max_slots],
            out_states: vec![MapleSlot::default(); max_slots],
            origins: vec![MAPLE_NO_ORIGIN; max_vars],
            block_reach: vec![0; max_blocks],
            key_table: vec![MapleKeyEntry::default(); key_cap],
            hits: vec![MapleHit::default(); hit_cap],
            last_blocks: 0,
            last_vars: 0,
            last_hit_count: 0,
        }
    }

    /// Ensures the arena buffers can hold a CFG with `num_blocks` blocks and
    /// `num_vars` variables without shrinking existing allocations.
    pub fn ensure_capacity(&mut self, num_blocks: usize, num_vars: usize) {
        let slots = num_blocks.saturating_mul(num_vars);
        if self.in_states.len() < slots {
            self.in_states.resize(slots, MapleSlot::default());
        }
        if self.out_states.len() < slots {
            self.out_states.resize(slots, MapleSlot::default());
        }
        if self.origins.len() < num_vars {
            self.origins.resize(num_vars, MAPLE_NO_ORIGIN);
        }
        if self.block_reach.len() < num_blocks {
            self.block_reach.resize(num_blocks, 0);
        }
    }

    /// Configures the key-sensitive map table capacity.
    pub fn set_key_cap(&mut self, key_cap: usize) {
        self.key_table.resize(key_cap, MapleKeyEntry::default());
    }

    /// Configures the hit buffer capacity and resets the last hit count.
    pub fn set_hit_cap(&mut self, hit_cap: usize) {
        self.hits.resize(hit_cap, MapleHit::default());
        self.last_hit_count = 0;
    }

    /// Returns the security hits emitted by the most recent `solve_cfg` call.
    pub fn hits(&self) -> &[MapleHit] {
        &self.hits[..self.last_hit_count]
    }

    /// Returns the converged entry states (`num_blocks * num_vars`) from the last solve.
    pub fn in_states(&self) -> &[MapleSlot] {
        &self.in_states[..self.last_blocks * self.last_vars]
    }

    /// Returns the converged exit states (`num_blocks * num_vars`) from the last solve.
    pub fn out_states(&self) -> &[MapleSlot] {
        &self.out_states[..self.last_blocks * self.last_vars]
    }

    /// Returns the per-variable source origin instruction indices from the last solve.
    pub fn origins(&self) -> &[u32] {
        &self.origins[..self.last_vars]
    }

    /// Returns the per-block reachability flags (`0` = unreachable, `1` = reachable).
    pub fn block_reach(&self) -> &[u8] {
        &self.block_reach[..self.last_blocks]
    }

    /// Returns the key-sensitive container slot table after the last solve.
    pub fn key_table(&self) -> &[MapleKeyEntry] {
        &self.key_table
    }

    /// Returns whether `block_idx` was reached during the most recent `solve_cfg` call.
    #[inline]
    pub fn block_is_reachable(&self, block_idx: usize) -> bool {
        block_idx < self.last_blocks && self.block_reach.get(block_idx).copied().unwrap_or(0) != 0
    }

    /// Returns the converged exit state for `(block_idx, var_id)` from the most recent
    /// `solve_cfg` call, or `None` if either index is out of bounds.
    #[inline]
    pub fn block_out_slot(&self, block_idx: usize, var_id: u16) -> Option<MapleSlot> {
        let var = var_id as usize;
        if block_idx >= self.last_blocks || var >= self.last_vars {
            return None;
        }
        let idx = block_idx.checked_mul(self.last_vars)?.checked_add(var)?;
        self.out_states.get(idx).copied()
    }

    /// Returns the recorded source origin instruction index for `var_id` from the most
    /// recent `solve_cfg` call, or `None` if `var_id` is out of bounds.
    #[inline]
    pub fn var_origin(&self, var_id: u16) -> Option<u32> {
        let var = var_id as usize;
        if var >= self.last_vars {
            return None;
        }
        self.origins.get(var).copied()
    }

    /// Joins (`taint |=`, `charset |=`, constant lattice join on `val`) the converged exit
    /// state of `var_id` across all reachable blocks from the most recent `solve_cfg` call,
    /// returning `None` if `var_id` is out of bounds.
    pub fn var_slot_joined_reachable(&self, var_id: u16) -> Option<MapleSlot> {
        let var = var_id as usize;
        if var >= self.last_vars {
            return None;
        }
        let mut joined = MapleSlot::default();
        for b in 0..self.last_blocks {
            if !self.block_is_reachable(b) {
                continue;
            }
            let Some(slot) = self.block_out_slot(b, var_id) else {
                continue;
            };
            joined.taint |= slot.taint;
            joined.charset = joined.charset.union(slot.charset);
            let old_tag = const_tag(joined.val);
            let new_tag = const_tag(slot.val);
            if old_tag == CONST_UNINIT {
                joined.val = slot.val;
            } else if new_tag != CONST_UNINIT && joined.val != slot.val {
                joined.val = CONST_TOP_VAL;
            }
        }
        Some(joined)
    }
}

/// Summary statistics returned by `solve_cfg`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SolveResult {
    pub iters_run: u32,
    pub hit_count: usize,
    pub reachable_blocks: usize,
}

/// Solves a function CFG using Maple's hand-written assembly 256-bit 3-plane
/// fixed-point solver (`maple_solve_cfg`), collecting security hits into `scratch`.
///
/// If `scratch` has `hit_cap == 0`, any firing sink returns `Err(MAPLE_ERR_HIT_CAP)`
/// rather than silently dropping hits; use [`solve_cfg_summary_only`] when only
/// extracting function summaries without hit collection.
///
/// For CFGs using ABI v2 `OP_CHARSET_*` opcodes, call [`solve_cfg_with_masks`].
///
/// On success, emitted hits are available via `scratch.hits()` and converged
/// states via `scratch.in_states()` / `scratch.out_states()` / `scratch.block_reach()`.
pub fn solve_cfg(
    blocks: &[MapleBlock],
    insts: &[MapleInst],
    num_vars: usize,
    summaries: &[MapleFuncSummary],
    max_iters: u32,
    scratch: &mut SolverScratch,
    out_summary: Option<&mut MapleFuncSummary>,
) -> Result<SolveResult, i32> {
    solve_cfg_with_masks(
        blocks,
        insts,
        num_vars,
        summaries,
        &[],
        max_iters,
        scratch,
        out_summary,
    )
}

/// Solves a function CFG with an explicit ABI v2 `charset_masks` table for
/// `OP_CHARSET_INTERSECT`, `OP_CHARSET_GUARD`, and `OP_CHARSET_SINK`.
#[allow(clippy::too_many_arguments)]
pub fn solve_cfg_with_masks(
    blocks: &[MapleBlock],
    insts: &[MapleInst],
    num_vars: usize,
    summaries: &[MapleFuncSummary],
    charset_masks: &[MapleCharSet128],
    max_iters: u32,
    scratch: &mut SolverScratch,
    out_summary: Option<&mut MapleFuncSummary>,
) -> Result<SolveResult, i32> {
    solve_cfg_inner(
        blocks,
        insts,
        num_vars,
        summaries,
        charset_masks,
        max_iters,
        scratch,
        out_summary,
        true,
    )
}

/// Solves a function CFG strictly for summary extraction (Pass 1) without
/// collecting hits (`hits = null`), so it never fails with `MAPLE_ERR_HIT_CAP`.
pub fn solve_cfg_summary_only(
    blocks: &[MapleBlock],
    insts: &[MapleInst],
    num_vars: usize,
    summaries: &[MapleFuncSummary],
    max_iters: u32,
    scratch: &mut SolverScratch,
    out_summary: Option<&mut MapleFuncSummary>,
) -> Result<SolveResult, i32> {
    solve_cfg_summary_only_with_masks(
        blocks,
        insts,
        num_vars,
        summaries,
        &[],
        max_iters,
        scratch,
        out_summary,
    )
}

/// Solves a function CFG strictly for summary extraction with an explicit ABI v2
/// `charset_masks` table (`hits = null`).
#[allow(clippy::too_many_arguments)]
pub fn solve_cfg_summary_only_with_masks(
    blocks: &[MapleBlock],
    insts: &[MapleInst],
    num_vars: usize,
    summaries: &[MapleFuncSummary],
    charset_masks: &[MapleCharSet128],
    max_iters: u32,
    scratch: &mut SolverScratch,
    out_summary: Option<&mut MapleFuncSummary>,
) -> Result<SolveResult, i32> {
    solve_cfg_inner(
        blocks,
        insts,
        num_vars,
        summaries,
        charset_masks,
        max_iters,
        scratch,
        out_summary,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_cfg_inner(
    blocks: &[MapleBlock],
    insts: &[MapleInst],
    num_vars: usize,
    summaries: &[MapleFuncSummary],
    charset_masks: &[MapleCharSet128],
    max_iters: u32,
    scratch: &mut SolverScratch,
    out_summary: Option<&mut MapleFuncSummary>,
    collect_hits: bool,
) -> Result<SolveResult, i32> {
    let num_blocks = u32::try_from(blocks.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_vars_u32 = u32::try_from(num_vars).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_insts = u32::try_from(insts.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_summaries = u32::try_from(summaries.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_charset_masks = u32::try_from(charset_masks.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let key_cap = u32::try_from(scratch.key_table.len()).map_err(|_| MAPLE_ERR_KEY_CAP)?;
    let hit_cap = if collect_hits {
        u32::try_from(scratch.hits.len()).map_err(|_| MAPLE_ERR_HIT_CAP)?
    } else {
        0
    };

    if num_blocks == 0 || num_vars_u32 == 0 {
        return Err(MAPLE_ERR_BAD_CFG);
    }

    scratch.ensure_capacity(blocks.len(), num_vars);
    scratch.last_blocks = 0;
    scratch.last_vars = 0;
    scratch.last_hit_count = 0;

    let hits_ptr = if !collect_hits {
        ptr::null_mut()
    } else if scratch.hits.is_empty() {
        // Non-null aligned sentinel with hit_cap == 0 ensures the kernel reports
        // MAPLE_ERR_HIT_CAP on any firing sink without ever dereferencing the pointer.
        ptr::NonNull::<MapleHit>::dangling().as_ptr()
    } else {
        scratch.hits.as_mut_ptr()
    };

    let mut ctx = MapleSolveCtx {
        abi_version: MAPLE_ABI_VERSION,
        num_blocks,
        num_vars: num_vars_u32,
        num_insts,
        blocks: blocks.as_ptr(),
        insts: if insts.is_empty() {
            ptr::null()
        } else {
            insts.as_ptr()
        },
        summaries: if summaries.is_empty() {
            ptr::null()
        } else {
            summaries.as_ptr()
        },
        num_summaries,
        max_iters,
        in_states: scratch.in_states.as_mut_ptr(),
        out_states: scratch.out_states.as_mut_ptr(),
        origins: scratch.origins.as_mut_ptr(),
        block_reach: scratch.block_reach.as_mut_ptr(),
        key_table: if scratch.key_table.is_empty() {
            ptr::null_mut()
        } else {
            scratch.key_table.as_mut_ptr()
        },
        key_cap,
        hit_cap,
        hits: hits_ptr,
        hit_count: 0,
        iters_run: 0,
        out_summary: match out_summary {
            Some(s) => s as *mut MapleFuncSummary,
            None => ptr::null_mut(),
        },
        charset_masks: if charset_masks.is_empty() {
            ptr::null()
        } else {
            charset_masks.as_ptr()
        },
        num_charset_masks,
        pad_v2: 0,
        reserved: 0,
    };

    // SAFETY: All pointers in `ctx` reference valid, non-aliasing slices sized at least
    // to their declared counts (`num_blocks * num_vars`, `num_vars`, `num_blocks`,
    // `key_cap`, `hit_cap`), and `maple_solve_cfg` strictly bounds-checks every access.
    let rc = unsafe { maple_solve_cfg(&mut ctx) };
    if rc != MAPLE_OK {
        return Err(rc);
    }

    let hit_count = ctx.hit_count as usize;
    scratch.last_blocks = blocks.len();
    scratch.last_vars = num_vars;
    scratch.last_hit_count = hit_count;
    let reachable_blocks = scratch.block_reach[..blocks.len()]
        .iter()
        .filter(|&&r| r != 0)
        .count();

    Ok(SolveResult {
        iters_run: ctx.iters_run,
        hit_count,
        reachable_blocks,
    })
}

// -----------------------------------------------------------------------------
// Differential Reference Oracle & Comprehensive Verification Suite (Test-Only)
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // Deterministic Xorshift64* PRNG (zero third-party dependencies).
    struct Rng(u64);

    impl Rng {
        fn new(seed: u64) -> Self {
            Self(if seed == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                seed
            })
        }

        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            self.0 = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }

        fn gen_range(&mut self, upper: usize) -> usize {
            (self.next_u64() as usize) % upper
        }

        fn gen_u32(&mut self, upper: u32) -> u32 {
            (self.next_u64() as u32) % upper
        }

        fn gen_bool(&mut self) -> bool {
            (self.next_u64() & 1) != 0
        }
    }

    // -------------------------------------------------------------------------
    // Pure-Rust Reference Oracles (Test-Only, Exact Spec Parity)
    // -------------------------------------------------------------------------

    fn oracle_index_lines(src: &[u8], cap: usize) -> Result<Vec<u32>, i32> {
        if cap < 1 {
            return Err(MAPLE_ERR_LINE_CAP);
        }
        let mut out = Vec::new();
        out.push(0);
        for (i, &b) in src.iter().enumerate() {
            if b == b'\n' {
                if out.len() >= cap {
                    return Err(MAPLE_ERR_LINE_CAP);
                }
                out.push((i + 1) as u32);
            }
        }
        Ok(out)
    }

    fn ascii_lower(b: u8) -> u8 {
        if b.is_ascii_uppercase() { b | 0x20 } else { b }
    }

    fn oracle_scan_bytes(src: &[u8], needles: &[MapleNeedle]) -> u64 {
        let mut mask = 0u64;
        for n in needles {
            let nlen = n.len as usize;
            if nlen == 0 || nlen > 8 || n.bit_index >= 64 || src.len() < nlen {
                continue;
            }
            let bit = 1u64 << n.bit_index;
            if (mask & bit) != 0 {
                continue;
            }
            let ci = (n.flags & NEEDLE_CASE_INSENSITIVE) != 0;
            let pat = &n.bytes[..nlen];
            let matched = src.windows(nlen).any(|w| {
                if ci {
                    w.iter()
                        .zip(pat.iter())
                        .all(|(&a, &b)| ascii_lower(a) == ascii_lower(b))
                } else {
                    w == pat
                }
            });
            if matched {
                mask |= bit;
            }
        }
        mask
    }

    fn oracle_compose_summaries(
        edges: &[MapleSummaryEdge],
        summaries: &mut [MapleFuncSummary],
    ) -> i32 {
        if edges.is_empty() {
            return MAPLE_OK;
        }
        let num_funcs = summaries.len();
        let max_iters = (num_funcs * 4).max(32);
        for _ in 0..max_iters {
            let mut changed = false;
            for e in edges {
                let caller_idx = e.caller_idx as usize;
                let callee_idx = e.callee_idx as usize;
                if caller_idx >= num_funcs || callee_idx >= num_funcs {
                    return MAPLE_ERR_BAD_CFG;
                }
                let san = !e.arg_sanitize_mask;
                if e.ret_reaches_caller_ret != 0 {
                    let add = summaries[callee_idx].ret_sources & san;
                    let old = summaries[caller_idx].ret_sources;
                    if (old | add) != old {
                        summaries[caller_idx].ret_sources = old | add;
                        changed = true;
                    }
                }
                for j in 0..MAPLE_MAX_PARAMS {
                    let p = e.arg_param_map[j] as usize;
                    if p < MAPLE_MAX_PARAMS {
                        if e.ret_reaches_caller_ret != 0 {
                            let add = summaries[callee_idx].param_to_ret[j] & san;
                            let old = summaries[caller_idx].param_to_ret[p];
                            if (old | add) != old {
                                summaries[caller_idx].param_to_ret[p] = old | add;
                                changed = true;
                            }
                            let callee_cs = summaries[callee_idx].param_charset_out[j];
                            let caller_cs = summaries[caller_idx].param_charset_out[p];
                            let new_cs = caller_cs.union(callee_cs);
                            if new_cs != caller_cs {
                                summaries[caller_idx].param_charset_out[p] = new_cs;
                                changed = true;
                            }
                        }
                        let prop_sink = summaries[callee_idx].param_to_sink[j] & san;
                        if prop_sink != 0 {
                            let old = summaries[caller_idx].param_to_sink[p];
                            if (old & prop_sink) != prop_sink {
                                summaries[caller_idx].param_to_sink[p] = old | prop_sink;
                                if summaries[caller_idx].sink_rule_id[p] == 0 {
                                    summaries[caller_idx].sink_rule_id[p] =
                                        summaries[callee_idx].sink_rule_id[j];
                                }
                                changed = true;
                            }
                        }
                        let mut ts_add = summaries[callee_idx].param_typestate_out[j];
                        if (e.pad & EDGE_FLAG_CONDITIONAL_CALL) != 0 {
                            ts_add &= !TS_FREED;
                        }
                        if ts_add != 0 {
                            let old = summaries[caller_idx].param_typestate_out[p];
                            if (old | ts_add) != old {
                                summaries[caller_idx].param_typestate_out[p] = old | ts_add;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        MAPLE_OK
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct OracleSolveState {
        rc: i32,
        iters_run: u32,
        hits: Vec<MapleHit>,
        in_states: Vec<MapleSlot>,
        out_states: Vec<MapleSlot>,
        origins: Vec<u32>,
        block_reach: Vec<u8>,
        key_table: Vec<MapleKeyEntry>,
        out_summary: MapleFuncSummary,
    }

    #[allow(clippy::too_many_arguments)]
    fn oracle_solve_cfg(
        blocks: &[MapleBlock],
        insts: &[MapleInst],
        num_vars: usize,
        summaries: &[MapleFuncSummary],
        charset_masks: &[MapleCharSet128],
        max_iters_in: u32,
        key_cap: usize,
        hit_cap: usize,
        init_summary: MapleFuncSummary,
        use_out_summary: bool,
    ) -> OracleSolveState {
        let num_blocks = blocks.len();
        let mut st = OracleSolveState {
            rc: MAPLE_OK,
            iters_run: 0,
            hits: Vec::new(),
            in_states: vec![MapleSlot::default(); num_blocks * num_vars],
            out_states: vec![MapleSlot::default(); num_blocks * num_vars],
            origins: vec![MAPLE_NO_ORIGIN; num_vars],
            block_reach: vec![0; num_blocks],
            key_table: vec![MapleKeyEntry::default(); key_cap],
            out_summary: init_summary,
        };
        if num_blocks == 0 || num_vars == 0 {
            st.rc = MAPLE_ERR_BAD_CFG;
            return st;
        }
        for b in blocks {
            if (b.inst_start as u64) + (b.inst_len as u64) > (insts.len() as u64) {
                st.rc = MAPLE_ERR_BAD_CFG;
                return st;
            }
            if b.succ_true != MAPLE_NO_BLOCK && (b.succ_true as usize) >= num_blocks {
                st.rc = MAPLE_ERR_BAD_CFG;
                return st;
            }
            if b.succ_false != MAPLE_NO_BLOCK && (b.succ_false as usize) >= num_blocks {
                st.rc = MAPLE_ERR_BAD_CFG;
                return st;
            }
        }

        if use_out_summary {
            st.out_summary.param_typestate_out = [0; MAPLE_MAX_PARAMS];
        }
        st.block_reach[0] = 1;
        let max_iters = if max_iters_in == 0 {
            (num_blocks * 8).max(32) as u64
        } else {
            max_iters_in as u64
        };

        let exec_block = |b_idx: usize,
                          final_pass: bool,
                          st: &mut OracleSolveState|
         -> Result<(u32, bool), i32> {
            let base = b_idx * num_vars;
            for v in 0..num_vars {
                st.out_states[base + v] = st.in_states[base + v];
            }
            let mut arg_slots = [MapleSlot::default(); MAPLE_MAX_PARAMS];
            let mut arg_origins = [MAPLE_NO_ORIGIN; MAPLE_MAX_PARAMS];
            let mut arg_vars = [u32::MAX; MAPLE_MAX_PARAMS];
            let mut branch_mode: u32 = 3;
            let mut key_changed = false;

            let blk = blocks[b_idx];
            let start = blk.inst_start as usize;
            let end = start + blk.inst_len as usize;
            for (inst_idx, inst) in insts.iter().enumerate().take(end).skip(start) {
                let dst = inst.dst as usize;
                let src1 = inst.src1 as usize;
                let src2 = inst.src2 as usize;
                match inst.op {
                    OP_NOP => {}
                    OP_SOURCE => {
                        if dst >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        st.out_states[base + dst].taint |= inst.imm;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        if (inst.imm & (ALL_SOURCE_BITS | ALL_INJECTION_HAZ)) != 0 {
                            st.out_states[base + dst].charset = MapleCharSet128::ALL;
                        }
                        if st.origins[dst] == MAPLE_NO_ORIGIN {
                            st.origins[dst] = inst_idx as u32;
                        }
                    }
                    OP_COPY => {
                        if dst >= num_vars || src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        st.out_states[base + dst] = st.out_states[base + src1];
                        st.origins[dst] = st.origins[src1];
                    }
                    OP_MERGE => {
                        if dst >= num_vars || src1 >= num_vars || src2 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let t1 = st.out_states[base + src1].taint;
                        let t2 = st.out_states[base + src2].taint;
                        let c1 = st.out_states[base + src1].charset;
                        let c2 = st.out_states[base + src2].charset;
                        let o1 = st.origins[src1];
                        let o2 = st.origins[src2];
                        st.out_states[base + dst].taint = t1 | t2;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        st.out_states[base + dst].charset = c1.union(c2);
                        st.origins[dst] = if t1 != 0 { o1 } else { o2 };
                    }
                    OP_SANITIZE => {
                        if dst >= num_vars || src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let t = st.out_states[base + src1].taint & !inst.imm;
                        let cs = if (t & ALL_INJECTION_HAZ) == 0 {
                            MapleCharSet128::EMPTY
                        } else {
                            st.out_states[base + src1].charset
                        };
                        let o = st.origins[src1];
                        st.out_states[base + dst].taint = t;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        st.out_states[base + dst].charset = cs;
                        st.origins[dst] = if t != 0 { o } else { MAPLE_NO_ORIGIN };
                    }
                    OP_KILL => {
                        if dst >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        st.out_states[base + dst].taint = 0;
                        st.out_states[base + dst].val = inst.imm as i64;
                        st.out_states[base + dst].charset = MapleCharSet128::EMPTY;
                        st.origins[dst] = MAPLE_NO_ORIGIN;
                    }
                    OP_CONST_BINOP => {
                        if dst >= num_vars || src1 >= num_vars || src2 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let s1 = st.out_states[base + src1];
                        let s2 = st.out_states[base + src2];
                        let o1 = st.origins[src1];
                        let o2 = st.origins[src2];
                        st.out_states[base + dst].taint = s1.taint | s2.taint;
                        st.out_states[base + dst].charset = s1.charset.union(s2.charset);
                        st.origins[dst] = if s1.taint != 0 { o1 } else { o2 };
                        let tag1 = const_tag(s1.val);
                        let tag2 = const_tag(s2.val);
                        let new_val = if tag1 == CONST_INT && tag2 == CONST_INT {
                            let a = unpack_const_int(s1.val);
                            let b = unpack_const_int(s2.val);
                            match inst.aux {
                                BIN_ADD => pack_const_int(a.wrapping_add(b)),
                                BIN_SUB => pack_const_int(a.wrapping_sub(b)),
                                BIN_MUL => pack_const_int(a.wrapping_mul(b)),
                                BIN_DIV => {
                                    if b == 0 {
                                        CONST_TOP_VAL
                                    } else {
                                        pack_const_int(a / b)
                                    }
                                }
                                BIN_MOD => {
                                    if b == 0 {
                                        CONST_TOP_VAL
                                    } else {
                                        pack_const_int(a % b)
                                    }
                                }
                                BIN_EQ => pack_const_int(i64::from(a == b)),
                                BIN_NE => pack_const_int(i64::from(a != b)),
                                BIN_LT => pack_const_int(i64::from(a < b)),
                                BIN_LE => pack_const_int(i64::from(a <= b)),
                                BIN_GT => pack_const_int(i64::from(a > b)),
                                BIN_GE => pack_const_int(i64::from(a >= b)),
                                BIN_AND => pack_const_int(a & b),
                                BIN_OR => pack_const_int(a | b),
                                BIN_XOR => pack_const_int(a ^ b),
                                _ => CONST_TOP_VAL,
                            }
                        } else if tag1 == CONST_STR && tag2 == CONST_STR {
                            let h1 = unpack_const_u56(s1.val);
                            let h2 = unpack_const_u56(s2.val);
                            match inst.aux {
                                BIN_EQ => pack_const_int(i64::from(h1 == h2)),
                                BIN_NE => pack_const_int(i64::from(h1 != h2)),
                                _ => CONST_TOP_VAL,
                            }
                        } else {
                            CONST_TOP_VAL
                        };
                        st.out_states[base + dst].val = new_val;
                    }
                    OP_BRANCH_CONST => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let v = st.out_states[base + src1].val;
                        if const_tag(v) == CONST_INT {
                            if unpack_const_int(v) != 0 {
                                branch_mode = 1;
                            } else {
                                branch_mode = 2;
                            }
                        } else {
                            branch_mode = 3;
                        }
                    }
                    OP_GUARD_SANITIZE => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        st.out_states[base + src1].taint &= !inst.imm;
                        if (st.out_states[base + src1].taint & ALL_INJECTION_HAZ) == 0 {
                            st.out_states[base + src1].charset = MapleCharSet128::EMPTY;
                        }
                    }
                    OP_STORE_KEY => {
                        if dst >= num_vars || src2 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let val_taint = st.out_states[base + src2].taint;
                        let val_cs = st.out_states[base + src2].charset;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        let key_hash = if inst.aux == 1 {
                            Some(inst.imm)
                        } else if inst.aux == 0 && src1 < num_vars {
                            let kv = st.out_states[base + src1].val;
                            let t = const_tag(kv);
                            if t == CONST_STR || t == CONST_INT {
                                Some(unpack_const_u56(kv))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let mut stored = false;
                        if let Some(kh) = key_hash
                            && !st.key_table.is_empty()
                        {
                            let cap = st.key_table.len() as u64;
                            let mut idx = (((dst as u64) ^ kh) % cap) as usize;
                            for _ in 0..st.key_table.len() {
                                let e = &mut st.key_table[idx];
                                if e.occupied == 0 {
                                    e.obj_id = dst as u32;
                                    e.occupied = 1;
                                    e.key_hash = kh;
                                    e.taint = val_taint;
                                    e.charset_lo = val_cs.lo;
                                    e.charset_hi = val_cs.hi;
                                    if (val_taint | val_cs.lo | val_cs.hi) != 0 {
                                        key_changed = true;
                                    }
                                    stored = true;
                                    break;
                                } else if e.obj_id == dst as u32 && e.key_hash == kh {
                                    let new_taint = e.taint | val_taint;
                                    let new_lo = e.charset_lo | val_cs.lo;
                                    let new_hi = e.charset_hi | val_cs.hi;
                                    if new_taint != e.taint
                                        || new_lo != e.charset_lo
                                        || new_hi != e.charset_hi
                                    {
                                        e.taint = new_taint;
                                        e.charset_lo = new_lo;
                                        e.charset_hi = new_hi;
                                        key_changed = true;
                                    }
                                    stored = true;
                                    break;
                                }
                                idx += 1;
                                if idx >= st.key_table.len() {
                                    idx = 0;
                                }
                            }
                        }
                        if !stored {
                            st.out_states[base + dst].taint |= val_taint;
                            st.out_states[base + dst].charset =
                                st.out_states[base + dst].charset.union(val_cs);
                        }
                    }
                    OP_LOAD_KEY => {
                        if dst >= num_vars || src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        let key_hash = if inst.aux == 1 {
                            Some(inst.imm)
                        } else if inst.aux == 0 && src2 < num_vars {
                            let kv = st.out_states[base + src2].val;
                            let t = const_tag(kv);
                            if t == CONST_STR || t == CONST_INT {
                                Some(unpack_const_u56(kv))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let mut found = None;
                        if let Some(kh) = key_hash
                            && !st.key_table.is_empty()
                        {
                            let cap = st.key_table.len() as u64;
                            let mut idx = (((src1 as u64) ^ kh) % cap) as usize;
                            for _ in 0..st.key_table.len() {
                                let e = &st.key_table[idx];
                                if e.occupied == 0 {
                                    break;
                                }
                                if e.obj_id == src1 as u32 && e.key_hash == kh {
                                    found = Some((
                                        e.taint,
                                        MapleCharSet128 {
                                            lo: e.charset_lo,
                                            hi: e.charset_hi,
                                        },
                                    ));
                                    break;
                                }
                                idx += 1;
                                if idx >= st.key_table.len() {
                                    idx = 0;
                                }
                            }
                        }
                        let (loaded_taint, loaded_cs) = found.unwrap_or((
                            st.out_states[base + src1].taint,
                            st.out_states[base + src1].charset,
                        ));
                        st.out_states[base + dst].taint = loaded_taint;
                        st.out_states[base + dst].charset = loaded_cs;
                        st.origins[dst] = if loaded_taint != 0 {
                            let obj_orig = st.origins[src1];
                            if obj_orig != MAPLE_NO_ORIGIN {
                                obj_orig
                            } else {
                                inst_idx as u32
                            }
                        } else {
                            MAPLE_NO_ORIGIN
                        };
                    }
                    OP_SINK => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if final_pass {
                            let cur_taint = st.out_states[base + src1].taint;
                            let cur_cs = st.out_states[base + src1].charset;
                            let hit_bits = cur_taint & inst.imm;
                            if hit_bits != 0 {
                                if use_out_summary {
                                    let pbits = cur_taint >> PARAM_TAG_SHIFT;
                                    for p in 0..MAPLE_MAX_PARAMS {
                                        if (pbits & (1u64 << p)) != 0 {
                                            st.out_summary.param_to_sink[p] |= hit_bits;
                                            if st.out_summary.sink_rule_id[p] == 0 {
                                                st.out_summary.sink_rule_id[p] = dst as u32;
                                            }
                                        }
                                    }
                                }
                                if hit_cap > 0 {
                                    if st.hits.len() >= hit_cap {
                                        return Err(MAPLE_ERR_HIT_CAP);
                                    }
                                    st.hits.push(MapleHit {
                                        rule_id: dst as u32,
                                        inst_idx: inst_idx as u32,
                                        var_id: src1 as u32,
                                        origin_inst: st.origins[src1],
                                        taint_mask: cur_taint,
                                        sink_mask: inst.imm,
                                        charset_lo: cur_cs.lo,
                                        charset_hi: cur_cs.hi,
                                    });
                                }
                            }
                        }
                    }
                    OP_ARG => {
                        let slot = inst.aux as usize;
                        if slot < MAPLE_MAX_PARAMS && src1 < num_vars {
                            arg_slots[slot] = st.out_states[base + src1];
                            arg_origins[slot] = st.origins[src1];
                            arg_vars[slot] = src1 as u32;
                        }
                    }
                    OP_CALL_SUMMARY => {
                        let sid = inst.imm as u32 as usize;
                        if sid < summaries.len() {
                            let s = &summaries[sid];
                            if final_pass {
                                for p in 0..MAPLE_MAX_PARAMS {
                                    let at = arg_slots[p].taint;
                                    let acs = arg_slots[p].charset;
                                    let sm = s.param_to_sink[p];
                                    let hit_bits = at & sm;
                                    if hit_bits != 0 {
                                        if use_out_summary {
                                            let pbits = at >> PARAM_TAG_SHIFT;
                                            for q in 0..MAPLE_MAX_PARAMS {
                                                if (pbits & (1u64 << q)) != 0 {
                                                    st.out_summary.param_to_sink[q] |= hit_bits;
                                                    if st.out_summary.sink_rule_id[q] == 0 {
                                                        st.out_summary.sink_rule_id[q] =
                                                            s.sink_rule_id[p];
                                                    }
                                                }
                                            }
                                        }
                                        if hit_cap > 0 {
                                            if st.hits.len() >= hit_cap {
                                                return Err(MAPLE_ERR_HIT_CAP);
                                            }
                                            st.hits.push(MapleHit {
                                                rule_id: s.sink_rule_id[p],
                                                inst_idx: inst_idx as u32,
                                                var_id: p as u32,
                                                origin_inst: arg_origins[p],
                                                taint_mask: at,
                                                sink_mask: sm,
                                                charset_lo: acs.lo,
                                                charset_hi: acs.hi,
                                            });
                                        }
                                    }
                                }
                            }

                            let mut ret_taint = s.ret_sources;
                            let mut ret_orig = if ret_taint != 0 {
                                inst_idx as u32
                            } else {
                                MAPLE_NO_ORIGIN
                            };
                            let mut ret_charset = if s.ret_sources != 0 {
                                MapleCharSet128::ALL
                            } else {
                                MapleCharSet128::EMPTY
                            };
                            for p in 0..MAPLE_MAX_PARAMS {
                                let at = arg_slots[p].taint;
                                let contrib = at & s.param_to_ret[p];
                                if contrib != 0 {
                                    ret_taint |=
                                        contrib | (at & (PARAM_TAG_MASK | ALL_SOURCE_BITS));
                                    if ret_orig == MAPLE_NO_ORIGIN {
                                        ret_orig = arg_origins[p];
                                    }
                                    let mask = s.param_charset_out[p];
                                    if !mask.is_empty() {
                                        ret_charset =
                                            ret_charset.union(arg_slots[p].charset.intersect(mask));
                                    } else {
                                        ret_charset = ret_charset.union(arg_slots[p].charset);
                                    }
                                }
                            }
                            if dst < num_vars {
                                st.out_states[base + dst].taint = ret_taint;
                                st.out_states[base + dst].val = CONST_TOP_VAL;
                                st.out_states[base + dst].charset = ret_charset;
                                st.origins[dst] = ret_orig;
                            }
                            if s.param_to_receiver != 0 && src1 < num_vars {
                                for slot in &arg_slots {
                                    let rcontrib = slot.taint & s.param_to_receiver;
                                    if rcontrib != 0 {
                                        st.out_states[base + src1].taint |= rcontrib
                                            | (slot.taint & (PARAM_TAG_MASK | ALL_SOURCE_BITS));
                                    }
                                }
                            }
                            for (p, &arg_var_u32) in arg_vars.iter().enumerate() {
                                let arg_var = arg_var_u32 as usize;
                                if arg_var < num_vars {
                                    let ts_out = s.param_typestate_out[p];
                                    if ts_out != 0 {
                                        st.out_states[base + arg_var].taint |= ts_out;
                                        if st.origins[arg_var] == MAPLE_NO_ORIGIN {
                                            st.origins[arg_var] = inst_idx as u32;
                                        }
                                        if final_pass && use_out_summary {
                                            let ts_bits = ts_out & (ALL_TYPESTATE_BITS & !TS_FREED);
                                            if ts_bits != 0 {
                                                let pbits = st.out_states[base + arg_var].taint
                                                    >> PARAM_TAG_SHIFT;
                                                for cp in 0..MAPLE_MAX_PARAMS {
                                                    if (pbits & (1u64 << cp)) != 0 {
                                                        st.out_summary.param_typestate_out[cp] |=
                                                            ts_bits;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        } else if dst < num_vars {
                            st.out_states[base + dst].val = CONST_TOP_VAL;
                        }
                        arg_slots = [MapleSlot::default(); MAPLE_MAX_PARAMS];
                        arg_origins = [MAPLE_NO_ORIGIN; MAPLE_MAX_PARAMS];
                        arg_vars = [u32::MAX; MAPLE_MAX_PARAMS];
                    }
                    OP_RETURN => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if final_pass && use_out_summary {
                            let t = st.out_states[base + src1].taint;
                            let cs = st.out_states[base + src1].charset;
                            let pbits = t >> PARAM_TAG_SHIFT;
                            let payload = t & !PARAM_TAG_MASK;
                            if pbits == 0 || (t & ALL_SOURCE_BITS) != 0 {
                                st.out_summary.ret_sources |= payload;
                            }
                            if pbits != 0 {
                                for p in 0..MAPLE_MAX_PARAMS {
                                    if (pbits & (1u64 << p)) != 0 {
                                        st.out_summary.param_to_ret[p] |= payload;
                                        st.out_summary.param_charset_out[p] =
                                            st.out_summary.param_charset_out[p].union(cs);
                                    }
                                }
                            }
                        }
                    }
                    OP_STORE_FIELD_SUMMARY => {
                        if src2 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if final_pass && use_out_summary {
                            st.out_summary.param_to_receiver |=
                                st.out_states[base + src2].taint & !PARAM_TAG_MASK;
                        }
                    }
                    OP_CHARSET_INTERSECT => {
                        if dst >= num_vars || src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if inst.imm >= charset_masks.len() as u64 {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let mask = charset_masks[inst.imm as usize];
                        let mut t = st.out_states[base + src1].taint;
                        let new_cs = st.out_states[base + src1].charset.intersect(mask);
                        let o = st.origins[src1];
                        if new_cs.is_empty() {
                            t &= !ALL_INJECTION_HAZ;
                        }
                        st.out_states[base + dst].taint = t;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        st.out_states[base + dst].charset = new_cs;
                        st.origins[dst] = if t != 0 { o } else { MAPLE_NO_ORIGIN };
                    }
                    OP_CHARSET_GUARD => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if inst.imm >= charset_masks.len() as u64 {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let mask = charset_masks[inst.imm as usize];
                        let cs1 = st.out_states[base + src1].charset.intersect(mask);
                        st.out_states[base + src1].charset = cs1;
                        if cs1.is_empty() {
                            st.out_states[base + src1].taint &= !ALL_INJECTION_HAZ;
                        }
                        if inst.aux == 1 && dst < num_vars {
                            let cs2 = st.out_states[base + dst].charset.intersect(mask);
                            st.out_states[base + dst].charset = cs2;
                            if cs2.is_empty() {
                                st.out_states[base + dst].taint &= !ALL_INJECTION_HAZ;
                            }
                        }
                    }
                    OP_CHARSET_SINK => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if inst.imm >= charset_masks.len() as u64 {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if final_pass {
                            let mask = charset_masks[inst.imm as usize];
                            let overlap = st.out_states[base + src1].charset.intersect(mask);
                            let overlap_or = overlap.lo | overlap.hi;
                            if overlap_or != 0 {
                                let cur_taint = st.out_states[base + src1].taint;
                                if use_out_summary {
                                    let pbits = cur_taint >> PARAM_TAG_SHIFT;
                                    if pbits != 0 {
                                        let haz = cur_taint & ALL_INJECTION_HAZ;
                                        let sink_bits =
                                            if haz != 0 { haz } else { ALL_INJECTION_HAZ };
                                        for p in 0..MAPLE_MAX_PARAMS {
                                            if (pbits & (1u64 << p)) != 0 {
                                                st.out_summary.param_to_sink[p] |= sink_bits;
                                                if st.out_summary.sink_rule_id[p] == 0 {
                                                    st.out_summary.sink_rule_id[p] = dst as u32;
                                                }
                                            }
                                        }
                                    }
                                }
                                if hit_cap > 0 {
                                    if st.hits.len() >= hit_cap {
                                        return Err(MAPLE_ERR_HIT_CAP);
                                    }
                                    st.hits.push(MapleHit {
                                        rule_id: dst as u32,
                                        inst_idx: inst_idx as u32,
                                        var_id: src1 as u32,
                                        origin_inst: st.origins[src1],
                                        taint_mask: cur_taint,
                                        sink_mask: overlap_or,
                                        charset_lo: overlap.lo,
                                        charset_hi: overlap.hi,
                                    });
                                }
                            }
                        }
                    }
                    OP_TYPESTATE => match inst.aux {
                        TS_OP_SET => {
                            if dst >= num_vars {
                                return Err(MAPLE_ERR_BAD_CFG);
                            }
                            st.out_states[base + dst].taint |= inst.imm;
                            if st.origins[dst] == MAPLE_NO_ORIGIN {
                                st.origins[dst] = inst_idx as u32;
                            }
                            if final_pass && use_out_summary {
                                let ts_bits = inst.imm & (ALL_TYPESTATE_BITS & !TS_FREED);
                                if ts_bits != 0 {
                                    let pbits = st.out_states[base + dst].taint >> PARAM_TAG_SHIFT;
                                    for p in 0..MAPLE_MAX_PARAMS {
                                        if (pbits & (1u64 << p)) != 0 {
                                            st.out_summary.param_typestate_out[p] |= ts_bits;
                                        }
                                    }
                                }
                            }
                        }
                        TS_OP_CLEAR => {
                            if dst >= num_vars {
                                return Err(MAPLE_ERR_BAD_CFG);
                            }
                            st.out_states[base + dst].taint &= !inst.imm;
                        }
                        TS_OP_CHECK => {
                            if src1 >= num_vars {
                                return Err(MAPLE_ERR_BAD_CFG);
                            }
                            if final_pass {
                                let cur_taint = st.out_states[base + src1].taint;
                                if (cur_taint & inst.imm) != 0 && hit_cap > 0 {
                                    if st.hits.len() >= hit_cap {
                                        return Err(MAPLE_ERR_HIT_CAP);
                                    }
                                    let cur_cs = st.out_states[base + src1].charset;
                                    st.hits.push(MapleHit {
                                        rule_id: dst as u32,
                                        inst_idx: inst_idx as u32,
                                        var_id: src1 as u32,
                                        origin_inst: st.origins[src1],
                                        taint_mask: cur_taint,
                                        sink_mask: inst.imm,
                                        charset_lo: cur_cs.lo,
                                        charset_hi: cur_cs.hi,
                                    });
                                }
                            }
                        }
                        _ => return Err(MAPLE_ERR_BAD_CFG),
                    },
                    OP_INT_CHECK => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        match inst.aux {
                            INT_CHECK_NONZERO | INT_CHECK_I32_RANGE => {}
                            INT_CHECK_IN_BOUNDS | INT_CHECK_SIZE_LE => {
                                if src2 >= num_vars {
                                    return Err(MAPLE_ERR_BAD_CFG);
                                }
                            }
                            _ => return Err(MAPLE_ERR_BAD_CFG),
                        }
                        if final_pass {
                            let s1 = st.out_states[base + src1];
                            let should_fire = match inst.aux {
                                INT_CHECK_NONZERO => {
                                    const_tag(s1.val) == CONST_INT && unpack_const_int(s1.val) == 0
                                }
                                INT_CHECK_I32_RANGE => {
                                    if const_tag(s1.val) == CONST_INT {
                                        let v1 = unpack_const_int(s1.val);
                                        (v1 as i32 as i64) != v1
                                    } else {
                                        false
                                    }
                                }
                                INT_CHECK_IN_BOUNDS | INT_CHECK_SIZE_LE => {
                                    let s2 = st.out_states[base + src2];
                                    if const_tag(s2.val) == CONST_INT {
                                        let cap = unpack_const_int(s2.val);
                                        if cap > 0 {
                                            if const_tag(s1.val) == CONST_INT {
                                                let v1 = unpack_const_int(s1.val);
                                                if inst.aux == INT_CHECK_IN_BOUNDS {
                                                    v1 < 0 || v1 >= cap
                                                } else {
                                                    v1 < 0 || v1 > cap
                                                }
                                            } else {
                                                (s1.taint & ALL_SOURCE_BITS) != 0
                                                    && (inst.imm == 0 || (s1.taint & inst.imm) != 0)
                                            }
                                        } else {
                                            false
                                        }
                                    } else {
                                        false
                                    }
                                }
                                _ => unreachable!(),
                            };
                            if should_fire && hit_cap > 0 {
                                if st.hits.len() >= hit_cap {
                                    return Err(MAPLE_ERR_HIT_CAP);
                                }
                                st.hits.push(MapleHit {
                                    rule_id: dst as u32,
                                    inst_idx: inst_idx as u32,
                                    var_id: src1 as u32,
                                    origin_inst: st.origins[src1],
                                    taint_mask: s1.taint,
                                    sink_mask: inst.imm,
                                    charset_lo: s1.charset.lo,
                                    charset_hi: s1.charset.hi,
                                });
                            }
                        }
                    }
                    _ => return Err(MAPLE_ERR_BAD_CFG),
                }
            }
            Ok((branch_mode, key_changed))
        };

        let propagate = |src_b: usize, succ: u32, st: &mut OracleSolveState| -> bool {
            let succ_idx = succ as usize;
            let mut changed = false;
            if st.block_reach[succ_idx] == 0 {
                st.block_reach[succ_idx] = 1;
                changed = true;
            }
            let src_base = src_b * num_vars;
            let dst_base = succ_idx * num_vars;
            for v in 0..num_vars {
                let in_s = st.in_states[dst_base + v];
                let out_s = st.out_states[src_base + v];
                if in_s == out_s {
                    continue;
                }
                let new_taint = in_s.taint | out_s.taint;
                let new_val = if in_s.val == 0 {
                    out_s.val
                } else if out_s.val == 0 || in_s.val == out_s.val {
                    in_s.val
                } else {
                    CONST_TOP_VAL
                };
                let new_cs = in_s.charset.union(out_s.charset);
                if new_taint != in_s.taint || new_val != in_s.val || new_cs != in_s.charset {
                    st.in_states[dst_base + v] = MapleSlot {
                        taint: new_taint,
                        val: new_val,
                        charset: new_cs,
                    };
                    changed = true;
                }
            }
            changed
        };

        let mut iters: u64 = 0;
        while iters < max_iters {
            let mut changed = false;
            for (b, blk) in blocks.iter().enumerate() {
                if st.block_reach[b] == 0 {
                    continue;
                }
                let (branch_mode, key_changed) = match exec_block(b, false, &mut st) {
                    Ok(m) => m,
                    Err(code) => {
                        st.rc = code;
                        return st;
                    }
                };
                changed |= key_changed;
                if (branch_mode & 1) != 0 && blk.succ_true != MAPLE_NO_BLOCK {
                    changed |= propagate(b, blk.succ_true, &mut st);
                }
                if (branch_mode & 2) != 0 && blk.succ_false != MAPLE_NO_BLOCK {
                    changed |= propagate(b, blk.succ_false, &mut st);
                }
            }
            iters += 1;
            if !changed {
                break;
            }
        }
        st.iters_run = iters as u32;

        // Final verification and summary extraction pass
        for b in 0..num_blocks {
            if st.block_reach[b] == 0 {
                continue;
            }
            if let Err(code) = exec_block(b, true, &mut st) {
                st.rc = code;
                return st;
            }
        }

        // Exit-block MUST-free post-pass for TS_FREED (ignores trivial void early-returns)
        if use_out_summary {
            let mut saw_freed_mask: u8 = 0;
            let mut saw_nonfreed_real_mask: u8 = 0;
            for (b, blk) in blocks.iter().enumerate() {
                if st.block_reach[b] == 0
                    || blk.succ_true != MAPLE_NO_BLOCK
                    || blk.succ_false != MAPLE_NO_BLOCK
                {
                    continue;
                }
                let base = b * num_vars;
                let mut block_freed_mask: u8 = 0;
                for v in 0..num_vars {
                    let t = st.out_states[base + v].taint;
                    if (t & TS_FREED) != 0 {
                        block_freed_mask |= (t >> PARAM_TAG_SHIFT) as u8;
                    }
                }
                saw_freed_mask |= block_freed_mask;

                let is_trivial_void_ret = if blk.inst_len >= 2 {
                    let start = blk.inst_start as usize;
                    let end = start + blk.inst_len as usize;
                    let prev = &insts[end - 2];
                    let last = &insts[end - 1];
                    prev.op == OP_KILL
                        && prev.imm == CONST_TOP_VAL as u64
                        && last.op == OP_RETURN
                        && last.src1 == prev.dst
                        && insts[start..end - 2].iter().all(|ins| {
                            matches!(ins.op, OP_NOP | OP_GUARD_SANITIZE | OP_CHARSET_GUARD)
                                || (ins.op == OP_TYPESTATE && ins.aux == TS_OP_CLEAR)
                        })
                } else {
                    false
                };
                if !is_trivial_void_ret {
                    saw_nonfreed_real_mask |= !block_freed_mask;
                }
            }
            let must_free_mask = saw_freed_mask & !saw_nonfreed_real_mask;
            for p in 0..MAPLE_MAX_PARAMS {
                if (must_free_mask & (1u8 << p)) != 0 {
                    st.out_summary.param_typestate_out[p] |= TS_FREED;
                }
            }
        }
        st
    }

    // -------------------------------------------------------------------------
    // Unit & Edge-Case Tests for All 4 Assembly Kernels
    // -------------------------------------------------------------------------

    #[test]
    fn test_index_lines_edge_cases() {
        let cases: &[&[u8]] = &[
            b"",
            b"a",
            b"\n",
            b"\n\n\n",
            b"0123456789abcde",    // 15 bytes
            b"0123456789abcdef",   // 16 bytes
            b"0123456789abcdef\n", // 17 bytes
            b"\n0123456789abcde\n0123456789abcdef\n",
            b"line1\nline2\nline3\nline4\nline5\nline6",
            &[b'\n'; 65],
            &[b'x'; 100],
        ];
        let mut out = Vec::new();
        for &src in cases {
            index_lines(src, &mut out).expect("index_lines ok");
            let expected = oracle_index_lines(src, src.len() + 1).unwrap();
            assert_eq!(out, expected, "mismatch for len={}", src.len());
        }
    }

    #[test]
    fn test_index_lines_guard_sentinel_oob() {
        let src = b"a\nb\nc\nd\ne\nf\ng\nh\ni\nj\nk\nl\nm\nn\no\np\nq\n";
        let sentinel = 0xDEAD_BEEFu32;
        for cap in 0..10 {
            let mut buf = vec![sentinel; cap + 8];
            let mut count = 0xCAFEusize;
            let rc = unsafe {
                maple_index_lines(src.as_ptr(), src.len(), buf.as_mut_ptr(), cap, &mut count)
            };
            assert_eq!(rc, MAPLE_ERR_LINE_CAP, "cap={cap} must fail with LINE_CAP");
            // Verify guard sentinels immediately after `cap` were NEVER modified!
            for (i, &w) in buf[cap..].iter().enumerate() {
                assert_eq!(
                    w, sentinel,
                    "OOB write detected at cap+{i} for cap={cap}: got {w:#x}"
                );
            }
        }
        // Null pointer validation
        let mut count = 0;
        let mut buf = [0u32; 4];
        assert_eq!(
            unsafe {
                maple_index_lines(
                    src.as_ptr(),
                    src.len(),
                    buf.as_mut_ptr(),
                    4,
                    ptr::null_mut(),
                )
            },
            MAPLE_ERR_NULL_PTR
        );
        assert_eq!(
            unsafe { maple_index_lines(ptr::null(), 5, buf.as_mut_ptr(), 4, &mut count) },
            MAPLE_ERR_NULL_PTR
        );
        assert_eq!(
            unsafe { maple_index_lines(src.as_ptr(), src.len(), ptr::null_mut(), 4, &mut count) },
            MAPLE_ERR_NULL_PTR
        );
    }

    #[test]
    fn test_scan_bytes_unit_and_boundaries() {
        let needles = [
            MapleNeedle::new(b"SELECT", 0, true),
            MapleNeedle::new(b"eval(", 1, false),
            MapleNeedle::new(b"exec", 5, true),
            MapleNeedle::new(b"Z", 63, false),
            MapleNeedle::new(b"12345678", 31, false),
            MapleNeedle::new(b"__init__", 12, true),
            MapleNeedle::new(b"a_B!9", 40, true),
        ];

        let haystacks: &[&[u8]] = &[
            b"",
            b"Z",
            b"0123456789abcdeZ",         // match at byte 15
            b"0123456789abcdefZ",        // match at byte 16
            b"0123456789abcdef01234567", // no match
            b"padding012345678sElEcT * from t; EVAL(x); 12345678",
            b"0123456789abcdef__INIT__ A_b!9 eval(foo)",
        ];

        for &src in haystacks {
            let got = scan_bytes(src, &needles).expect("scan_bytes ok");
            let expected = oracle_scan_bytes(src, &needles);
            assert_eq!(got, expected, "scan_bytes mismatch on {:?}", src);
        }

        // Null pointer validation
        let mut mask = 0u64;
        assert_eq!(
            unsafe { maple_scan_bytes(b"abc".as_ptr(), 3, needles.as_ptr(), 1, ptr::null_mut()) },
            MAPLE_ERR_NULL_PTR
        );
        assert_eq!(
            unsafe { maple_scan_bytes(ptr::null(), 3, needles.as_ptr(), 1, &mut mask) },
            MAPLE_ERR_NULL_PTR
        );
        assert_eq!(
            unsafe { maple_scan_bytes(b"abc".as_ptr(), 3, ptr::null(), 1, &mut mask) },
            MAPLE_ERR_NULL_PTR
        );
    }

    #[test]
    fn test_compose_summaries_chain_cycle_and_sanitizer() {
        // 0 -> 1 -> 2 -> 0 (cycle) + 2 has sink on param 0, ret_sources, and param_to_ret
        let mut sums_asm = vec![MapleFuncSummary::default(); 3];
        sums_asm[2].param_to_sink[0] = HAZ_SQLI | HAZ_XSS;
        sums_asm[2].sink_rule_id[0] = 42;
        sums_asm[2].param_to_ret[1] = HAZ_CMDI | HAZ_SQLI;
        sums_asm[2].ret_sources = BIT_HTTP_PARAM | HAZ_SQLI;

        let edges = [
            MapleSummaryEdge {
                caller_idx: 1,
                callee_idx: 2,
                arg_param_map: [
                    0,
                    1,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                ],
                ret_reaches_caller_ret: 1,
                pad: 0,
                arg_sanitize_mask: HAZ_XSS, // sanitizes XSS along 1->2
            },
            MapleSummaryEdge {
                caller_idx: 0,
                callee_idx: 1,
                arg_param_map: [
                    2,
                    3,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                ],
                ret_reaches_caller_ret: 1,
                pad: 0,
                arg_sanitize_mask: 0,
            },
            MapleSummaryEdge {
                caller_idx: 2,
                callee_idx: 0,
                arg_param_map: [
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    0,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                    MAPLE_ARG_NONE,
                ],
                ret_reaches_caller_ret: 0,
                pad: 0,
                arg_sanitize_mask: 0,
            },
        ];

        let mut sums_ref = sums_asm.clone();
        compose_summaries(&edges, &mut sums_asm).expect("compose ok");
        assert_eq!(oracle_compose_summaries(&edges, &mut sums_ref), MAPLE_OK);
        assert_eq!(sums_asm, sums_ref);
        // Verify transitive SQLI reached func 0 param 2, while XSS was sanitized
        assert_eq!(sums_asm[0].param_to_sink[2], HAZ_SQLI);
        assert_eq!(sums_asm[0].sink_rule_id[2], 42);
        assert_eq!(sums_asm[0].ret_sources, BIT_HTTP_PARAM | HAZ_SQLI);

        // Bad CFG edge bounds check
        let bad = [MapleSummaryEdge {
            caller_idx: 0,
            callee_idx: 99,
            ..Default::default()
        }];
        assert_eq!(
            compose_summaries(&bad, &mut sums_asm),
            Err(MAPLE_ERR_BAD_CFG)
        );
    }

    #[test]
    fn test_solve_cfg_all_opcodes_and_dead_branch_pruning() {
        // Test constant arithmetic (2 + 3 == 5) -> dead branch pruning:
        // Block 0: v0 = 2, v1 = 3, v2 = v0 + v1, v3 = (v2 == 5), branch v3 -> B1 (true) / B2 (false)
        // Block 1 (reachable): v4 = SOURCE(HAZ_SQLI), map[k="user"] = v4, v5 = map["user"], SINK(v5, HAZ_SQLI)
        // Block 2 (DEAD!): v6 = SOURCE(HAZ_CMDI), SINK(v6, HAZ_CMDI) -- must NOT fire!
        let k_user = fnv1a_56(b"user");
        let k_safe = fnv1a_56(b"safe");
        let insts = vec![
            // Block 0: 0..5
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(2) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: pack_const_int(3) as u64,
            },
            MapleInst {
                op: OP_CONST_BINOP,
                aux: BIN_ADD,
                dst: 2,
                src1: 0,
                src2: 1,
                imm: 0,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: pack_const_int(5) as u64,
            },
            MapleInst {
                op: OP_CONST_BINOP,
                aux: BIN_EQ,
                dst: 3,
                src1: 2,
                src2: 3,
                imm: 0,
            },
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: 3,
                src2: 0,
                imm: 0,
            },
            // Block 1: 6..14
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI | param_tag_bit(0),
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 5,
                src1: 0,
                src2: 0,
                imm: pack_const_str(k_user) as u64,
            },
            MapleInst {
                op: OP_STORE_KEY,
                aux: 0,
                dst: 6,
                src1: 5,
                src2: 4,
                imm: 0,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 7,
                src1: 0,
                src2: 0,
                imm: pack_const_int(0) as u64,
            },
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: 6,
                src1: 0,
                src2: 7,
                imm: k_safe,
            },
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst: 8,
                src1: 6,
                src2: 0,
                imm: k_safe,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 100,
                src1: 8,
                src2: 0,
                imm: HAZ_SQLI,
            }, // clean key -> NO hit!
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 0,
                dst: 9,
                src1: 6,
                src2: 5,
                imm: 0,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 101,
                src1: 9,
                src2: 0,
                imm: HAZ_SQLI,
            }, // tainted key -> HIT!
            MapleInst {
                op: OP_RETURN,
                aux: 0,
                dst: 0,
                src1: 4,
                src2: 0,
                imm: 0,
            },
            // Block 2 (unreachable): 16..18
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: HAZ_CMDI,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 999,
                src1: 4,
                src2: 0,
                imm: HAZ_CMDI,
            },
        ];
        let blocks = vec![
            MapleBlock {
                inst_start: 0,
                inst_len: 6,
                succ_true: 1,
                succ_false: 2,
            },
            MapleBlock {
                inst_start: 6,
                inst_len: 10,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 16,
                inst_len: 2,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];

        let mut scratch = SolverScratch::new();
        let mut out_sum = MapleFuncSummary::default();
        let res = solve_cfg(
            &blocks,
            &insts,
            10,
            &[],
            0,
            &mut scratch,
            Some(&mut out_sum),
        )
        .expect("solve_cfg ok");

        assert_eq!(res.reachable_blocks, 2);
        assert_eq!(scratch.block_reach(), &[1, 1, 0]);
        assert_eq!(res.hit_count, 1);
        assert_eq!(scratch.hits()[0].rule_id, 101);
        assert_eq!(out_sum.param_to_ret[0], HAZ_SQLI);
        assert_eq!(out_sum.param_to_sink[0], HAZ_SQLI);
        assert_eq!(out_sum.sink_rule_id[0], 101);

        let oracle = oracle_solve_cfg(
            &blocks,
            &insts,
            10,
            &[],
            &[],
            0,
            scratch.key_table().len(),
            scratch.hits.len(),
            MapleFuncSummary::default(),
            true,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(res.iters_run, oracle.iters_run);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());
        assert_eq!(scratch.in_states(), oracle.in_states.as_slice());
        assert_eq!(scratch.out_states(), oracle.out_states.as_slice());
        assert_eq!(scratch.origins(), oracle.origins.as_slice());
        assert_eq!(scratch.block_reach(), oracle.block_reach.as_slice());
        assert_eq!(out_sum, oracle.out_summary);
    }

    #[test]
    fn test_solve_cfg_hit_cap_guard_sentinel_oob() {
        // 5 sinks that all fire; test hit_cap = 0, 1, 2, 3, 4 with guard sentinels after hit buffer!
        let mut insts = vec![MapleInst {
            op: OP_SOURCE,
            aux: 0,
            dst: 0,
            src1: 0,
            src2: 0,
            imm: HAZ_SQLI,
        }];
        for r in 1..=5u16 {
            insts.push(MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: r,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI,
            });
        }
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        let sentinel = MapleHit {
            rule_id: 0xDEAD_BEEF,
            inst_idx: 0xCAFE_BABE,
            var_id: 0x1234_5678,
            origin_inst: 0x8765_4321,
            taint_mask: 0xAA55_AA55_AA55_AA55,
            sink_mask: 0x55AA_55AA_55AA_55AA,
            charset_lo: 0x1122_3344_5566_7788,
            charset_hi: 0x8877_6655_4433_2211,
        };

        for hit_cap in 0..5usize {
            let mut in_states = vec![MapleSlot::default(); 2];
            let mut out_states = vec![MapleSlot::default(); 2];
            let mut origins = vec![MAPLE_NO_ORIGIN; 2];
            let mut reach = vec![0u8; 1];
            let mut hits = vec![sentinel; hit_cap + 6];

            let mut ctx = MapleSolveCtx {
                abi_version: MAPLE_ABI_VERSION,
                num_blocks: 1,
                num_vars: 2,
                num_insts: insts.len() as u32,
                blocks: blocks.as_ptr(),
                insts: insts.as_ptr(),
                summaries: ptr::null(),
                num_summaries: 0,
                max_iters: 0,
                in_states: in_states.as_mut_ptr(),
                out_states: out_states.as_mut_ptr(),
                origins: origins.as_mut_ptr(),
                block_reach: reach.as_mut_ptr(),
                key_table: ptr::null_mut(),
                key_cap: 0,
                hit_cap: hit_cap as u32,
                hits: hits.as_mut_ptr(),
                hit_count: 0,
                iters_run: 0,
                out_summary: ptr::null_mut(),
                charset_masks: ptr::null(),
                num_charset_masks: 0,
                pad_v2: 0,
                reserved: 0,
            };

            let rc = unsafe { maple_solve_cfg(&mut ctx) };
            assert_eq!(
                rc, MAPLE_ERR_HIT_CAP,
                "hit_cap={hit_cap} must fail with HIT_CAP"
            );
            assert_eq!(ctx.hit_count as usize, hit_cap);
            for (i, h) in hits[hit_cap..].iter().enumerate() {
                assert_eq!(
                    *h, sentinel,
                    "OOB write into guard hit slot hit_cap+{i} for hit_cap={hit_cap}"
                );
            }
        }
    }

    #[test]
    fn test_solve_cfg_error_codes() {
        assert_eq!(
            unsafe { maple_solve_cfg(ptr::null_mut()) },
            MAPLE_ERR_NULL_PTR
        );

        let mut ctx = MapleSolveCtx {
            abi_version: 999,
            num_blocks: 1,
            num_vars: 1,
            num_insts: 0,
            blocks: ptr::null(),
            insts: ptr::null(),
            summaries: ptr::null(),
            num_summaries: 0,
            max_iters: 0,
            in_states: ptr::null_mut(),
            out_states: ptr::null_mut(),
            origins: ptr::null_mut(),
            block_reach: ptr::null_mut(),
            key_table: ptr::null_mut(),
            key_cap: 0,
            hit_cap: 0,
            hits: ptr::null_mut(),
            hit_count: 0,
            iters_run: 0,
            out_summary: ptr::null_mut(),
            charset_masks: ptr::null(),
            num_charset_masks: 0,
            pad_v2: 0,
            reserved: 0,
        };
        assert_eq!(unsafe { maple_solve_cfg(&mut ctx) }, MAPLE_ERR_BAD_ABI);

        ctx.abi_version = MAPLE_ABI_VERSION;
        assert_eq!(unsafe { maple_solve_cfg(&mut ctx) }, MAPLE_ERR_NULL_PTR);

        // Bad CFG tests: invalid block inst range, invalid succ, invalid var id, unknown opcode
        let mut scratch = SolverScratch::new();
        let bad_range_blocks = [MapleBlock {
            inst_start: 0,
            inst_len: 5,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        assert_eq!(
            solve_cfg(&bad_range_blocks, &[], 2, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_BAD_CFG)
        );
        let bad_succ_blocks = [MapleBlock {
            inst_start: 0,
            inst_len: 0,
            succ_true: 3,
            succ_false: MAPLE_NO_BLOCK,
        }];
        assert_eq!(
            solve_cfg(&bad_succ_blocks, &[], 2, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_BAD_CFG)
        );
        let ok_block = [MapleBlock {
            inst_start: 0,
            inst_len: 1,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let bad_var_inst = [MapleInst {
            op: OP_SOURCE,
            aux: 0,
            dst: 99,
            src1: 0,
            src2: 0,
            imm: HAZ_SQLI,
        }];
        assert_eq!(
            solve_cfg(&ok_block, &bad_var_inst, 2, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_BAD_CFG)
        );
        let bad_op_inst = [MapleInst {
            op: 99,
            aux: 0,
            dst: 0,
            src1: 0,
            src2: 0,
            imm: 0,
        }];
        assert_eq!(
            solve_cfg(&ok_block, &bad_op_inst, 2, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_BAD_CFG)
        );
    }

    #[test]
    fn test_const_binop_signed_and_string_exact() {
        // Test negative 56-bit integers for all 14 binops + div/mod by zero + string eq/ne
        let mut insts = vec![
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(-17) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: pack_const_int(5) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: pack_const_int(0) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: pack_const_str(fnv1a_56(b"alpha")) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: pack_const_str(fnv1a_56(b"beta")) as u64,
            },
        ];
        // dst 5..19: all 14 int binops on (-17, 5)
        for aux in 0..14u8 {
            insts.push(MapleInst {
                op: OP_CONST_BINOP,
                aux,
                dst: 5 + aux as u16,
                src1: 0,
                src2: 1,
                imm: 0,
            });
        }
        // dst 19: div by 0 -> TOP; dst 20: mod by 0 -> TOP
        insts.push(MapleInst {
            op: OP_CONST_BINOP,
            aux: BIN_DIV,
            dst: 19,
            src1: 0,
            src2: 2,
            imm: 0,
        });
        insts.push(MapleInst {
            op: OP_CONST_BINOP,
            aux: BIN_MOD,
            dst: 20,
            src1: 0,
            src2: 2,
            imm: 0,
        });
        // dst 21: str == str (same) -> 1; dst 22: str == str (diff) -> 0; dst 23: str != str (diff) -> 1
        insts.push(MapleInst {
            op: OP_CONST_BINOP,
            aux: BIN_EQ,
            dst: 21,
            src1: 3,
            src2: 3,
            imm: 0,
        });
        insts.push(MapleInst {
            op: OP_CONST_BINOP,
            aux: BIN_EQ,
            dst: 22,
            src1: 3,
            src2: 4,
            imm: 0,
        });
        insts.push(MapleInst {
            op: OP_CONST_BINOP,
            aux: BIN_NE,
            dst: 23,
            src1: 3,
            src2: 4,
            imm: 0,
        });

        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut scratch = SolverScratch::new();
        solve_cfg(&blocks, &insts, 24, &[], 0, &mut scratch, None).expect("solve ok");
        let out = scratch.out_states();
        assert_eq!(unpack_const_int(out[5 + BIN_ADD as usize].val), -12);
        assert_eq!(unpack_const_int(out[5 + BIN_SUB as usize].val), -22);
        assert_eq!(unpack_const_int(out[5 + BIN_MUL as usize].val), -85);
        assert_eq!(unpack_const_int(out[5 + BIN_DIV as usize].val), -3);
        assert_eq!(unpack_const_int(out[5 + BIN_MOD as usize].val), -2);
        assert_eq!(unpack_const_int(out[5 + BIN_EQ as usize].val), 0);
        assert_eq!(unpack_const_int(out[5 + BIN_NE as usize].val), 1);
        assert_eq!(unpack_const_int(out[5 + BIN_LT as usize].val), 1);
        assert_eq!(unpack_const_int(out[5 + BIN_LE as usize].val), 1);
        assert_eq!(unpack_const_int(out[5 + BIN_GT as usize].val), 0);
        assert_eq!(unpack_const_int(out[5 + BIN_GE as usize].val), 0);
        assert_eq!(unpack_const_int(out[5 + BIN_AND as usize].val), -17 & 5);
        assert_eq!(unpack_const_int(out[5 + BIN_OR as usize].val), -17 | 5);
        assert_eq!(unpack_const_int(out[5 + BIN_XOR as usize].val), -17 ^ 5);
        assert_eq!(out[19].val, CONST_TOP_VAL);
        assert_eq!(out[20].val, CONST_TOP_VAL);
        assert_eq!(unpack_const_int(out[21].val), 1);
        assert_eq!(unpack_const_int(out[22].val), 0);
        assert_eq!(unpack_const_int(out[23].val), 1);
    }

    #[test]
    fn test_call_summary_multihop_and_hit_cap_guard() {
        let mut callee = MapleFuncSummary::default();
        callee.param_to_ret[0] = HAZ_SQLI;
        callee.param_to_sink[0] = HAZ_SQLI;
        callee.sink_rule_id[0] = 77;
        callee.param_to_sink[1] = HAZ_CMDI;
        callee.sink_rule_id[1] = 88;
        callee.param_to_receiver = HAZ_XSS;
        let summaries = [callee];

        let insts = vec![
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI | param_tag_bit(2),
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: HAZ_CMDI | HAZ_XSS | param_tag_bit(3),
            },
            MapleInst {
                op: OP_ARG,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_ARG,
                aux: 1,
                dst: 0,
                src1: 1,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: 2,
                src1: 3,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_RETURN,
                aux: 0,
                dst: 0,
                src1: 2,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_STORE_FIELD_SUMMARY,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 3,
                imm: 0,
            },
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        // Normal run: 2 hits + multi-hop param_to_ret[2], param_to_sink[2], param_to_sink[3], param_to_receiver
        let mut scratch = SolverScratch::new();
        let mut out_sum = MapleFuncSummary::default();
        let res = solve_cfg(
            &blocks,
            &insts,
            4,
            &summaries,
            0,
            &mut scratch,
            Some(&mut out_sum),
        )
        .expect("solve ok");
        assert_eq!(res.hit_count, 2);
        assert_eq!(scratch.hits()[0].rule_id, 77);
        assert_eq!(scratch.hits()[1].rule_id, 88);
        assert_eq!(out_sum.param_to_ret[2], HAZ_SQLI);
        assert_eq!(out_sum.param_to_sink[2], HAZ_SQLI);
        assert_eq!(out_sum.sink_rule_id[2], 77);
        assert_eq!(out_sum.param_to_sink[3], HAZ_CMDI);
        assert_eq!(out_sum.sink_rule_id[3], 88);
        assert_eq!(out_sum.param_to_receiver, HAZ_XSS);

        // Guard-sentinel OOB test on OP_CALL_SUMMARY when hit_cap == 1 (2nd hit must abort!)
        let sentinel = MapleHit {
            rule_id: 0xBAAD_F00D,
            inst_idx: 0x1111_2222,
            var_id: 0x3333_4444,
            origin_inst: 0x5555_6666,
            taint_mask: 0xAAAA_BBBB_CCCC_DDDD,
            sink_mask: 0x1234_5678_9ABC_DEF0,
            charset_lo: 0xF0E1_D2C3_B4A5_9687,
            charset_hi: 0x7869_5A4B_3C2D_1E0F,
        };
        let mut hits = vec![sentinel; 5];
        let mut in_states = vec![MapleSlot::default(); 4];
        let mut out_states = vec![MapleSlot::default(); 4];
        let mut origins = vec![MAPLE_NO_ORIGIN; 4];
        let mut reach = vec![0u8; 1];
        let mut ctx = MapleSolveCtx {
            abi_version: MAPLE_ABI_VERSION,
            num_blocks: 1,
            num_vars: 4,
            num_insts: insts.len() as u32,
            blocks: blocks.as_ptr(),
            insts: insts.as_ptr(),
            summaries: summaries.as_ptr(),
            num_summaries: 1,
            max_iters: 0,
            in_states: in_states.as_mut_ptr(),
            out_states: out_states.as_mut_ptr(),
            origins: origins.as_mut_ptr(),
            block_reach: reach.as_mut_ptr(),
            key_table: ptr::null_mut(),
            key_cap: 0,
            hit_cap: 1,
            hits: hits.as_mut_ptr(),
            hit_count: 0,
            iters_run: 0,
            out_summary: ptr::null_mut(),
            charset_masks: ptr::null(),
            num_charset_masks: 0,
            pad_v2: 0,
            reserved: 0,
        };
        assert_eq!(unsafe { maple_solve_cfg(&mut ctx) }, MAPLE_ERR_HIT_CAP);
        assert_eq!(ctx.hit_count, 1);
        assert_eq!(hits[0].rule_id, 77);
        for (i, h) in hits[1..].iter().enumerate() {
            assert_eq!(*h, sentinel, "OOB write at hit_cap+{i} in OP_CALL_SUMMARY");
        }
    }

    // -------------------------------------------------------------------------
    // Randomized Differential Fuzzing: Assembly vs Pure-Rust Reference Oracle
    // -------------------------------------------------------------------------

    #[test]
    fn fuzz_index_lines_500_cases() {
        let mut rng = Rng::new(0x1111_2222_3333_4444);
        let mut out = Vec::new();
        for _ in 0..500 {
            let len = rng.gen_range(256);
            let nl_prob = 1 + rng.gen_range(16);
            let mut src = vec![0u8; len];
            for b in &mut src {
                *b = if rng.gen_range(nl_prob) == 0 {
                    b'\n'
                } else {
                    (rng.next_u64() & 0x7F) as u8
                };
            }
            index_lines(&src, &mut out).expect("index_lines ok");
            let expected = oracle_index_lines(&src, src.len() + 1).unwrap();
            assert_eq!(out, expected);
        }
    }

    #[test]
    fn fuzz_scan_bytes_500_cases() {
        let mut rng = Rng::new(0x5555_6666_7777_8888);
        let alphabet = b"abcABCxyzXYZ0123_!?\n";
        for _ in 0..500 {
            let src_len = rng.gen_range(200);
            let mut src = vec![0u8; src_len];
            for b in &mut src {
                *b = alphabet[rng.gen_range(alphabet.len())];
            }
            let num_needles = rng.gen_range(32);
            let mut needles = Vec::with_capacity(num_needles);
            for _ in 0..num_needles {
                let nlen = 1 + rng.gen_range(8);
                let mut pat = [0u8; 8];
                for p in pat.iter_mut().take(nlen) {
                    *p = alphabet[rng.gen_range(alphabet.len())];
                }
                let bit = rng.gen_range(64) as u8;
                let ci = rng.gen_bool();
                needles.push(MapleNeedle::new(&pat[..nlen], bit, ci));
            }
            let got = scan_bytes(&src, &needles).expect("scan_bytes ok");
            let expected = oracle_scan_bytes(&src, &needles);
            assert_eq!(got, expected);
        }
    }

    #[test]
    fn fuzz_compose_summaries_500_cases() {
        let mut rng = Rng::new(0x9999_AAAA_BBBB_CCCC);
        for _ in 0..500 {
            let num_funcs = 1 + rng.gen_range(12);
            let mut sums_asm = vec![MapleFuncSummary::default(); num_funcs];
            for s in &mut sums_asm {
                s.ret_sources = rng.next_u64() & 0x0000_FFFF_FFFF_FFFF;
                for j in 0..MAPLE_MAX_PARAMS {
                    if rng.gen_range(3) == 0 {
                        s.param_to_ret[j] = rng.next_u64() & 0x0000_000F_FFFF_FFFF;
                    }
                    if rng.gen_range(3) == 0 {
                        s.param_to_sink[j] = rng.next_u64() & 0x0000_000F_FFFF_0000;
                        s.sink_rule_id[j] = 1 + rng.gen_u32(1000);
                    }
                    if rng.gen_range(3) == 0 {
                        s.param_charset_out[j] = MapleCharSet128 {
                            lo: rng.next_u64(),
                            hi: rng.next_u64(),
                        };
                    }
                    if rng.gen_range(3) == 0 {
                        s.param_typestate_out[j] = rng.next_u64() & ALL_TYPESTATE_BITS;
                    }
                }
            }
            let num_edges = rng.gen_range(24);
            let mut edges = Vec::with_capacity(num_edges);
            for _ in 0..num_edges {
                let mut map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
                for slot in &mut map {
                    if rng.gen_bool() {
                        *slot = rng.gen_range(MAPLE_MAX_PARAMS) as u8;
                    }
                }
                edges.push(MapleSummaryEdge {
                    caller_idx: rng.gen_range(num_funcs) as u32,
                    callee_idx: rng.gen_range(num_funcs) as u32,
                    arg_param_map: map,
                    ret_reaches_caller_ret: u32::from(rng.gen_bool()),
                    pad: if rng.gen_bool() {
                        EDGE_FLAG_CONDITIONAL_CALL
                    } else {
                        0
                    },
                    arg_sanitize_mask: if rng.gen_range(3) == 0 {
                        rng.next_u64() & 0x0000_000F_FFFF_0000
                    } else {
                        0
                    },
                });
            }
            let mut sums_ref = sums_asm.clone();
            compose_summaries(&edges, &mut sums_asm).expect("compose ok");
            assert_eq!(oracle_compose_summaries(&edges, &mut sums_ref), MAPLE_OK);
            assert_eq!(sums_asm, sums_ref);
        }
    }

    #[test]
    fn fuzz_solve_cfg_1200_random_cfgs() {
        let mut rng = Rng::new(0xDEAD_C0DE_FEED_FACE);
        let mut scratch = SolverScratch::with_capacities(0, 0, 0, 32, 256);

        let key_pool: [u64; 6] = [
            fnv1a_56(b"k0"),
            fnv1a_56(b"k1"),
            fnv1a_56(b"k2"),
            fnv1a_56(b"k3"),
            fnv1a_56(b"k4"),
            fnv1a_56(b"k5"),
        ];

        for case_idx in 0..1200usize {
            let num_blocks = 1 + rng.gen_range(10);
            let num_vars = 2 + rng.gen_range(12);
            let num_summaries = rng.gen_range(4);
            let num_masks = 1 + rng.gen_range(8);

            let mut charset_masks = Vec::with_capacity(num_masks);
            for m_idx in 0..num_masks {
                let m = match m_idx % 5 {
                    0 => MapleCharSet128::digits(),
                    1 => MapleCharSet128::after_html_escape(),
                    2 => MapleCharSet128::from_bytes(b"'\"<>;&|"),
                    3 => MapleCharSet128::EMPTY,
                    _ => MapleCharSet128 {
                        lo: rng.next_u64(),
                        hi: rng.next_u64(),
                    },
                };
                charset_masks.push(m);
            }

            let mut summaries = vec![MapleFuncSummary::default(); num_summaries];
            for s in &mut summaries {
                if rng.gen_bool() {
                    s.ret_sources = rng.next_u64() & 0x0000_000F_FFFF_FFFF;
                }
                if rng.gen_bool() {
                    s.param_to_receiver = rng.next_u64() & 0x0000_000F_FFFF_0000;
                }
                for p in 0..MAPLE_MAX_PARAMS {
                    if rng.gen_range(3) == 0 {
                        s.param_to_ret[p] = rng.next_u64() & 0x0000_000F_FFFF_FFFF;
                    }
                    if rng.gen_range(4) == 0 {
                        s.param_to_sink[p] = rng.next_u64() & 0x0000_0000_00FF_0000;
                        s.sink_rule_id[p] = 1 + rng.gen_u32(500);
                    }
                    if rng.gen_range(3) == 0 {
                        s.param_charset_out[p] = charset_masks[rng.gen_range(num_masks)];
                    }
                    if rng.gen_range(3) == 0 {
                        s.param_typestate_out[p] = rng.next_u64() & ALL_TYPESTATE_BITS;
                    }
                }
            }

            let mut insts = Vec::new();
            let mut blocks = Vec::with_capacity(num_blocks);

            for b in 0..num_blocks {
                let start = insts.len() as u32;
                let len = rng.gen_range(14);
                for _ in 0..len {
                    let op = rng.gen_range(21) as u8;
                    let dst = rng.gen_range(num_vars) as u16;
                    let src1 = rng.gen_range(num_vars) as u16;
                    let src2 = rng.gen_range(num_vars) as u16;
                    let inst = match op {
                        OP_NOP => MapleInst {
                            op,
                            aux: 0,
                            dst: 0,
                            src1: 0,
                            src2: 0,
                            imm: 0,
                        },
                        OP_SOURCE => {
                            let mut mask = if rng.gen_range(5) == 0 {
                                // Typestate / param-only source (tests non-src/haz charset preservation!)
                                TS_XML_UNSAFE | param_tag_bit(rng.gen_range(8) as u8)
                            } else {
                                (1u64 << (16 + rng.gen_range(8))) | (1u64 << rng.gen_range(8))
                            };
                            if rng.gen_bool() {
                                mask |= param_tag_bit(rng.gen_range(8) as u8);
                            }
                            MapleInst {
                                op,
                                aux: 0,
                                dst,
                                src1: 0,
                                src2: 0,
                                imm: mask,
                            }
                        }
                        OP_COPY => MapleInst {
                            op,
                            aux: 0,
                            dst,
                            src1,
                            src2: 0,
                            imm: 0,
                        },
                        OP_MERGE => MapleInst {
                            op,
                            aux: 0,
                            dst,
                            src1,
                            src2,
                            imm: 0,
                        },
                        OP_SANITIZE => {
                            let mask = if rng.gen_range(3) == 0 {
                                ALL_INJECTION_HAZ
                            } else {
                                1u64 << (16 + rng.gen_range(8))
                            };
                            MapleInst {
                                op,
                                aux: 0,
                                dst,
                                src1,
                                src2: 0,
                                imm: mask,
                            }
                        }
                        OP_KILL => {
                            let imm = match rng.gen_range(5) {
                                0 => {
                                    let v = (rng.next_u64() as i64 % 31) - 15;
                                    pack_const_int(v) as u64
                                }
                                1 => pack_const_str(key_pool[rng.gen_range(key_pool.len())]) as u64,
                                2 => CONST_TOP_VAL as u64,
                                3 => {
                                    let v = match rng.gen_range(4) {
                                        0 => i32::MAX as i64,
                                        1 => (i32::MAX as i64) + 1,
                                        2 => i32::MIN as i64,
                                        _ => (i32::MIN as i64) - 1,
                                    };
                                    pack_const_int(v) as u64
                                }
                                _ => 0,
                            };
                            MapleInst {
                                op,
                                aux: 0,
                                dst,
                                src1: 0,
                                src2: 0,
                                imm,
                            }
                        }
                        OP_CONST_BINOP => {
                            let aux = rng.gen_range(15) as u8; // includes invalid aux=14 -> TOP
                            MapleInst {
                                op,
                                aux,
                                dst,
                                src1,
                                src2,
                                imm: 0,
                            }
                        }
                        OP_BRANCH_CONST => MapleInst {
                            op,
                            aux: 0,
                            dst: 0,
                            src1,
                            src2: 0,
                            imm: 0,
                        },
                        OP_GUARD_SANITIZE => {
                            let mask = if rng.gen_range(3) == 0 {
                                ALL_INJECTION_HAZ
                            } else {
                                1u64 << (16 + rng.gen_range(8))
                            };
                            MapleInst {
                                op,
                                aux: 0,
                                dst: 0,
                                src1,
                                src2: 0,
                                imm: mask,
                            }
                        }
                        OP_STORE_KEY => {
                            let aux = rng.gen_range(2) as u8;
                            let imm = key_pool[rng.gen_range(key_pool.len())];
                            MapleInst {
                                op,
                                aux,
                                dst,
                                src1,
                                src2,
                                imm,
                            }
                        }
                        OP_LOAD_KEY => {
                            let aux = rng.gen_range(2) as u8;
                            let imm = key_pool[rng.gen_range(key_pool.len())];
                            MapleInst {
                                op,
                                aux,
                                dst,
                                src1,
                                src2,
                                imm,
                            }
                        }
                        OP_SINK => {
                            let rule_id = 1 + rng.gen_range(200) as u16;
                            let mask = 1u64 << (16 + rng.gen_range(8));
                            MapleInst {
                                op,
                                aux: 0,
                                dst: rule_id,
                                src1,
                                src2: 0,
                                imm: mask,
                            }
                        }
                        OP_ARG => {
                            let aux = rng.gen_range(9) as u8; // includes 8 (ignored)
                            MapleInst {
                                op,
                                aux,
                                dst: 0,
                                src1,
                                src2: 0,
                                imm: 0,
                            }
                        }
                        OP_CALL_SUMMARY => {
                            let sid = rng.gen_range(num_summaries.max(1) + 1) as u64;
                            let ret_dst = if rng.gen_range(4) == 0 { u16::MAX } else { dst };
                            let recv = if rng.gen_range(4) == 0 {
                                u16::MAX
                            } else {
                                src1
                            };
                            MapleInst {
                                op,
                                aux: 0,
                                dst: ret_dst,
                                src1: recv,
                                src2: 0,
                                imm: sid,
                            }
                        }
                        OP_RETURN => MapleInst {
                            op,
                            aux: 0,
                            dst: 0,
                            src1,
                            src2: 0,
                            imm: 0,
                        },
                        OP_STORE_FIELD_SUMMARY => MapleInst {
                            op,
                            aux: 0,
                            dst: 0,
                            src1: 0,
                            src2,
                            imm: 0,
                        },
                        OP_CHARSET_INTERSECT => MapleInst {
                            op,
                            aux: 0,
                            dst,
                            src1,
                            src2: 0,
                            imm: rng.gen_range(num_masks) as u64,
                        },
                        OP_CHARSET_GUARD => {
                            let aux = rng.gen_range(2) as u8;
                            let parent = if aux == 1 && rng.gen_range(5) == 0 {
                                u16::MAX
                            } else {
                                dst
                            };
                            MapleInst {
                                op,
                                aux,
                                dst: parent,
                                src1,
                                src2: 0,
                                imm: rng.gen_range(num_masks) as u64,
                            }
                        }
                        OP_CHARSET_SINK => MapleInst {
                            op,
                            aux: 0,
                            dst: 1 + rng.gen_range(200) as u16,
                            src1,
                            src2: 0,
                            imm: rng.gen_range(num_masks) as u64,
                        },
                        OP_TYPESTATE => {
                            let aux = rng.gen_range(3) as u8;
                            let ts_mask = 1u64 << (36 + rng.gen_range(13));
                            let ts_dst = if aux == TS_OP_CHECK {
                                1 + rng.gen_range(200) as u16
                            } else {
                                dst
                            };
                            MapleInst {
                                op,
                                aux,
                                dst: ts_dst,
                                src1,
                                src2: 0,
                                imm: ts_mask,
                            }
                        }
                        OP_INT_CHECK => {
                            let aux = rng.gen_range(4) as u8;
                            let rule_id = 1 + rng.gen_range(200) as u16;
                            let guard_mask = match rng.gen_range(3) {
                                0 => 0,
                                1 => HAZ_MEM_OOB,
                                _ => TS_FIXED_BUF | HAZ_MEM_OOB,
                            };
                            MapleInst {
                                op,
                                aux,
                                dst: rule_id,
                                src1,
                                src2,
                                imm: guard_mask,
                            }
                        }
                        _ => unreachable!(),
                    };
                    insts.push(inst);
                }

                // Construct cyclic & diamond CFG edges (including back-edges and self-loops!)
                let succ_true = if rng.gen_range(5) == 0 {
                    MAPLE_NO_BLOCK
                } else if b + 1 < num_blocks && rng.gen_bool() {
                    (b + 1) as u32
                } else {
                    rng.gen_range(num_blocks) as u32
                };
                let succ_false = if rng.gen_range(3) == 0 {
                    MAPLE_NO_BLOCK
                } else {
                    rng.gen_range(num_blocks) as u32
                };
                blocks.push(MapleBlock {
                    inst_start: start,
                    inst_len: len as u32,
                    succ_true,
                    succ_false,
                });
            }

            // Occasionally test tiny key_cap to exercise full-table fallback!
            let key_cap = match case_idx % 5 {
                0 => 0,
                1 => 2,
                2 => 5,
                _ => 16,
            };
            scratch.set_key_cap(key_cap);
            scratch.set_hit_cap(256);

            let max_iters = if rng.gen_range(6) == 0 {
                1 + rng.gen_u32(6)
            } else {
                0
            };

            let mut asm_sum = MapleFuncSummary::default();
            let asm_res = solve_cfg_with_masks(
                &blocks,
                &insts,
                num_vars,
                &summaries,
                &charset_masks,
                max_iters,
                &mut scratch,
                Some(&mut asm_sum),
            );
            let oracle = oracle_solve_cfg(
                &blocks,
                &insts,
                num_vars,
                &summaries,
                &charset_masks,
                max_iters,
                key_cap,
                256,
                MapleFuncSummary::default(),
                true,
            );

            match asm_res {
                Ok(res) => {
                    assert_eq!(oracle.rc, MAPLE_OK, "case {case_idx}: oracle failed");
                    assert_eq!(
                        res.iters_run, oracle.iters_run,
                        "case {case_idx}: iters_run"
                    );
                    assert_eq!(
                        res.hit_count,
                        oracle.hits.len(),
                        "case {case_idx}: hit_count"
                    );
                    assert_eq!(
                        scratch.hits(),
                        oracle.hits.as_slice(),
                        "case {case_idx}: hits"
                    );
                    assert_eq!(
                        scratch.in_states(),
                        oracle.in_states.as_slice(),
                        "case {case_idx}: in_states"
                    );
                    assert_eq!(
                        scratch.out_states(),
                        oracle.out_states.as_slice(),
                        "case {case_idx}: out_states"
                    );
                    assert_eq!(
                        scratch.origins(),
                        oracle.origins.as_slice(),
                        "case {case_idx}: origins"
                    );
                    assert_eq!(
                        scratch.block_reach(),
                        oracle.block_reach.as_slice(),
                        "case {case_idx}: block_reach"
                    );
                    assert_eq!(
                        scratch.key_table(),
                        oracle.key_table.as_slice(),
                        "case {case_idx}: key_table"
                    );
                    assert_eq!(asm_sum, oracle.out_summary, "case {case_idx}: out_summary");
                }
                Err(code) => {
                    assert_eq!(code, oracle.rc, "case {case_idx}: error code mismatch");
                }
            }
        }
    }

    #[test]
    fn test_audit_fixes_monotonic_keys_receiver_return_origin_and_hit_cap() {
        // 1. C7 + M7: Loop where B0 loads key "k" from map v1 -> v2 & sinks v2,
        //    B1 stores tainted v0 into map v1["k"] and loops back to B0.
        //    Monotonic key_table join must trigger another iteration so B0 sees v1["k"]!
        //    Also test M7 provenance: origins[v2] must be inst_idx (0) when origins[v1] == NO_ORIGIN,
        //    and origins[v1] when v1 itself has an origin.
        let kh = fnv1a_56(b"k");
        let loop_insts = [
            // B0 (0..2): load v2 = v1["k"]; sink(v2, HAZ_SQLI)
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst: 2,
                src1: 1,
                src2: 0,
                imm: kh,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 55,
                src1: 2,
                src2: 0,
                imm: HAZ_SQLI,
            },
            // B1 (2..5): v0 = SOURCE(HAZ_SQLI); v1["k"] = v0; v1["k"] = v3 (clean! monotonic join keeps HAZ_SQLI)
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI,
            },
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: kh,
            },
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: 1,
                src1: 0,
                src2: 3,
                imm: kh,
            },
        ];
        let loop_blocks = [
            MapleBlock {
                inst_start: 0,
                inst_len: 2,
                succ_true: 1,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 2,
                inst_len: 3,
                succ_true: 0,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];
        let mut scratch = SolverScratch::new();
        let res = solve_cfg(&loop_blocks, &loop_insts, 4, &[], 0, &mut scratch, None)
            .expect("loop solve ok");
        assert_eq!(res.hit_count, 1);
        assert_eq!(scratch.hits()[0].rule_id, 55);
        assert_eq!(scratch.hits()[0].origin_inst, 0); // M7 fallback to load inst_idx

        // 2. C3 Impact 2: 1-arg setter obj.set(tainted) with arg in arg_slots[0] propagates to receiver
        let setter = MapleFuncSummary {
            param_to_receiver: HAZ_CMDI,
            ..Default::default()
        };
        let setter_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: HAZ_CMDI,
            },
            MapleInst {
                op: OP_ARG,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: u16::MAX,
                src1: 1,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 66,
                src1: 1,
                src2: 0,
                imm: HAZ_CMDI,
            },
        ];
        let single_blk = [MapleBlock {
            inst_start: 0,
            inst_len: setter_insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let res2 = solve_cfg(
            &single_blk,
            &setter_insts,
            2,
            &[setter],
            0,
            &mut scratch,
            None,
        )
        .expect("setter solve ok");
        assert_eq!(res2.hit_count, 1);
        assert_eq!(scratch.hits()[0].rule_id, 66);

        // 3. M2: OP_RETURN with BOTH param tag AND internal source bit populates BOTH ret_sources and param_to_ret
        let ret_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: param_tag_bit(0) | HAZ_SQLI,
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | HAZ_XSS,
            },
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 1,
                imm: 0,
            },
            MapleInst {
                op: OP_RETURN,
                aux: 0,
                dst: 0,
                src1: 2,
                src2: 0,
                imm: 0,
            },
        ];
        let ret_blk = [MapleBlock {
            inst_start: 0,
            inst_len: ret_insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut out_sum = MapleFuncSummary::default();
        solve_cfg_summary_only(
            &ret_blk,
            &ret_insts,
            3,
            &[],
            0,
            &mut scratch,
            Some(&mut out_sum),
        )
        .expect("summary_only solve ok");
        let expected_payload = BIT_HTTP_PARAM | HAZ_SQLI | HAZ_XSS;
        assert_eq!(out_sum.ret_sources, expected_payload);
        assert_eq!(out_sum.param_to_ret[0], expected_payload);

        // 4. M8: set_hit_cap(0) resets last_hit_count safely, solve_cfg returns HIT_CAP instead of silently dropping,
        //    while solve_cfg_summary_only succeeds cleanly without emitting hits.
        scratch.set_hit_cap(0);
        assert!(scratch.hits().is_empty());
        assert_eq!(
            solve_cfg(
                &single_blk,
                &setter_insts,
                2,
                &[setter],
                0,
                &mut scratch,
                None
            ),
            Err(MAPLE_ERR_HIT_CAP)
        );
        let mut sum2 = MapleFuncSummary::default();
        let res3 = solve_cfg_summary_only(
            &single_blk,
            &setter_insts,
            2,
            &[setter],
            0,
            &mut scratch,
            Some(&mut sum2),
        )
        .expect("summary_only with hit_cap=0 ok");
        assert_eq!(res3.hit_count, 0);
        assert!(scratch.hits().is_empty());
    }

    #[test]
    fn test_v2_charset_intersect_guard_relational_and_sink() {
        // Masks:
        // 0: digits [0-9]
        // 1: after_html_escape (removes < > & " ')
        // 2: html_sink_meta (< > " ')
        // 3: sql_sink_meta (' ; --)
        // 4: empty mask (forces empty intersection)
        let masks = [
            MapleCharSet128::digits(),
            MapleCharSet128::after_html_escape(),
            MapleCharSet128::from_bytes(b"<>\"'"),
            MapleCharSet128::from_bytes(b"';-"),
            MapleCharSet128::EMPTY,
        ];

        // Program:
        // v0 = SOURCE(BIT_HTTP_PARAM | HAZ_XSS | HAZ_SQLI | param_tag(0)) -> charset = ALL
        // v1 = CHARSET_INTERSECT(v0, mask 1 = after_html_escape)
        // CHARSET_SINK(v1, mask 2 = <>"') -> overlap == EMPTY -> NO HIT!
        // CHARSET_SINK(v1, mask 3 = ';-) -> overlap == {';', '-'} (since ' was removed!) -> HIT (rule 301)!
        // v2 = COPY(v0) (parent var), v3 = COPY(v0) (derived projection)
        // CHARSET_GUARD(aux=1, dst=v2, src1=v3, mask 0 = digits) -> back-propagates digits to BOTH v3 AND v2!
        // CHARSET_SINK(v2, mask 3 = ';-) -> overlap == EMPTY -> NO HIT!
        // CHARSET_SINK(v3, mask 2 = <>"') -> overlap == EMPTY -> NO HIT!
        // v4 = CHARSET_INTERSECT(v0, mask 4 = EMPTY) -> clears ALL_INJECTION_HAZ from v4.taint!
        // SINK(v4, HAZ_SQLI) -> NO HIT because ALL_INJECTION_HAZ was cleared!
        let insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | HAZ_XSS | HAZ_SQLI | param_tag_bit(0),
            },
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: 1,
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 300,
                src1: 1,
                src2: 0,
                imm: 2,
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 301,
                src1: 1,
                src2: 0,
                imm: 3,
            },
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CHARSET_GUARD,
                aux: 1,
                dst: 2,
                src1: 3,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 302,
                src1: 2,
                src2: 0,
                imm: 3,
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 303,
                src1: 3,
                src2: 0,
                imm: 2,
            },
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: 4,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 304,
                src1: 4,
                src2: 0,
                imm: HAZ_SQLI,
            },
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        let mut scratch = SolverScratch::new();
        let mut out_sum = MapleFuncSummary::default();
        let res = solve_cfg_with_masks(
            &blocks,
            &insts,
            5,
            &[],
            &masks,
            0,
            &mut scratch,
            Some(&mut out_sum),
        )
        .expect("v2 charset solve ok");

        assert_eq!(res.hit_count, 1);
        let hit = scratch.hits()[0];
        let expected_overlap = MapleCharSet128::from_bytes(b";-");
        assert_eq!(hit.rule_id, 301);
        assert_eq!(hit.inst_idx, 3);
        assert_eq!(hit.var_id, 1);
        assert_eq!(hit.origin_inst, 0);
        assert_eq!(hit.charset_lo, expected_overlap.lo);
        assert_eq!(hit.charset_hi, expected_overlap.hi);
        assert_eq!(hit.sink_mask, expected_overlap.lo | expected_overlap.hi);

        // Relational parent back-propagation narrowed both v2 and v3 to digits
        assert_eq!(scratch.out_states()[2].charset, MapleCharSet128::digits());
        assert_eq!(scratch.out_states()[3].charset, MapleCharSet128::digits());
        // Empty intersection cleared ALL_INJECTION_HAZ while preserving provenance
        assert_eq!(scratch.out_states()[4].taint & ALL_INJECTION_HAZ, 0);
        assert_ne!(scratch.out_states()[4].taint & BIT_HTTP_PARAM, 0);
        // Summary recorded param 0 sink from OP_CHARSET_SINK
        assert_eq!(out_sum.param_to_sink[0], HAZ_XSS | HAZ_SQLI);
        assert_eq!(out_sum.sink_rule_id[0], 301);

        // Exact oracle parity
        let oracle = oracle_solve_cfg(
            &blocks,
            &insts,
            5,
            &[],
            &masks,
            0,
            scratch.key_table().len(),
            scratch.hits.len(),
            MapleFuncSummary::default(),
            true,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());
        assert_eq!(scratch.out_states(), oracle.out_states.as_slice());
        assert_eq!(out_sum, oracle.out_summary);

        // Out-of-bounds mask index (including > u32::MAX) must fail with MAPLE_ERR_BAD_CFG
        let bad_mask_inst = [MapleInst {
            op: OP_CHARSET_INTERSECT,
            aux: 0,
            dst: 0,
            src1: 0,
            src2: 0,
            imm: (1u64 << 32), // low 32 bits == 0, full 64-bit >= num_charset_masks!
        }];
        let one_blk = [MapleBlock {
            inst_start: 0,
            inst_len: 1,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        assert_eq!(
            solve_cfg_with_masks(
                &one_blk,
                &bad_mask_inst,
                1,
                &[],
                &masks,
                0,
                &mut scratch,
                None
            ),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            solve_cfg(&one_blk, &bad_mask_inst, 1, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_BAD_CFG)
        );

        // Guard-sentinel OOB test on OP_CHARSET_SINK with hit_cap == 0 and hit_cap == 1
        let sentinel = MapleHit {
            rule_id: 0xDEAD_C0DE,
            inst_idx: 0x1357_2468,
            var_id: 0x2468_1357,
            origin_inst: 0xFACE_B00C,
            taint_mask: 0x1111_2222_3333_4444,
            sink_mask: 0x5555_6666_7777_8888,
            charset_lo: 0x9999_AAAA_BBBB_CCCC,
            charset_hi: 0xDDDD_EEEE_FFFF_0000,
        };
        let cs_oob_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | param_tag_bit(2), // no HAZ_* bits -> fallback to ALL_INJECTION_HAZ
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 701,
                src1: 0,
                src2: 0,
                imm: 2,
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 702,
                src1: 0,
                src2: 0,
                imm: 3,
            },
        ];
        let cs_oob_blk = [MapleBlock {
            inst_start: 0,
            inst_len: 3,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut out_sum_no_haz = MapleFuncSummary::default();
        let mut hits = vec![sentinel; 5];
        let mut in_states = vec![MapleSlot::default(); 2];
        let mut out_states = vec![MapleSlot::default(); 2];
        let mut origins = vec![MAPLE_NO_ORIGIN; 2];
        let mut reach = vec![0u8; 1];
        let mut ctx = MapleSolveCtx {
            abi_version: MAPLE_ABI_VERSION,
            num_blocks: 1,
            num_vars: 2,
            num_insts: 3,
            blocks: cs_oob_blk.as_ptr(),
            insts: cs_oob_insts.as_ptr(),
            summaries: ptr::null(),
            num_summaries: 0,
            max_iters: 0,
            in_states: in_states.as_mut_ptr(),
            out_states: out_states.as_mut_ptr(),
            origins: origins.as_mut_ptr(),
            block_reach: reach.as_mut_ptr(),
            key_table: ptr::null_mut(),
            key_cap: 0,
            hit_cap: 1,
            hits: hits.as_mut_ptr(),
            hit_count: 0,
            iters_run: 0,
            out_summary: &mut out_sum_no_haz,
            charset_masks: masks.as_ptr(),
            num_charset_masks: masks.len() as u32,
            pad_v2: 0,
            reserved: 0,
        };
        assert_eq!(unsafe { maple_solve_cfg(&mut ctx) }, MAPLE_ERR_HIT_CAP);
        assert_eq!(ctx.hit_count, 1);
        assert_eq!(hits[0].rule_id, 701);
        assert_eq!(out_sum_no_haz.param_to_sink[2], ALL_INJECTION_HAZ);
        assert_eq!(out_sum_no_haz.sink_rule_id[2], 701);
        for (i, h) in hits[1..].iter().enumerate() {
            assert_eq!(*h, sentinel, "OOB write at hit_cap+{i} in OP_CHARSET_SINK");
        }
    }

    #[test]
    fn test_v2_typestate_machine_and_hit_cap() {
        // B0: v0 = KILL(42), TS_SET(v0, TS_XML_UNSAFE | TS_COOKIE_NO_SECURE), branch -> B1 & B2
        // B1: TS_CLEAR(v0, TS_XML_UNSAFE), TS_CHECK(v0, TS_XML_UNSAFE, rule 401) -> NO HIT
        //     TS_CHECK(v0, TS_COOKIE_NO_SECURE, rule 402) -> HIT!
        // B2: TS_CHECK(v0, TS_XML_UNSAFE, rule 403) -> HIT!
        let insts = [
            // B0: 0..2
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(42) as u64,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE | TS_COOKIE_NO_SECURE,
            },
            // B1: 2..5
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 401,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 402,
                src1: 0,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            // B2: 5..6
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 403,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
        ];
        let blocks = [
            MapleBlock {
                inst_start: 0,
                inst_len: 2,
                succ_true: 1,
                succ_false: 2,
            },
            MapleBlock {
                inst_start: 2,
                inst_len: 3,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 5,
                inst_len: 1,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];

        let mut scratch = SolverScratch::new();
        let res = solve_cfg(&blocks, &insts, 1, &[], 0, &mut scratch, None).expect("ts solve ok");
        assert_eq!(res.hit_count, 2);
        assert_eq!(scratch.hits()[0].rule_id, 402);
        assert_eq!(scratch.hits()[0].origin_inst, 1);
        assert_eq!(scratch.hits()[1].rule_id, 403);
        // Constant lane preserved across TS_SET and TS_CLEAR!
        assert_eq!(unpack_const_int(scratch.out_states()[0].val), 42);
        assert_eq!(unpack_const_int(scratch.out_states()[1].val), 42);

        // Invalid aux = 3 -> MAPLE_ERR_BAD_CFG
        let bad_ts = [MapleInst {
            op: OP_TYPESTATE,
            aux: 3,
            dst: 0,
            src1: 0,
            src2: 0,
            imm: TS_FREED,
        }];
        let one_blk = [MapleBlock {
            inst_start: 0,
            inst_len: 1,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        assert_eq!(
            solve_cfg(&one_blk, &bad_ts, 1, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_BAD_CFG)
        );

        // hit_cap = 1 must abort on 2nd TS_CHECK hit without OOB writes
        scratch.set_hit_cap(1);
        assert_eq!(
            solve_cfg(&blocks, &insts, 1, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_HIT_CAP)
        );
    }

    #[test]
    fn test_v2_cross_function_param_charset_summary_composition() {
        // Func 0 (escape_html): takes param 0, intersects with after_html_escape, returns it.
        // Func 1 (wrapper): calls Func 0(param 0) and returns result.
        // Compose edge (1 -> 0), then verify Func 2 (caller) calling Func 1(tainted):
        //   - HTML sink (< > " ') does NOT fire!
        //   - Shell sink (; | `) DOES fire with exact remaining overlap!
        let masks = [
            MapleCharSet128::after_html_escape(),
            MapleCharSet128::from_bytes(b"<>\"'"),
            MapleCharSet128::from_bytes(b";|`"),
        ];

        // Extract summary for Func 0
        let f0_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: param_tag_bit(0) | HAZ_XSS | HAZ_CMDI,
            },
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_RETURN,
                aux: 0,
                dst: 0,
                src1: 1,
                src2: 0,
                imm: 0,
            },
        ];
        let f0_blks = [MapleBlock {
            inst_start: 0,
            inst_len: 3,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut scratch = SolverScratch::new();
        let mut sums = vec![MapleFuncSummary::default(); 2];
        solve_cfg_summary_only_with_masks(
            &f0_blks,
            &f0_insts,
            2,
            &[],
            &masks,
            0,
            &mut scratch,
            Some(&mut sums[0]),
        )
        .expect("f0 summary ok");
        assert_eq!(
            sums[0].param_charset_out[0],
            MapleCharSet128::after_html_escape()
        );

        // Compose Func 1 -> Func 0 (param 1 of Func 1 passed to param 0 of Func 0)
        let mut arg_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
        arg_map[0] = 1;
        let edges = [MapleSummaryEdge {
            caller_idx: 1,
            callee_idx: 0,
            arg_param_map: arg_map,
            ret_reaches_caller_ret: 1,
            pad: 0,
            arg_sanitize_mask: 0,
        }];
        compose_summaries(&edges, &mut sums).expect("compose v2 ok");
        assert_eq!(
            sums[1].param_charset_out[1],
            MapleCharSet128::after_html_escape()
        );
        assert_eq!(sums[1].param_to_ret[1], HAZ_XSS | HAZ_CMDI);

        // Caller Func 2 calls Func 1(dummy, tainted) -> checks HTML sink (safe) & Shell sink (fires!)
        let f2_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | HAZ_XSS | HAZ_CMDI,
            },
            MapleInst {
                op: OP_ARG,
                aux: 1,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: 1,
                src1: u16::MAX,
                src2: 0,
                imm: 1, // summary of Func 1
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 500,
                src1: 1,
                src2: 0,
                imm: 1, // HTML meta -> safe!
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 501,
                src1: 1,
                src2: 0,
                imm: 2, // Shell meta -> fires!
            },
        ];
        let f2_blks = [MapleBlock {
            inst_start: 0,
            inst_len: 5,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let res =
            solve_cfg_with_masks(&f2_blks, &f2_insts, 2, &sums, &masks, 0, &mut scratch, None)
                .expect("f2 solve ok");
        assert_eq!(res.hit_count, 1);
        assert_eq!(scratch.hits()[0].rule_id, 501);
        let shell_meta = MapleCharSet128::from_bytes(b";|`");
        assert_eq!(scratch.hits()[0].charset_lo, shell_meta.lo);
        assert_eq!(scratch.hits()[0].charset_hi, shell_meta.hi);
    }

    #[test]
    fn test_v2_key_table_charset_loop_and_sanitize_clear() {
        // Test monotonic key_table join triggering loop re-iteration purely on charset change,
        // and OP_SANITIZE / OP_GUARD_SANITIZE clearing charset when ALL_INJECTION_HAZ == 0.
        let masks = [
            MapleCharSet128::from_bytes(b"'"),
            MapleCharSet128::from_bytes(b"\"'"),
        ];
        let kh = fnv1a_56(b"payload");
        let insts = [
            // B0 (0..2): load v2 = map["payload"]; CHARSET_SINK(v2, mask 1)
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst: 2,
                src1: 1,
                src2: 0,
                imm: kh,
            },
            MapleInst {
                op: OP_CHARSET_SINK,
                aux: 0,
                dst: 600,
                src1: 2,
                src2: 0,
                imm: 1,
            },
            // B1 (2..6): v0 = SOURCE(HAZ_SQLI), v3 = INTERSECT(v0, mask 0), map["payload"] = v3,
            //            v4 = SANITIZE(v0, HAZ_SQLI) -> clears charset!
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI,
            },
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: 1,
                src1: 0,
                src2: 3,
                imm: kh,
            },
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI,
            },
            MapleInst {
                op: OP_GUARD_SANITIZE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: HAZ_SQLI,
            },
        ];
        let blocks = [
            MapleBlock {
                inst_start: 0,
                inst_len: 2,
                succ_true: 1,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 2,
                inst_len: 5,
                succ_true: 0,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];
        let mut scratch = SolverScratch::new();
        let res = solve_cfg_with_masks(&blocks, &insts, 5, &[], &masks, 0, &mut scratch, None)
            .expect("key loop v2 ok");
        assert_eq!(res.hit_count, 1);
        assert_eq!(scratch.hits()[0].rule_id, 600);
        assert_eq!(scratch.hits()[0].charset_lo, masks[0].lo);
        assert_eq!(scratch.hits()[0].charset_hi, masks[0].hi);
        // Both OP_SANITIZE (v4) and OP_GUARD_SANITIZE (v0) cleared charset when ALL_INJECTION_HAZ == 0
        assert_eq!(scratch.out_states()[5 + 4].charset, MapleCharSet128::EMPTY);
        assert_eq!(scratch.out_states()[5].charset, MapleCharSet128::EMPTY);
    }

    // -------------------------------------------------------------------------
    // Kernel 5: maple_infer_int8 Oracle, Validation, Edge Cases & 500-Case Fuzz
    // -------------------------------------------------------------------------

    fn oracle_infer_int8(
        w1: &[i8],
        b1: &[i32; MAPLE_MNET_HIDDEN_DIM as usize],
        w2: &[i8],
        b2: &[i32; MAPLE_MNET_NUM_CLASSES as usize],
        input_dim: u32,
        shift1: u32,
        features: &[u16],
    ) -> Result<[i32; MAPLE_MNET_NUM_CLASSES as usize], i32> {
        const C: usize = MAPLE_MNET_NUM_CLASSES as usize;
        if input_dim == 0 || shift1 > 31 {
            return Err(MAPLE_ERR_BAD_CFG);
        }
        let expected_w1 = (input_dim as usize)
            .checked_mul(MAPLE_MNET_HIDDEN_DIM as usize)
            .ok_or(MAPLE_ERR_BAD_CFG)?;
        if w1.len() != expected_w1 || w2.len() != (C * 32) {
            return Err(MAPLE_ERR_BAD_CFG);
        }

        let mut h = *b1;
        for &f in features {
            if (f as u32) >= input_dim {
                return Err(MAPLE_ERR_BAD_CFG);
            }
            let base = (f as usize) * 32;
            for j in 0..32 {
                h[j] = h[j].wrapping_add(w1[base + j] as i32);
            }
        }

        let mut h_q = [0i8; 32];
        for j in 0..32 {
            let v = h[j];
            h_q[j] = if v <= 0 {
                0i8
            } else {
                let s = v >> shift1;
                if s > 127 { 127i8 } else { s as i8 }
            };
        }

        let mut out = [0i32; C];
        for c in 0..C {
            let mut acc = b2[c];
            let base = c * 32;
            for j in 0..32 {
                acc = acc.wrapping_add((h_q[j] as i32) * (w2[base + j] as i32));
            }
            out[c] = acc;
        }
        Ok(out)
    }

    #[test]
    fn test_infer_int8_validation_and_null_ptrs() {
        const C: usize = MAPLE_MNET_NUM_CLASSES as usize;
        let w1 = vec![1i8; (MAPLE_MNET_INPUT_DIM as usize) * 32];
        let b1 = [0i32; 32];
        let w2 = vec![1i8; C * 32];
        let b2 = [7i32; C];
        let feats = [0u16, 1, 511];
        let mut out = [0x5A5A_5A5Ai32; C];

        let valid_view = MapleMnetView {
            w1: w1.as_ptr(),
            b1: b1.as_ptr(),
            w2: w2.as_ptr(),
            b2: b2.as_ptr(),
            input_dim: MAPLE_MNET_INPUT_DIM,
            hidden_dim: MAPLE_MNET_HIDDEN_DIM,
            num_classes: MAPLE_MNET_NUM_CLASSES,
            shift1: 0,
        };

        // Null model / out_logits / non-empty null features
        unsafe {
            assert_eq!(
                maple_infer_int8(ptr::null(), feats.as_ptr(), 3, out.as_mut_ptr()),
                MAPLE_ERR_NULL_PTR
            );
            assert_eq!(
                maple_infer_int8(&valid_view, feats.as_ptr(), 3, ptr::null_mut()),
                MAPLE_ERR_NULL_PTR
            );
            assert_eq!(
                maple_infer_int8(&valid_view, ptr::null(), 1, out.as_mut_ptr()),
                MAPLE_ERR_NULL_PTR
            );
            // Null features with num_feats == 0 is valid!
            assert_eq!(
                maple_infer_int8(&valid_view, ptr::null(), 0, out.as_mut_ptr()),
                MAPLE_OK
            );
            assert_eq!(out, b2);
        }

        // Null internal model pointers
        for bad_view in [
            MapleMnetView {
                w1: ptr::null(),
                ..valid_view
            },
            MapleMnetView {
                b1: ptr::null(),
                ..valid_view
            },
            MapleMnetView {
                w2: ptr::null(),
                ..valid_view
            },
            MapleMnetView {
                b2: ptr::null(),
                ..valid_view
            },
        ] {
            unsafe {
                assert_eq!(
                    maple_infer_int8(&bad_view, feats.as_ptr(), 3, out.as_mut_ptr()),
                    MAPLE_ERR_NULL_PTR
                );
            }
        }

        // Invalid dimensions (`num_classes == 0` or `num_classes > 64`) and `shift1 > 31`
        let sentinel_bad = [0x2468_ACE0i32; C];
        for bad_view in [
            MapleMnetView {
                input_dim: 0,
                ..valid_view
            },
            MapleMnetView {
                hidden_dim: 0,
                ..valid_view
            },
            MapleMnetView {
                hidden_dim: 31,
                ..valid_view
            },
            MapleMnetView {
                hidden_dim: 33,
                ..valid_view
            },
            MapleMnetView {
                num_classes: 0,
                ..valid_view
            },
            MapleMnetView {
                num_classes: 65,
                ..valid_view
            },
            MapleMnetView {
                num_classes: u32::MAX,
                ..valid_view
            },
            MapleMnetView {
                shift1: 32,
                ..valid_view
            },
            MapleMnetView {
                shift1: u32::MAX,
                ..valid_view
            },
        ] {
            let mut out_check = sentinel_bad;
            unsafe {
                assert_eq!(
                    maple_infer_int8(&bad_view, feats.as_ptr(), 3, out_check.as_mut_ptr()),
                    MAPLE_ERR_BAD_CFG
                );
            }
            assert_eq!(out_check, sentinel_bad);
        }

        // OOB feature index must abort immediately without touching out_logits
        let sentinel = [0x1357_9BDFi32; C];
        let mut out_untouched = sentinel;
        let oob_feats = [0u16, 512, 1];
        unsafe {
            assert_eq!(
                maple_infer_int8(
                    &valid_view,
                    oob_feats.as_ptr(),
                    oob_feats.len() as u32,
                    out_untouched.as_mut_ptr()
                ),
                MAPLE_ERR_BAD_CFG
            );
        }
        assert_eq!(out_untouched, sentinel);

        // Safe wrapper length & bounds validation
        assert_eq!(
            infer_int8(&w1[..32], &b1, &w2, &b2, 512, 0, &[]),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            infer_int8(&w1, &b1, &w2[..32], &b2, 512, 0, &[]),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            infer_int8(&w1, &b1, &w2[..16 * 32], &b2, 512, 0, &[]),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            infer_int8(&[], &b1, &w2, &b2, 0, 0, &[]),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            infer_int8(&w1, &b1, &w2, &b2, 512, 32, &[]),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            infer_int8(&w1, &b1, &w2, &b2, 512, 0, &[512]),
            Err(MAPLE_ERR_BAD_CFG)
        );
        assert_eq!(
            infer_int8(&w1, &b1, &w2, &b2, 512, 0, &[u16::MAX]),
            Err(MAPLE_ERR_BAD_CFG)
        );
    }

    #[test]
    fn test_infer_int8_dynamic_num_classes_ffi() {
        // Verify assembly kernel dynamically supports num_classes in 1..=64
        // without overrunning out_logits, and rejects 0 and 65 with MAPLE_ERR_BAD_CFG.
        const GUARD: i32 = 0x5EED_CAFEu32 as i32;
        let w1 = [3i8; 4 * 32];
        let b1 = [4i32; 32];
        let mut w2_max = [0i8; 64 * 32];
        let mut b2_max = [0i32; 64];
        for c in 0..64usize {
            b2_max[c] = (c as i32) * 100 - 3000;
            for j in 0..32usize {
                w2_max[c * 32 + j] = (((c * 17 + j * 13) % 256) as i32 - 128) as i8;
            }
        }
        let feats = [0u16, 2];

        for num_classes in [1u32, 15, 16, 24, 33, 64] {
            let n = num_classes as usize;
            let view = MapleMnetView {
                w1: w1.as_ptr(),
                b1: b1.as_ptr(),
                w2: w2_max.as_ptr(),
                b2: b2_max.as_ptr(),
                input_dim: 4,
                hidden_dim: 32,
                num_classes,
                shift1: 1,
            };
            let mut guarded = vec![GUARD; n + 8];
            let rc = unsafe {
                maple_infer_int8(
                    &view,
                    feats.as_ptr(),
                    feats.len() as u32,
                    guarded[4..4 + n].as_mut_ptr(),
                )
            };
            assert_eq!(rc, MAPLE_OK, "num_classes={num_classes} failed");
            assert_eq!(&guarded[..4], &[GUARD; 4], "leading guard clobbered");
            assert_eq!(
                &guarded[4 + n..],
                &[GUARD; 4],
                "trailing guard clobbered for num_classes={num_classes}"
            );

            // h[j] = 4 + 3 + 3 = 10; h_q[j] = 10 >> 1 = 5
            for c in 0..n {
                let mut expected = b2_max[c];
                for j in 0..32 {
                    expected = expected.wrapping_add(5i32 * (w2_max[c * 32 + j] as i32));
                }
                assert_eq!(
                    guarded[4 + c],
                    expected,
                    "mismatch at class {c} for num_classes={num_classes}"
                );
            }
        }

        // Explicitly check num_classes == 0 and num_classes == 65 return MAPLE_ERR_BAD_CFG
        for bad_classes in [0u32, 65] {
            let view = MapleMnetView {
                w1: w1.as_ptr(),
                b1: b1.as_ptr(),
                w2: w2_max.as_ptr(),
                b2: b2_max.as_ptr(),
                input_dim: 4,
                hidden_dim: 32,
                num_classes: bad_classes,
                shift1: 0,
            };
            let mut out = [GUARD; 64];
            let rc = unsafe {
                maple_infer_int8(&view, feats.as_ptr(), feats.len() as u32, out.as_mut_ptr())
            };
            assert_eq!(rc, MAPLE_ERR_BAD_CFG);
            assert_eq!(out, [GUARD; 64]);
        }
    }

    #[test]
    fn test_infer_int8_edge_cases_unaligned_and_guard_sentinels() {
        // Test extreme wrapping, ReLU/clamp boundaries, all shift1 in 0..=31,
        // extreme INT8 products (127 * -128 = -16256, 127 * 127 = 16129),
        // non-16B-aligned input/output buffers, and guard sentinels around out_logits.
        const GUARD: i32 = 0x5EED_CAFEu32 as i32;
        const C: usize = MAPLE_MNET_NUM_CLASSES as usize;

        // Allocate with +1 offset to force 1-byte / 4-byte (non-16-byte) alignment!
        let mut w1_backing = [0i8; 4 * 32 + 3];
        let mut b1_backing = [0i32; 32 + 2];
        let mut w2_backing = [0i8; C * 32 + 3];
        let mut b2_backing = [0i32; C + 2];

        let w1 = &mut w1_backing[1..1 + 4 * 32];
        // Row 0: all +127, Row 1: all -128, Row 2: alternating +127/-128, Row 3: all +1
        for j in 0..32 {
            w1[j] = 127;
            w1[32 + j] = -128;
            w1[64 + j] = if j % 2 == 0 { 127 } else { -128 };
            w1[96 + j] = 1;
        }

        let b1_edge: [i32; 32] = [
            i32::MIN,
            i32::MIN + 1,
            -100_000,
            -32769,
            -32768,
            -128,
            -1,
            0,
            1,
            126,
            127,
            128,
            129,
            254,
            255,
            256,
            32766,
            32767,
            32768,
            65535,
            65536,
            1 << 20,
            1 << 30,
            i32::MAX - 127,
            i32::MAX - 1,
            i32::MAX,
            -127,
            4095,
            4096,
            8192,
            16384,
            i32::MAX,
        ];
        b1_backing[1..33].copy_from_slice(&b1_edge);
        let b1_slice: &[i32; 32] = b1_backing[1..33].try_into().unwrap();

        let w2 = &mut w2_backing[1..1 + C * 32];
        for c in 0..C {
            for j in 0..32 {
                w2[c * 32 + j] = match c {
                    0 => -128,
                    1 => 127,
                    2 => {
                        if (j & 1) == 0 {
                            -128
                        } else {
                            127
                        }
                    }
                    3 => {
                        if j < 16 {
                            -128
                        } else {
                            127
                        }
                    }
                    _ => (((c * 37 + j * 19) % 256) as i32 - 128) as i8,
                };
            }
        }

        let b2_edge: [i32; C] = [
            i32::MIN,
            i32::MAX,
            i32::MAX - 10,
            i32::MIN + 10,
            -1,
            0,
            1,
            42,
            -42,
            123456,
            -123456,
            i32::MAX / 2,
            i32::MIN / 2,
            32767,
            -32768,
            999_999,
            -999_999,
            1 << 24,
            -(1 << 24),
            i32::MAX - 1,
            i32::MIN + 1,
            127,
            -128,
            777_777,
        ];
        b2_backing[1..1 + C].copy_from_slice(&b2_edge);
        let b2_slice: &[i32; C] = b2_backing[1..1 + C].try_into().unwrap();

        let feat_sets: &[&[u16]] = &[&[], &[0], &[1], &[2], &[3], &[0, 0, 1, 2, 3, 3]];

        for &feats in feat_sets {
            for shift1 in 0u32..=31 {
                let expected = oracle_infer_int8(w1, b1_slice, w2, b2_slice, 4, shift1, feats)
                    .expect("oracle ok");

                // Safe API check
                let got =
                    infer_int8(w1, b1_slice, w2, b2_slice, 4, shift1, feats).expect("infer ok");
                assert_eq!(
                    got, expected,
                    "mismatch for shift1={shift1} feats={feats:?}"
                );

                // Raw FFI check with guard sentinels & non-16B-aligned out_logits
                let mut guarded = [GUARD; C + 8];
                let view = MapleMnetView {
                    w1: w1.as_ptr(),
                    b1: b1_slice.as_ptr(),
                    w2: w2.as_ptr(),
                    b2: b2_slice.as_ptr(),
                    input_dim: 4,
                    hidden_dim: 32,
                    num_classes: MAPLE_MNET_NUM_CLASSES,
                    shift1,
                };
                let fptr = if feats.is_empty() {
                    ptr::null()
                } else {
                    feats.as_ptr()
                };
                // Offset 5 (4-byte aligned, NOT 16-byte aligned) with 5 guard words before & 3 after
                let rc = unsafe {
                    maple_infer_int8(
                        &view,
                        fptr,
                        feats.len() as u32,
                        guarded[5..5 + C].as_mut_ptr(),
                    )
                };
                assert_eq!(rc, MAPLE_OK);
                assert_eq!(&guarded[0..5], &[GUARD; 5], "leading guard clobbered!");
                assert_eq!(&guarded[5 + C..], &[GUARD; 3], "trailing guard clobbered!");
                assert_eq!(&guarded[5..5 + C], &expected);
            }
        }
    }

    #[test]
    fn test_infer_int8_differential_fuzz_500() {
        const C: usize = MAPLE_MNET_NUM_CLASSES as usize;
        let mut rng = Rng::new(0xA1B2_C3D4_E5F6_0718);

        for case in 0..500usize {
            let input_dim = match case % 10 {
                0 => 1,
                1 => 512,
                2 => 1024,
                _ => rng.gen_u32(600) + 1,
            };
            let shift1 = rng.gen_u32(32); // 0..=31

            let mut w1 = vec![0i8; (input_dim as usize) * 32];
            for w in &mut w1 {
                *w = (rng.next_u64() & 0xFF) as u8 as i8;
            }

            let mut b1 = [0i32; 32];
            for b in &mut b1 {
                *b = match rng.gen_range(5) {
                    0 => ((rng.next_u64() & 0x3FF) as i32) - 512,
                    1 => ((rng.next_u64() & 0xFFFF) as i32) - 32768,
                    2 => (rng.next_u64() as u32) as i32, // full i32 range incl. wrapping
                    3 => i32::MAX - (rng.gen_u32(256) as i32),
                    _ => i32::MIN + (rng.gen_u32(256) as i32),
                };
            }

            let mut w2 = vec![0i8; C * 32];
            for w in &mut w2 {
                *w = (rng.next_u64() & 0xFF) as u8 as i8;
            }

            let mut b2 = [0i32; C];
            for b in &mut b2 {
                *b = if rng.gen_bool() {
                    (rng.next_u64() as u32) as i32
                } else {
                    ((rng.next_u64() & 0xFFFF) as i32) - 32768
                };
            }

            let num_feats = if case % 25 == 0 {
                0
            } else {
                rng.gen_range(129)
            };
            let mut features = Vec::with_capacity(num_feats);
            for _ in 0..num_feats {
                features.push(rng.gen_u32(input_dim) as u16);
            }
            // Inject an occasional OOB feature on 5% of non-empty cases
            if num_feats > 0 && case % 20 == 19 {
                let idx = rng.gen_range(num_feats);
                features[idx] = input_dim.min(u16::MAX as u32) as u16;
            }

            let expected = oracle_infer_int8(&w1, &b1, &w2, &b2, input_dim, shift1, &features);
            let actual = infer_int8(&w1, &b1, &w2, &b2, input_dim, shift1, &features);
            assert_eq!(
                actual, expected,
                "differential fuzz mismatch on case {case} (input_dim={input_dim}, shift1={shift1}, num_feats={num_feats})"
            );
        }
    }

    // -------------------------------------------------------------------------
    // ABI v3: OP_INT_CHECK & Inter-Procedural Typestate (`param_typestate_out`)
    // -------------------------------------------------------------------------

    #[test]
    fn test_abi_v3_version_rejection() {
        let blocks = [MapleBlock::default()];
        let mut in_states = vec![MapleSlot::default(); 1];
        let mut out_states = vec![MapleSlot::default(); 1];
        let mut origins = vec![MAPLE_NO_ORIGIN; 1];
        let mut reach = vec![0u8; 1];

        for bad_ver in [0u32, 1, 2, 4, u32::MAX] {
            let mut ctx = MapleSolveCtx {
                abi_version: bad_ver,
                num_blocks: 1,
                num_vars: 1,
                num_insts: 0,
                blocks: blocks.as_ptr(),
                insts: ptr::null(),
                summaries: ptr::null(),
                num_summaries: 0,
                max_iters: 0,
                in_states: in_states.as_mut_ptr(),
                out_states: out_states.as_mut_ptr(),
                origins: origins.as_mut_ptr(),
                block_reach: reach.as_mut_ptr(),
                key_table: ptr::null_mut(),
                key_cap: 0,
                hit_cap: 0,
                hits: ptr::null_mut(),
                hit_count: 0,
                iters_run: 0,
                out_summary: ptr::null_mut(),
                charset_masks: ptr::null(),
                num_charset_masks: 0,
                pad_v2: 0,
                reserved: 0,
            };
            assert_eq!(
                unsafe { maple_solve_cfg(&mut ctx) },
                MAPLE_ERR_BAD_ABI,
                "abi_version={bad_ver} must be rejected"
            );
        }
    }

    #[test]
    fn test_op_int_check_nonzero_const_and_validation() {
        let insts = [
            // v0 = 0 (CONST_INT), v1 = 1 (CONST_INT), v2 = -1 (CONST_INT), v3 = CONST_STR, v4 = TOP, v5 = UNINIT
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(0) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: pack_const_int(1) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: pack_const_int(-1) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: pack_const_str(fnv1a_56(b"0")) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            // Checks (src2 = u16::MAX must be ignored for INT_CHECK_NONZERO)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 369,
                src1: 0,
                src2: u16::MAX,
                imm: 0xDEAD,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 370,
                src1: 1,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 371,
                src1: 2,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 372,
                src1: 3,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 373,
                src1: 4,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 374,
                src1: 5,
                src2: u16::MAX,
                imm: 0,
            },
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut scratch = SolverScratch::new();
        let res = solve_cfg(&blocks, &insts, 6, &[], 0, &mut scratch, None).expect("nonzero ok");
        assert_eq!(res.hit_count, 1);
        assert_eq!(scratch.hits()[0].rule_id, 369);
        assert_eq!(scratch.hits()[0].inst_idx, 5);
        assert_eq!(scratch.hits()[0].var_id, 0);
        assert_eq!(scratch.hits()[0].sink_mask, 0xDEAD);

        let oracle = oracle_solve_cfg(
            &blocks,
            &insts,
            6,
            &[],
            &[],
            0,
            256,
            1024,
            MapleFuncSummary::default(),
            false,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());

        // Validation: invalid aux == 4, OOB src1, OOB src2 for IN_BOUNDS / SIZE_LE
        for bad_inst in [
            MapleInst {
                op: OP_INT_CHECK,
                aux: 4,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 1,
                src1: 6,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 1,
                src1: 0,
                src2: 6,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 1,
                src1: 0,
                src2: 6,
                imm: 0,
            },
        ] {
            let b = [MapleBlock {
                inst_start: 0,
                inst_len: 1,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            }];
            assert_eq!(
                solve_cfg(&b, &[bad_inst], 6, &[], 0, &mut scratch, None),
                Err(MAPLE_ERR_BAD_CFG)
            );
        }
    }

    #[test]
    fn test_op_int_check_in_bounds_and_size_le() {
        // Variables:
        // v0 = cap (10)
        // v1 = -1 (const OOB)
        // v2 = 0 (const valid)
        // v3 = 9 (const valid for IN_BOUNDS and SIZE_LE)
        // v4 = 10 (const OOB for IN_BOUNDS, VALID for SIZE_LE!)
        // v5 = 11 (const OOB for both)
        // v6 = tainted dynamic (BIT_HTTP_PARAM | HAZ_MEM_OOB)
        // v7 = guarded tainted dynamic (BIT_HTTP_PARAM, HAZ_MEM_OOB cleared)
        // v8 = untainted dynamic (CONST_TOP, taint=0)
        // v9 = cap_zero (0)
        // v10 = cap_neg (-4)
        // v11 = cap_top (CONST_TOP)
        let insts = [
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(10) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: pack_const_int(-1) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: pack_const_int(0) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: pack_const_int(9) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: pack_const_int(10) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 5,
                src1: 0,
                src2: 0,
                imm: pack_const_int(11) as u64,
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 6,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | HAZ_MEM_OOB,
            },
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: 7,
                src1: 6,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_GUARD_SANITIZE,
                aux: 0,
                dst: 0,
                src1: 7,
                src2: 0,
                imm: HAZ_MEM_OOB,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 8,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 9,
                src1: 0,
                src2: 0,
                imm: pack_const_int(0) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 10,
                src1: 0,
                src2: 0,
                imm: pack_const_int(-4) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 11,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            // --- IN_BOUNDS checks against cap=10 (v0) ---
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 101,
                src1: 1,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // -1 -> FIRE (101)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 102,
                src1: 2,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 0 -> safe
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 103,
                src1: 3,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 9 -> safe
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 104,
                src1: 4,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 10 -> FIRE (104)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 105,
                src1: 5,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 11 -> FIRE (105)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 106,
                src1: 6,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // tainted + HAZ_MEM_OOB -> FIRE (106)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 107,
                src1: 7,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // guarded (HAZ_MEM_OOB cleared) -> safe!
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 108,
                src1: 7,
                src2: 0,
                imm: 0,
            }, // imm == 0 ignores guard -> FIRE (108)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 109,
                src1: 8,
                src2: 0,
                imm: 0,
            }, // untainted dynamic -> safe
            // --- SIZE_LE checks against cap=10 (v0) ---
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 201,
                src1: 1,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // -1 -> FIRE (201)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 202,
                src1: 2,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 0 -> safe
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 203,
                src1: 4,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 10 == cap -> SAFE for SIZE_LE!
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 204,
                src1: 5,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // 11 > cap -> FIRE (204)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 205,
                src1: 6,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // tainted -> FIRE (205)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 206,
                src1: 7,
                src2: 0,
                imm: HAZ_MEM_OOB,
            }, // guarded -> safe
            // --- Non-positive or non-const capacities must never fire ---
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 301,
                src1: 5,
                src2: 9,
                imm: 0,
            }, // cap = 0 -> skip
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: 302,
                src1: 6,
                src2: 10,
                imm: 0,
            }, // cap = -4 -> skip
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_SIZE_LE,
                dst: 303,
                src1: 6,
                src2: 11,
                imm: 0,
            }, // cap = TOP -> skip
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        let mut scratch = SolverScratch::new();
        let res = solve_cfg(&blocks, &insts, 12, &[], 0, &mut scratch, None).expect("bounds ok");
        let fired_rules: Vec<u32> = scratch.hits().iter().map(|h| h.rule_id).collect();
        assert_eq!(fired_rules, vec![101, 104, 105, 106, 108, 201, 204, 205]);
        assert_eq!(res.hit_count, fired_rules.len());

        // Verify origin propagation for tainted dynamic hit (rule 106 -> origin inst 6)
        assert_eq!(scratch.hits()[3].origin_inst, 6);
        assert_eq!(scratch.hits()[3].taint_mask, BIT_HTTP_PARAM | HAZ_MEM_OOB);
        assert_eq!(scratch.hits()[3].charset_lo, u64::MAX);
        assert_eq!(scratch.hits()[3].charset_hi, u64::MAX);

        let oracle = oracle_solve_cfg(
            &blocks,
            &insts,
            12,
            &[],
            &[],
            0,
            256,
            1024,
            MapleFuncSummary::default(),
            false,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());
    }

    #[test]
    fn test_op_int_check_hit_cap_guard_sentinel() {
        let insts = [
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(0) as u64,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 11,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_NONZERO,
                dst: 22,
                src1: 0,
                src2: 0,
                imm: 0,
            },
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        // Guard-sentinel OOB test with hit_cap == 1
        let sentinel = MapleHit {
            rule_id: 0xDEAD_C0DE,
            inst_idx: 0x1111_2222,
            var_id: 0x3333_4444,
            origin_inst: 0x5555_6666,
            taint_mask: 0xAAAA_BBBB_CCCC_DDDD,
            sink_mask: 0x1234_5678_9ABC_DEF0,
            charset_lo: 0xF0E1_D2C3_B4A5_9687,
            charset_hi: 0x7869_5A4B_3C2D_1E0F,
        };
        let mut hits = vec![sentinel; 4];
        let mut in_states = vec![MapleSlot::default(); 1];
        let mut out_states = vec![MapleSlot::default(); 1];
        let mut origins = vec![MAPLE_NO_ORIGIN; 1];
        let mut reach = vec![0u8; 1];
        let mut ctx = MapleSolveCtx {
            abi_version: MAPLE_ABI_VERSION,
            num_blocks: 1,
            num_vars: 1,
            num_insts: insts.len() as u32,
            blocks: blocks.as_ptr(),
            insts: insts.as_ptr(),
            summaries: ptr::null(),
            num_summaries: 0,
            max_iters: 0,
            in_states: in_states.as_mut_ptr(),
            out_states: out_states.as_mut_ptr(),
            origins: origins.as_mut_ptr(),
            block_reach: reach.as_mut_ptr(),
            key_table: ptr::null_mut(),
            key_cap: 0,
            hit_cap: 1,
            hits: hits.as_mut_ptr(),
            hit_count: 0,
            iters_run: 0,
            out_summary: ptr::null_mut(),
            charset_masks: ptr::null(),
            num_charset_masks: 0,
            pad_v2: 0,
            reserved: 0,
        };
        assert_eq!(unsafe { maple_solve_cfg(&mut ctx) }, MAPLE_ERR_HIT_CAP);
        assert_eq!(ctx.hit_count, 1);
        assert_eq!(hits[0].rule_id, 11);
        for (i, h) in hits[1..].iter().enumerate() {
            assert_eq!(*h, sentinel, "OOB write at hit_cap+{i} in OP_INT_CHECK");
        }

        // Safe wrapper with hit_cap == 0 must return MAPLE_ERR_HIT_CAP,
        // while solve_cfg_summary_only (hits == NULL) must succeed.
        let mut scratch = SolverScratch::with_capacities(0, 0, 0, 0, 0);
        assert_eq!(
            solve_cfg(&blocks, &insts, 1, &[], 0, &mut scratch, None),
            Err(MAPLE_ERR_HIT_CAP)
        );
        let res = solve_cfg_summary_only(&blocks, &insts, 1, &[], 0, &mut scratch, None)
            .expect("summary_only ok");
        assert_eq!(res.hit_count, 0);
    }

    #[test]
    fn test_interproc_param_typestate_uaf_and_double_free() {
        let mut scratch = SolverScratch::new();

        // 1. Callee: `void free_helper(void* p) { free(p); }`
        //    v0 = param 0 (`param_tag_bit(0)`), OP_TYPESTATE(SET, v0, TS_FREED | HAZ_SQLI)
        //    Verify non-typestate bit HAZ_SQLI is masked out by ALL_TYPESTATE_BITS!
        let callee_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: param_tag_bit(0),
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: TS_FREED | HAZ_SQLI,
            },
        ];
        let callee_blocks = [MapleBlock {
            inst_start: 0,
            inst_len: callee_insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut callee_sum = MapleFuncSummary {
            num_params: 1,
            param_typestate_out: [0xFFFF; MAPLE_MAX_PARAMS], // stale garbage must be zeroed!
            ..MapleFuncSummary::default()
        };
        solve_cfg_summary_only(
            &callee_blocks,
            &callee_insts,
            1,
            &[],
            0,
            &mut scratch,
            Some(&mut callee_sum),
        )
        .expect("callee summary ok");
        assert_eq!(callee_sum.num_params, 1, "num_params must be preserved");
        assert_eq!(callee_sum.param_typestate_out[0], TS_FREED);
        for p in 1..MAPLE_MAX_PARAMS {
            assert_eq!(callee_sum.param_typestate_out[p], 0);
        }

        // 2. Caller across 2 CFG blocks:
        //    B0: v0 = alloc (TS_ALLOCATED); free_helper(v0);
        //    B1: deref(v0) -> TS_OP_CHECK(rule=416, TS_FREED) [UAF];
        //        free(v0)  -> TS_OP_CHECK(rule=415, TS_FREED) [Double-Free];
        let caller_insts = [
            // B0 (0..3)
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: TS_ALLOCATED,
            },
            MapleInst {
                op: OP_ARG,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: u16::MAX,
                src1: u16::MAX,
                src2: 0,
                imm: 0,
            },
            // B1 (3..5)
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 416,
                src1: 0,
                src2: 0,
                imm: TS_FREED,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 415,
                src1: 0,
                src2: 0,
                imm: TS_FREED,
            },
        ];
        let caller_blocks = [
            MapleBlock {
                inst_start: 0,
                inst_len: 3,
                succ_true: 1,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 3,
                inst_len: 2,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];
        let summaries = [callee_sum];
        let res = solve_cfg(
            &caller_blocks,
            &caller_insts,
            1,
            &summaries,
            0,
            &mut scratch,
            None,
        )
        .expect("caller solve ok");
        assert_eq!(res.hit_count, 2);
        assert_eq!(scratch.hits()[0].rule_id, 416); // UAF
        assert_eq!(scratch.hits()[0].taint_mask, TS_ALLOCATED | TS_FREED);
        assert_eq!(scratch.hits()[1].rule_id, 415); // Double-Free
        assert_eq!(scratch.hits()[1].taint_mask, TS_ALLOCATED | TS_FREED);

        let oracle = oracle_solve_cfg(
            &caller_blocks,
            &caller_insts,
            1,
            &summaries,
            &[],
            0,
            256,
            1024,
            MapleFuncSummary::default(),
            false,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());
        assert_eq!(scratch.out_states(), oracle.out_states.as_slice());
    }

    #[test]
    fn test_interproc_param_typestate_2hop_compose_and_direct() {
        // 1. Test 2-hop transitive composition via maple_compose_summaries:
        //    func 0 (`inner`): sets TS_FREED on param 0, TS_MAYBE_NULL on param 1
        //    func 1 (`mid`):   calls inner(mid_param_1, mid_param_3)
        //    func 2 (`outer`): calls mid(const, outer_param_2, const, outer_param_5)
        let mut sums = vec![MapleFuncSummary::default(); 3];
        sums[0].param_typestate_out[0] = TS_FREED;
        sums[0].param_typestate_out[1] = TS_MAYBE_NULL;

        let mut e_mid_inner = MapleSummaryEdge {
            caller_idx: 1,
            callee_idx: 0,
            ret_reaches_caller_ret: 0, // void helpers! Must still compose typestate!
            ..MapleSummaryEdge::default()
        };
        e_mid_inner.arg_param_map[0] = 1;
        e_mid_inner.arg_param_map[1] = 3;

        let mut e_outer_mid = MapleSummaryEdge {
            caller_idx: 2,
            callee_idx: 1,
            ret_reaches_caller_ret: 0,
            arg_sanitize_mask: ALL_INJECTION_HAZ, // must not mask typestate!
            ..MapleSummaryEdge::default()
        };
        e_outer_mid.arg_param_map[1] = 2;
        e_outer_mid.arg_param_map[3] = 5;

        // Place outer->mid BEFORE mid->inner to force multi-iteration fixed-point convergence!
        let edges = [e_outer_mid, e_mid_inner];
        let mut ref_sums = sums.clone();
        compose_summaries(&edges, &mut sums).expect("compose 2-hop typestate ok");
        assert_eq!(oracle_compose_summaries(&edges, &mut ref_sums), MAPLE_OK);
        assert_eq!(sums, ref_sums);

        assert_eq!(sums[1].param_typestate_out[1], TS_FREED);
        assert_eq!(sums[1].param_typestate_out[3], TS_MAYBE_NULL);
        assert_eq!(sums[2].param_typestate_out[2], TS_FREED);
        assert_eq!(sums[2].param_typestate_out[5], TS_MAYBE_NULL);

        // 2. Caller invokes `outer` (summary idx 2) passing `v1` as arg 2 and `v2` as arg 5,
        //    then checks UAF on `v1` and null-deref on `v2`!
        //    Also tag `v1` with `param_tag_bit(4)` to verify direct propagation into caller's `out_summary.param_typestate_out[4]`.
        let caller_insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: param_tag_bit(4),
            },
            MapleInst {
                op: OP_ARG,
                aux: 2,
                dst: 0,
                src1: 1,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_ARG,
                aux: 5,
                dst: 0,
                src1: 2,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: u16::MAX,
                src1: u16::MAX,
                src2: 0,
                imm: 2,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 416,
                src1: 1,
                src2: 0,
                imm: TS_FREED,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 476,
                src1: 2,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
        ];
        let caller_blocks = [MapleBlock {
            inst_start: 0,
            inst_len: caller_insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];
        let mut scratch = SolverScratch::new();
        let mut caller_sum = MapleFuncSummary::default();
        let res = solve_cfg(
            &caller_blocks,
            &caller_insts,
            3,
            &sums,
            0,
            &mut scratch,
            Some(&mut caller_sum),
        )
        .expect("caller 2-hop ok");
        assert_eq!(res.hit_count, 2);
        assert_eq!(scratch.hits()[0].rule_id, 416);
        assert_eq!(scratch.hits()[0].var_id, 1);
        assert_eq!(scratch.hits()[1].rule_id, 476);
        assert_eq!(scratch.hits()[1].var_id, 2);
        assert_eq!(scratch.hits()[1].origin_inst, 3); // callsite origin recorded when unset
        assert_eq!(caller_sum.param_typestate_out[4], TS_FREED);

        let oracle = oracle_solve_cfg(
            &caller_blocks,
            &caller_insts,
            3,
            &sums,
            &[],
            0,
            256,
            1024,
            MapleFuncSummary::default(),
            true,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());
        assert_eq!(caller_sum, oracle.out_summary);
    }

    #[test]
    fn test_call_summary_preserves_source_bits_on_return_and_receiver() {
        // Summary 0: helper propagates ONLY HAZ_SQLI on param 1 (sanitizes HAZ_XSS)
        //            and sets receiver field with HAZ_SQLI (no ALL_SOURCE_BITS in summary).
        let mut s_prop = MapleFuncSummary::default();
        s_prop.param_to_ret[1] = HAZ_SQLI;
        s_prop.param_to_receiver = HAZ_SQLI;

        // Summary 1: sanitizer clears all hazards on param 1 (param_to_ret[1] = 0),
        //            and receiver expects disjoint HAZ_CMDI -> contrib == 0 for both!
        let mut s_san = MapleFuncSummary::default();
        s_san.param_to_ret[1] = 0;
        s_san.param_to_receiver = HAZ_CMDI;

        let summaries = [s_prop, s_san];

        // Variables:
        // v0 = tainted arg: BIT_HTTP_COOKIE | HAZ_SQLI | HAZ_XSS | param_tag_bit(3)
        // v1 = ret from s_prop
        // v2 = recv for s_prop
        // v3 = ret from s_san
        // v4 = recv for s_san
        let insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_COOKIE | HAZ_SQLI | HAZ_XSS | param_tag_bit(3),
            },
            // Call 0: v1 = v2.helper(unused, v0)
            MapleInst {
                op: OP_ARG,
                aux: 1,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: 1,
                src1: 2,
                src2: 0,
                imm: 0,
            },
            // Call 1: v3 = v4.sanitize(unused, v0)
            MapleInst {
                op: OP_ARG,
                aux: 1,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: 3,
                src1: 4,
                src2: 0,
                imm: 1,
            },
            // Sinks: SQLi on v1 (ret) and v2 (recv) MUST fire with BIT_HTTP_COOKIE intact;
            //        XSS on v1/v2 and SQLi on v3/v4 MUST NOT fire.
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 891,
                src1: 1,
                src2: 0,
                imm: HAZ_SQLI,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 892,
                src1: 2,
                src2: 0,
                imm: HAZ_SQLI,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 893,
                src1: 1,
                src2: 0,
                imm: HAZ_XSS,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 894,
                src1: 3,
                src2: 0,
                imm: HAZ_SQLI,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 895,
                src1: 4,
                src2: 0,
                imm: HAZ_SQLI,
            },
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        let mut scratch = SolverScratch::new();
        let res = solve_cfg(&blocks, &insts, 5, &summaries, 0, &mut scratch, None)
            .expect("source preservation solve ok");

        let expected_prop = BIT_HTTP_COOKIE | HAZ_SQLI | param_tag_bit(3);
        assert_eq!(scratch.out_states()[1].taint, expected_prop);
        assert_eq!(scratch.out_states()[2].taint, expected_prop);
        assert_eq!(scratch.out_states()[3].taint, 0);
        assert_eq!(scratch.out_states()[4].taint, 0);

        assert_eq!(res.hit_count, 2);
        assert_eq!(scratch.hits()[0].rule_id, 891);
        assert_eq!(scratch.hits()[0].taint_mask, expected_prop);
        assert_ne!(scratch.hits()[0].taint_mask & ALL_SOURCE_BITS, 0);
        assert_eq!(scratch.hits()[1].rule_id, 892);
        assert_eq!(scratch.hits()[1].taint_mask, expected_prop);
        assert_ne!(scratch.hits()[1].taint_mask & ALL_SOURCE_BITS, 0);

        let oracle = oracle_solve_cfg(
            &blocks,
            &insts,
            5,
            &summaries,
            &[],
            0,
            256,
            1024,
            MapleFuncSummary::default(),
            false,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());
        assert_eq!(scratch.out_states(), oracle.out_states.as_slice());
    }

    #[test]
    fn test_op_int_check_i32_range_and_ts_ptr_offset() {
        assert_eq!(TS_PTR_OFFSET, 1u64 << 48);
        assert_eq!(TS_PTR_OFFSET & ALL_TYPESTATE_BITS, TS_PTR_OFFSET);

        // Variables:
        // v0 = i32::MIN (-2147483648) -> safe
        // v1 = i32::MAX (2147483647)  -> safe
        // v2 = i32::MAX + 1           -> FIRE (190)
        // v3 = i32::MIN - 1           -> FIRE (191)
        // v4 = CONST_TOP              -> safe
        // v5 = CONST_STR              -> safe
        // v6 = CONST_UNINIT           -> safe
        // v7 = 1                      -> safe
        // v8 = v1 + v7 (folded i32::MAX + 1) -> FIRE (192)
        // v9 = ptr with TS_PTR_OFFSET -> TS_OP_CHECK catches CWE-761 (761)
        let insts = [
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(i32::MIN as i64) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: pack_const_int(i32::MAX as i64) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: pack_const_int((i32::MAX as i64) + 1) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: pack_const_int((i32::MIN as i64) - 1) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 5,
                src1: 0,
                src2: 0,
                imm: pack_const_str(fnv1a_56(b"big")) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 7,
                src1: 0,
                src2: 0,
                imm: pack_const_int(1) as u64,
            },
            MapleInst {
                op: OP_CONST_BINOP,
                aux: BIN_ADD,
                dst: 8,
                src1: 1,
                src2: 7,
                imm: 0,
            },
            // Range checks (src2 = u16::MAX must be ignored!)
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 180,
                src1: 0,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 181,
                src1: 1,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 190,
                src1: 2,
                src2: u16::MAX,
                imm: 0x1234,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 191,
                src1: 3,
                src2: u16::MAX,
                imm: 0x5678,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 182,
                src1: 4,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 183,
                src1: 5,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 184,
                src1: 6,
                src2: u16::MAX,
                imm: 0,
            },
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_I32_RANGE,
                dst: 192,
                src1: 8,
                src2: u16::MAX,
                imm: 0,
            },
            // TS_PTR_OFFSET typestate check
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst: 9,
                src1: 0,
                src2: 0,
                imm: TS_ALLOCATED | TS_PTR_OFFSET,
            },
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 761,
                src1: 9,
                src2: 0,
                imm: TS_PTR_OFFSET,
            },
        ];
        let blocks = [MapleBlock {
            inst_start: 0,
            inst_len: insts.len() as u32,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }];

        let mut scratch = SolverScratch::new();
        let res = solve_cfg(&blocks, &insts, 10, &[], 0, &mut scratch, None).expect("i32 range ok");
        let rules: Vec<u32> = scratch.hits().iter().map(|h| h.rule_id).collect();
        assert_eq!(rules, vec![190, 191, 192, 761]);
        assert_eq!(res.hit_count, 4);
        assert_eq!(scratch.hits()[0].sink_mask, 0x1234);
        assert_eq!(scratch.hits()[1].sink_mask, 0x5678);

        let oracle = oracle_solve_cfg(
            &blocks,
            &insts,
            10,
            &[],
            &[],
            0,
            256,
            1024,
            MapleFuncSummary::default(),
            false,
        );
        assert_eq!(oracle.rc, MAPLE_OK);
        assert_eq!(scratch.hits(), oracle.hits.as_slice());

        // Guard-sentinel hit_cap overflow test on INT_CHECK_I32_RANGE
        let sentinel = MapleHit {
            rule_id: 0xCAFE_BABE,
            inst_idx: 0x1111_2222,
            var_id: 0x3333_4444,
            origin_inst: 0x5555_6666,
            taint_mask: 0xAAAA_BBBB_CCCC_DDDD,
            sink_mask: 0x1234_5678_9ABC_DEF0,
            charset_lo: 0xF0E1_D2C3_B4A5_9687,
            charset_hi: 0x7869_5A4B_3C2D_1E0F,
        };
        let mut hits = vec![sentinel; 4];
        let mut in_states = vec![MapleSlot::default(); 10];
        let mut out_states = vec![MapleSlot::default(); 10];
        let mut origins = vec![MAPLE_NO_ORIGIN; 10];
        let mut reach = vec![0u8; 1];
        let mut ctx = MapleSolveCtx {
            abi_version: MAPLE_ABI_VERSION,
            num_blocks: 1,
            num_vars: 10,
            num_insts: insts.len() as u32,
            blocks: blocks.as_ptr(),
            insts: insts.as_ptr(),
            summaries: ptr::null(),
            num_summaries: 0,
            max_iters: 0,
            in_states: in_states.as_mut_ptr(),
            out_states: out_states.as_mut_ptr(),
            origins: origins.as_mut_ptr(),
            block_reach: reach.as_mut_ptr(),
            key_table: ptr::null_mut(),
            key_cap: 0,
            hit_cap: 1,
            hits: hits.as_mut_ptr(),
            hit_count: 0,
            iters_run: 0,
            out_summary: ptr::null_mut(),
            charset_masks: ptr::null(),
            num_charset_masks: 0,
            pad_v2: 0,
            reserved: 0,
        };
        assert_eq!(unsafe { maple_solve_cfg(&mut ctx) }, MAPLE_ERR_HIT_CAP);
        assert_eq!(ctx.hit_count, 1);
        assert_eq!(hits[0].rule_id, 190);
        for (i, h) in hits[1..].iter().enumerate() {
            assert_eq!(
                *h, sentinel,
                "OOB write at hit_cap+{i} in INT_CHECK_I32_RANGE"
            );
        }
    }

    #[test]
    fn test_unresolved_call_summary_sets_const_top_and_preserves_taint() {
        // Pattern:
        //   int idx = -1;
        //   if (unknown_cond) { idx = external_call(); } // unresolved OP_CALL_SUMMARY
        //   if (idx == -1) return;
        //   sink(tainted); // MUST remain reachable (idx joined as CONST_TOP, not -1!)
        //
        // Also verify unresolved OP_CALL_SUMMARY on v4 preserves v4's taint/charset/origin
        // while overwriting only v4.val = CONST_TOP_VAL.
        let insts = [
            // B0 (0..5): v0 = -1, v1 = TOP (unknown cond), v3 = SOURCE(SQLI), v4 = SOURCE(XSS), v5 = -1
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: pack_const_int(-1) as u64,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | HAZ_SQLI,
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 4,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_HEADER | HAZ_XSS,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 5,
                src1: 0,
                src2: 0,
                imm: pack_const_int(-1) as u64,
            },
            // B1 (5..7): unresolved calls on v0 and v4
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: 0,
                src1: u16::MAX,
                src2: 0,
                imm: u32::MAX as u64,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 0,
                dst: 4,
                src1: u16::MAX,
                src2: 0,
                imm: u32::MAX as u64,
            },
            // B2 (7..9): v2 = (v0 == -1); BRANCH_CONST(v2) -> B3 (true: return) / B4 (false: sink)
            MapleInst {
                op: OP_CONST_BINOP,
                aux: BIN_EQ,
                dst: 2,
                src1: 0,
                src2: 5,
                imm: 0,
            },
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: 2,
                src2: 0,
                imm: 0,
            },
            // B3 (9..10): early return
            MapleInst {
                op: OP_NOP,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            // B4 (10..11): sink(v3, HAZ_SQLI)
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 89,
                src1: 3,
                src2: 0,
                imm: HAZ_SQLI,
            },
        ];
        let blocks = [
            MapleBlock {
                inst_start: 0,
                inst_len: 5,
                succ_true: 1,
                succ_false: 2,
            },
            MapleBlock {
                inst_start: 5,
                inst_len: 2,
                succ_true: 2,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 7,
                inst_len: 2,
                succ_true: 3,
                succ_false: 4,
            },
            MapleBlock {
                inst_start: 9,
                inst_len: 1,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 10,
                inst_len: 1,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];

        // Test BOTH summaries == NULL (&[]) AND non-empty summaries with sid >= num_summaries!
        let dummy_sum = [MapleFuncSummary::default()];
        for summaries in [&[][..], &dummy_sum[..]] {
            let mut scratch = SolverScratch::new();
            let res = solve_cfg(&blocks, &insts, 6, summaries, 0, &mut scratch, None)
                .expect("unresolved call solve ok");

            // B2 in_states[v0] must be CONST_TOP_VAL (join of -1 and CONST_TOP_VAL)
            assert_eq!(scratch.in_states()[2 * 6].val, CONST_TOP_VAL);
            // B4 must be reachable and sink 89 must fire!
            assert_eq!(scratch.block_reach()[4], 1);
            assert_eq!(res.hit_count, 1);
            assert_eq!(scratch.hits()[0].rule_id, 89);

            // v4 in B1 must preserve taint, charset, and origin while having val == CONST_TOP_VAL
            let v4_b1 = scratch.out_states()[6 + 4];
            assert_eq!(v4_b1.val, CONST_TOP_VAL);
            assert_eq!(v4_b1.taint, BIT_HTTP_HEADER | HAZ_XSS);
            assert_eq!(v4_b1.charset, MapleCharSet128::ALL);
            assert_eq!(scratch.origins()[4], 3);

            let oracle = oracle_solve_cfg(
                &blocks,
                &insts,
                6,
                summaries,
                &[],
                0,
                256,
                1024,
                MapleFuncSummary::default(),
                false,
            );
            assert_eq!(oracle.rc, MAPLE_OK);
            assert_eq!(scratch.hits(), oracle.hits.as_slice());
            assert_eq!(scratch.in_states(), oracle.in_states.as_slice());
            assert_eq!(scratch.out_states(), oracle.out_states.as_slice());
            assert_eq!(scratch.block_reach(), oracle.block_reach.as_slice());
        }
    }

    #[test]
    fn solver_scratch_post_solve_slot_accessors_exact_charset_and_reachability() {
        let mut scratch = SolverScratch::new();
        // Before any solve, all accessors safely report unreachable / None.
        assert!(!scratch.block_is_reachable(0));
        assert_eq!(scratch.block_out_slot(0, 0), None);
        assert_eq!(scratch.var_origin(0), None);
        assert_eq!(scratch.var_slot_joined_reachable(0), None);

        let masks = [
            MapleCharSet128::digits(),
            MapleCharSet128::after_html_escape(),
            MapleCharSet128::alpha(),
        ];

        // B0: v0 = SOURCE(SQLI), v1 = SOURCE(XSS), v2 = CONST_INT(1), BRANCH_CONST(v2) -> B1 / B2(dead)
        // B1 (reachable): v0 = CHARSET_INTERSECT(v0, digits), v1 = CHARSET_INTERSECT(v1, after_html_escape)
        // B2 (unreachable): v0 = CHARSET_INTERSECT(v0, alpha), v3 = SOURCE(CMDI)
        let insts = [
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_PARAM | HAZ_SQLI,
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 1,
                src1: 0,
                src2: 0,
                imm: BIT_HTTP_HEADER | HAZ_XSS,
            },
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: pack_const_int(1) as u64,
            },
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: 2,
                src2: 0,
                imm: 0,
            },
            // B1 (4..6)
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0, // digits
            },
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 1,
                src1: 1,
                src2: 0,
                imm: 1, // after_html_escape
            },
            // B2 (6..8) - dead branch
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 2, // alpha
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 3,
                src1: 0,
                src2: 0,
                imm: BIT_CLI_ARG | HAZ_CMDI,
            },
        ];

        let blocks = [
            MapleBlock {
                inst_start: 0,
                inst_len: 4,
                succ_true: 1,
                succ_false: 2,
            },
            MapleBlock {
                inst_start: 4,
                inst_len: 2,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
            MapleBlock {
                inst_start: 6,
                inst_len: 2,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            },
        ];

        let res = solve_cfg_with_masks(&blocks, &insts, 4, &[], &masks, 0, &mut scratch, None)
            .expect("solve_cfg_with_masks ok");
        assert_eq!(res.reachable_blocks, 2);

        // Reachability checks (including out-of-bounds)
        assert!(scratch.block_is_reachable(0));
        assert!(scratch.block_is_reachable(1));
        assert!(!scratch.block_is_reachable(2));
        assert!(!scratch.block_is_reachable(3));
        assert!(!scratch.block_is_reachable(usize::MAX));

        // Exact per-block exit slots
        let b0_v0 = scratch.block_out_slot(0, 0).expect("B0 v0 exists");
        assert_eq!(b0_v0.taint, BIT_HTTP_PARAM | HAZ_SQLI);
        assert_eq!(b0_v0.charset, MapleCharSet128::ALL);

        let b1_v0 = scratch.block_out_slot(1, 0).expect("B1 v0 exists");
        assert_eq!(b1_v0.taint, BIT_HTTP_PARAM | HAZ_SQLI);
        assert_eq!(b1_v0.charset, MapleCharSet128::digits());

        let b1_v1 = scratch.block_out_slot(1, 1).expect("B1 v1 exists");
        assert_eq!(b1_v1.taint, BIT_HTTP_HEADER | HAZ_XSS);
        assert_eq!(b1_v1.charset, MapleCharSet128::after_html_escape());

        let b1_v2 = scratch.block_out_slot(1, 2).expect("B1 v2 exists");
        assert_eq!(b1_v2.taint, 0);
        assert_eq!(b1_v2.val, pack_const_int(1));

        // Out-of-bounds block/var returns None
        assert_eq!(scratch.block_out_slot(3, 0), None);
        assert_eq!(scratch.block_out_slot(0, 4), None);
        assert_eq!(scratch.block_out_slot(usize::MAX, 0), None);

        // Origins
        assert_eq!(scratch.var_origin(0), Some(0));
        assert_eq!(scratch.var_origin(1), Some(1));
        assert_eq!(scratch.var_origin(2), Some(MAPLE_NO_ORIGIN));
        assert_eq!(scratch.var_origin(3), Some(MAPLE_NO_ORIGIN));
        assert_eq!(scratch.var_origin(4), None);

        // Joined across reachable blocks only (excludes dead B2!)
        let joined_v0 = scratch
            .var_slot_joined_reachable(0)
            .expect("v0 joined exists");
        assert_eq!(joined_v0.taint, BIT_HTTP_PARAM | HAZ_SQLI);
        // B0 had ALL and B1 had digits -> join is ALL
        assert_eq!(joined_v0.charset, MapleCharSet128::ALL);

        let joined_v2 = scratch
            .var_slot_joined_reachable(2)
            .expect("v2 joined exists");
        assert_eq!(joined_v2.taint, 0);
        assert_eq!(joined_v2.val, pack_const_int(1));

        // v3 is only tainted in unreachable B2 -> joined across reachable blocks stays clean!
        let joined_v3 = scratch
            .var_slot_joined_reachable(3)
            .expect("v3 joined exists");
        assert_eq!(joined_v3.taint, 0);
        assert_eq!(joined_v3.charset, MapleCharSet128::EMPTY);

        assert_eq!(scratch.var_slot_joined_reachable(4), None);
    }

    #[test]
    fn test_must_free_exit_blocks_and_conditional_edges() {
        let mut scratch = SolverScratch::new();

        // Helper to solve and assert exact parity with Rust reference oracle
        let mut run_and_check = |blocks: &[MapleBlock],
                                 insts: &[MapleInst],
                                 num_vars: usize,
                                 summaries: &[MapleFuncSummary]|
         -> MapleFuncSummary {
            let mut sum_asm = MapleFuncSummary {
                num_params: 2,
                param_typestate_out: [u64::MAX; MAPLE_MAX_PARAMS],
                ..MapleFuncSummary::default()
            };
            solve_cfg_summary_only(
                blocks,
                insts,
                num_vars,
                summaries,
                0,
                &mut scratch,
                Some(&mut sum_asm),
            )
            .expect("solve_cfg ok");
            let oracle = oracle_solve_cfg(
                blocks,
                insts,
                num_vars,
                summaries,
                &[],
                0,
                256,
                1024,
                MapleFuncSummary {
                    num_params: 2,
                    param_typestate_out: [u64::MAX; MAPLE_MAX_PARAMS],
                    ..MapleFuncSummary::default()
                },
                true,
            );
            assert_eq!(oracle.rc, MAPLE_OK);
            assert_eq!(sum_asm, oracle.out_summary);
            sum_asm
        };

        // 1. Unconditional `void my_free(void *p) { free(p); }` -> MUST set TS_FREED on param 0
        {
            let insts = [
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
            ];
            let blocks = [MapleBlock {
                inst_start: 0,
                inst_len: 2,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            }];
            let s = run_and_check(&blocks, &insts, 1, &[]);
            assert_eq!(s.param_typestate_out[0], TS_FREED);
        }

        // 2. Null-guarded `void safe_free(void *p) { if (!p) return; free(p); }`
        //    B0: param 0; branch -> B1 (trivial void early-return with C TS_ALLOCATED clear guard) / B2 (free(p))
        {
            let insts = [
                // B0 (0..2)
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: 1,
                    src2: 0,
                    imm: 0,
                },
                // B1 (2..5): C null-branch guard + void `return;`
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_ALLOCATED,
                },
                MapleInst {
                    op: OP_KILL,
                    aux: 0,
                    dst: 2,
                    src1: 0,
                    src2: 0,
                    imm: CONST_TOP_VAL as u64,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
                // B2 (5..6): free(p)
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
            ];
            let blocks = [
                MapleBlock {
                    inst_start: 0,
                    inst_len: 2,
                    succ_true: 1,
                    succ_false: 2,
                },
                MapleBlock {
                    inst_start: 2,
                    inst_len: 3,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
                MapleBlock {
                    inst_start: 5,
                    inst_len: 1,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
            ];
            let s = run_and_check(&blocks, &insts, 3, &[]);
            assert_eq!(s.param_typestate_out[0], TS_FREED);
        }

        // 3. Bare 2-inst void early-return (without leading guard): still skipped -> TS_FREED set
        {
            let insts = [
                // B0 (0..2)
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: 1,
                    src2: 0,
                    imm: 0,
                },
                // B1 (2..4): bare `return;`
                MapleInst {
                    op: OP_KILL,
                    aux: 0,
                    dst: 2,
                    src1: 0,
                    src2: 0,
                    imm: CONST_TOP_VAL as u64,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
                // B2 (4..5): free(p)
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
            ];
            let blocks = [
                MapleBlock {
                    inst_start: 0,
                    inst_len: 2,
                    succ_true: 1,
                    succ_false: 2,
                },
                MapleBlock {
                    inst_start: 2,
                    inst_len: 2,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
                MapleBlock {
                    inst_start: 4,
                    inst_len: 1,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
            ];
            let s = run_and_check(&blocks, &insts, 3, &[]);
            assert_eq!(s.param_typestate_out[0], TS_FREED);
        }

        // 4. Error-branch `int process(void *p) { if (err) { free(p); return -1; } return 0; }`
        //    MUST NOT set TS_FREED! (Also verify non-TS_FREED bit TS_PTR_OFFSET still propagates!)
        {
            let insts = [
                // B0 (0..2)
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: 1,
                    src2: 0,
                    imm: 0,
                },
                // B1 (2..5): error path frees p and sets TS_PTR_OFFSET, returns -1
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED | TS_PTR_OFFSET,
                },
                MapleInst {
                    op: OP_KILL,
                    aux: 0,
                    dst: 2,
                    src1: 0,
                    src2: 0,
                    imm: pack_const_int(-1) as u64,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
                // B2 (5..7): success path returns 0 without freeing p
                MapleInst {
                    op: OP_KILL,
                    aux: 0,
                    dst: 2,
                    src1: 0,
                    src2: 0,
                    imm: pack_const_int(0) as u64,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
            ];
            let blocks = [
                MapleBlock {
                    inst_start: 0,
                    inst_len: 2,
                    succ_true: 1,
                    succ_false: 2,
                },
                MapleBlock {
                    inst_start: 2,
                    inst_len: 3,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
                MapleBlock {
                    inst_start: 5,
                    inst_len: 2,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
            ];
            let s = run_and_check(&blocks, &insts, 3, &[]);
            assert_eq!(s.param_typestate_out[0] & TS_FREED, 0);
            assert_eq!(s.param_typestate_out[0], TS_PTR_OFFSET);
        }

        // 5. External macro return `if (err) { free(p); return ERR_CODE; } return OK_CODE;`
        //    B2 has 1-inst `OP_RETURN(v2)` (uninit identifier): MUST NOT be skipped -> TS_FREED cleared!
        {
            let insts = [
                // B0 (0..2)
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: 1,
                    src2: 0,
                    imm: 0,
                },
                // B1 (2..4): free(p); return ERR_CODE;
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
                // B2 (4..5): return OK_CODE;
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 3,
                    src2: 0,
                    imm: 0,
                },
            ];
            let blocks = [
                MapleBlock {
                    inst_start: 0,
                    inst_len: 2,
                    succ_true: 1,
                    succ_false: 2,
                },
                MapleBlock {
                    inst_start: 2,
                    inst_len: 2,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
                MapleBlock {
                    inst_start: 4,
                    inst_len: 1,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
            ];
            let s = run_and_check(&blocks, &insts, 4, &[]);
            assert_eq!(s.param_typestate_out[0], 0);
        }

        // 6. Void conditional free with empty fallthrough `void f(int err, void *p) { if (err) { free(p); return; } }`
        //    B2 is empty fallthrough exit -> MUST NOT set TS_FREED!
        {
            let insts = [
                // B0 (0..2)
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: 1,
                    src2: 0,
                    imm: 0,
                },
                // B1 (2..5): free(p); return;
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
                MapleInst {
                    op: OP_KILL,
                    aux: 0,
                    dst: 2,
                    src1: 0,
                    src2: 0,
                    imm: CONST_TOP_VAL as u64,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
            ];
            let blocks = [
                MapleBlock {
                    inst_start: 0,
                    inst_len: 2,
                    succ_true: 1,
                    succ_false: 2,
                },
                MapleBlock {
                    inst_start: 2,
                    inst_len: 3,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
                MapleBlock {
                    inst_start: 5,
                    inst_len: 0,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
            ];
            let s = run_and_check(&blocks, &insts, 3, &[]);
            assert_eq!(s.param_typestate_out[0], 0);
        }

        // 7. Reallocation clears TS_FREED before exit -> MUST NOT set TS_FREED!
        {
            let insts = [
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
            ];
            let blocks = [MapleBlock {
                inst_start: 0,
                inst_len: 3,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            }];
            let s = run_and_check(&blocks, &insts, 1, &[]);
            assert_eq!(s.param_typestate_out[0], 0);
        }

        // 8. Multi-param selectivity via callee summary:
        //    param 0 freed unconditionally in B0; param 1 freed only via callee on B1 (not B2)
        {
            let mut free_sum = MapleFuncSummary::default();
            free_sum.param_typestate_out[0] = TS_FREED | TS_MAYBE_NULL;
            let insts = [
                // B0 (0..5): seed p0, p1; free(p0); branch
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(0),
                },
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: 1,
                    src1: 0,
                    src2: 0,
                    imm: param_tag_bit(1),
                },
                MapleInst {
                    op: OP_ARG,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: 0,
                },
                MapleInst {
                    op: OP_CALL_SUMMARY,
                    aux: 0,
                    dst: u16::MAX,
                    src1: u16::MAX,
                    src2: 0,
                    imm: 0,
                },
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: 2,
                    src2: 0,
                    imm: 0,
                },
                // B1 (5..7): free(p1)
                MapleInst {
                    op: OP_ARG,
                    aux: 0,
                    dst: 0,
                    src1: 1,
                    src2: 0,
                    imm: 0,
                },
                MapleInst {
                    op: OP_CALL_SUMMARY,
                    aux: 0,
                    dst: u16::MAX,
                    src1: u16::MAX,
                    src2: 0,
                    imm: 0,
                },
                // B2 (7..9): return 0 (p0 already freed, p1 NOT freed)
                MapleInst {
                    op: OP_KILL,
                    aux: 0,
                    dst: 3,
                    src1: 0,
                    src2: 0,
                    imm: pack_const_int(0) as u64,
                },
                MapleInst {
                    op: OP_RETURN,
                    aux: 0,
                    dst: 0,
                    src1: 3,
                    src2: 0,
                    imm: 0,
                },
            ];
            let blocks = [
                MapleBlock {
                    inst_start: 0,
                    inst_len: 5,
                    succ_true: 1,
                    succ_false: 2,
                },
                MapleBlock {
                    inst_start: 5,
                    inst_len: 2,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
                MapleBlock {
                    inst_start: 7,
                    inst_len: 2,
                    succ_true: MAPLE_NO_BLOCK,
                    succ_false: MAPLE_NO_BLOCK,
                },
            ];
            let s = run_and_check(&blocks, &insts, 4, &[free_sum]);
            assert_eq!(s.param_typestate_out[0], TS_FREED | TS_MAYBE_NULL);
            assert_eq!(s.param_typestate_out[1], TS_MAYBE_NULL);
        }

        // 9. `maple_compose_summaries` with EDGE_FLAG_CONDITIONAL_CALL:
        //    - Conditional edge suppresses TS_FREED while preserving other typestate bits
        //    - Unconditional edge (pad == 0) propagates TS_FREED and all other typestate bits
        {
            let mut sums = vec![MapleFuncSummary::default(); 3];
            sums[0].param_typestate_out[0] = TS_FREED | TS_MAYBE_NULL | TS_PTR_OFFSET;

            let mut e_cond = MapleSummaryEdge {
                caller_idx: 1,
                callee_idx: 0,
                pad: EDGE_FLAG_CONDITIONAL_CALL,
                ..MapleSummaryEdge::default()
            };
            e_cond.arg_param_map[0] = 0;

            let mut e_uncond = MapleSummaryEdge {
                caller_idx: 2,
                callee_idx: 0,
                pad: 0,
                ..MapleSummaryEdge::default()
            };
            e_uncond.arg_param_map[0] = 1;

            let edges = [e_cond, e_uncond];
            let mut ref_sums = sums.clone();
            compose_summaries(&edges, &mut sums).expect("compose conditional edge ok");
            assert_eq!(oracle_compose_summaries(&edges, &mut ref_sums), MAPLE_OK);
            assert_eq!(sums, ref_sums);

            assert_eq!(sums[1].param_typestate_out[0] & TS_FREED, 0);
            assert_eq!(
                sums[1].param_typestate_out[0],
                TS_MAYBE_NULL | TS_PTR_OFFSET
            );
            assert_eq!(
                sums[2].param_typestate_out[1],
                TS_FREED | TS_MAYBE_NULL | TS_PTR_OFFSET
            );
        }
    }
}
