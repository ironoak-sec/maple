//! Safe Rust host bindings for Maple's hand-written AArch64 NEON (`asm/aarch64.S`)
//! and x86_64 SSE2 (`asm/x86_64.S`) assembly SAST runtime.
//!
//! This crate is the ONLY crate in the Maple workspace permitted to contain `unsafe`,
//! strictly scoped to the four audited `extern "C"` assembly entrypoints.

use core::mem::{align_of, offset_of, size_of};
use core::ptr;

pub use maple_abi::*;

// -----------------------------------------------------------------------------
// Compile-time C-ABI layout parity assertions (synchronized with include/maple.h
// and asm/{aarch64,x86_64}.S)
// -----------------------------------------------------------------------------

const _: () = {
    // MapleSlot
    assert!(size_of::<MapleSlot>() == 16);
    assert!(align_of::<MapleSlot>() == 16);
    assert!(offset_of!(MapleSlot, taint) == 0);
    assert!(offset_of!(MapleSlot, val) == 8);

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
    assert!(size_of::<MapleKeyEntry>() == 24);
    assert!(align_of::<MapleKeyEntry>() == 8);
    assert!(offset_of!(MapleKeyEntry, obj_id) == 0);
    assert!(offset_of!(MapleKeyEntry, occupied) == 4);
    assert!(offset_of!(MapleKeyEntry, key_hash) == 8);
    assert!(offset_of!(MapleKeyEntry, taint) == 16);

    // MapleHit
    assert!(size_of::<MapleHit>() == 32);
    assert!(align_of::<MapleHit>() == 8);
    assert!(offset_of!(MapleHit, rule_id) == 0);
    assert!(offset_of!(MapleHit, inst_idx) == 4);
    assert!(offset_of!(MapleHit, var_id) == 8);
    assert!(offset_of!(MapleHit, origin_inst) == 12);
    assert!(offset_of!(MapleHit, taint_mask) == 16);
    assert!(offset_of!(MapleHit, sink_mask) == 24);

    // MapleFuncSummary
    assert!(size_of::<MapleFuncSummary>() == 192);
    assert!(align_of::<MapleFuncSummary>() == 8);
    assert!(offset_of!(MapleFuncSummary, param_to_ret) == 0);
    assert!(offset_of!(MapleFuncSummary, param_to_sink) == 64);
    assert!(offset_of!(MapleFuncSummary, sink_rule_id) == 128);
    assert!(offset_of!(MapleFuncSummary, ret_sources) == 160);
    assert!(offset_of!(MapleFuncSummary, guard_clear_mask) == 168);
    assert!(offset_of!(MapleFuncSummary, param_to_receiver) == 176);
    assert!(offset_of!(MapleFuncSummary, flags) == 184);
    assert!(offset_of!(MapleFuncSummary, num_params) == 188);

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
    assert!(size_of::<MapleSolveCtx>() == 128);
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
    assert!(offset_of!(MapleSolveCtx, reserved) == 120);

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
}

/// Summary statistics returned by `solve_cfg`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SolveResult {
    pub iters_run: u32,
    pub hit_count: usize,
    pub reachable_blocks: usize,
}

/// Solves a function CFG using Maple's hand-written assembly 128-bit dual-lane
/// fixed-point solver (`maple_solve_cfg`), collecting security hits into `scratch`.
///
/// If `scratch` has `hit_cap == 0`, any firing sink returns `Err(MAPLE_ERR_HIT_CAP)`
/// rather than silently dropping hits; use [`solve_cfg_summary_only`] when only
/// extracting function summaries without hit collection.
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
    solve_cfg_inner(
        blocks,
        insts,
        num_vars,
        summaries,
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
    solve_cfg_inner(
        blocks,
        insts,
        num_vars,
        summaries,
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
    max_iters: u32,
    scratch: &mut SolverScratch,
    out_summary: Option<&mut MapleFuncSummary>,
    collect_hits: bool,
) -> Result<SolveResult, i32> {
    let num_blocks = u32::try_from(blocks.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_vars_u32 = u32::try_from(num_vars).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_insts = u32::try_from(insts.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
    let num_summaries = u32::try_from(summaries.len()).map_err(|_| MAPLE_ERR_BAD_CFG)?;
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
                        let o1 = st.origins[src1];
                        let o2 = st.origins[src2];
                        st.out_states[base + dst].taint = t1 | t2;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        st.origins[dst] = if t1 != 0 { o1 } else { o2 };
                    }
                    OP_SANITIZE => {
                        if dst >= num_vars || src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let t = st.out_states[base + src1].taint & !inst.imm;
                        let o = st.origins[src1];
                        st.out_states[base + dst].taint = t;
                        st.out_states[base + dst].val = CONST_TOP_VAL;
                        st.origins[dst] = if t != 0 { o } else { MAPLE_NO_ORIGIN };
                    }
                    OP_KILL => {
                        if dst >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        st.out_states[base + dst].taint = 0;
                        st.out_states[base + dst].val = inst.imm as i64;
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
                    }
                    OP_STORE_KEY => {
                        if dst >= num_vars || src2 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        let val_taint = st.out_states[base + src2].taint;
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
                                    if val_taint != 0 {
                                        key_changed = true;
                                    }
                                    stored = true;
                                    break;
                                } else if e.obj_id == dst as u32 && e.key_hash == kh {
                                    let new_taint = e.taint | val_taint;
                                    if new_taint != e.taint {
                                        e.taint = new_taint;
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
                        let mut found_taint = None;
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
                                    found_taint = Some(e.taint);
                                    break;
                                }
                                idx += 1;
                                if idx >= st.key_table.len() {
                                    idx = 0;
                                }
                            }
                        }
                        let loaded_taint = found_taint.unwrap_or(st.out_states[base + src1].taint);
                        st.out_states[base + dst].taint = loaded_taint;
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
                        }
                    }
                    OP_CALL_SUMMARY => {
                        let sid = inst.imm as u32 as usize;
                        if sid < summaries.len() {
                            let s = &summaries[sid];
                            if final_pass {
                                for p in 0..MAPLE_MAX_PARAMS {
                                    let at = arg_slots[p].taint;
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
                            for p in 0..MAPLE_MAX_PARAMS {
                                let at = arg_slots[p].taint;
                                let contrib = at & s.param_to_ret[p];
                                if contrib != 0 {
                                    ret_taint |= contrib | (at & PARAM_TAG_MASK);
                                    if ret_orig == MAPLE_NO_ORIGIN {
                                        ret_orig = arg_origins[p];
                                    }
                                }
                            }
                            if dst < num_vars {
                                st.out_states[base + dst].taint = ret_taint;
                                st.out_states[base + dst].val = CONST_TOP_VAL;
                                st.origins[dst] = ret_orig;
                            }
                            if s.param_to_receiver != 0 && src1 < num_vars {
                                for slot in &arg_slots {
                                    st.out_states[base + src1].taint |=
                                        slot.taint & s.param_to_receiver;
                                }
                            }
                        }
                        arg_slots = [MapleSlot::default(); MAPLE_MAX_PARAMS];
                        arg_origins = [MAPLE_NO_ORIGIN; MAPLE_MAX_PARAMS];
                    }
                    OP_RETURN => {
                        if src1 >= num_vars {
                            return Err(MAPLE_ERR_BAD_CFG);
                        }
                        if final_pass && use_out_summary {
                            let t = st.out_states[base + src1].taint;
                            let pbits = t >> PARAM_TAG_SHIFT;
                            let payload = t & !PARAM_TAG_MASK;
                            if pbits == 0 || (t & ALL_SOURCE_BITS) != 0 {
                                st.out_summary.ret_sources |= payload;
                            }
                            if pbits != 0 {
                                for p in 0..MAPLE_MAX_PARAMS {
                                    if (pbits & (1u64 << p)) != 0 {
                                        st.out_summary.param_to_ret[p] |= payload;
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
                if new_taint != in_s.taint || new_val != in_s.val {
                    st.in_states[dst_base + v] = MapleSlot {
                        taint: new_taint,
                        val: new_val,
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
                    pad: 0,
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
                }
            }

            let mut insts = Vec::new();
            let mut blocks = Vec::with_capacity(num_blocks);

            for b in 0..num_blocks {
                let start = insts.len() as u32;
                let len = rng.gen_range(12);
                for _ in 0..len {
                    let op = rng.gen_range(16) as u8;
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
                            let mut mask =
                                (1u64 << (16 + rng.gen_range(8))) | (1u64 << rng.gen_range(8));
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
                            let mask = 1u64 << (16 + rng.gen_range(8));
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
                            let imm = match rng.gen_range(4) {
                                0 => {
                                    let v = (rng.next_u64() as i64 % 31) - 15;
                                    pack_const_int(v) as u64
                                }
                                1 => pack_const_str(key_pool[rng.gen_range(key_pool.len())]) as u64,
                                2 => CONST_TOP_VAL as u64,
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
                            let mask = 1u64 << (16 + rng.gen_range(8));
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
            let asm_res = solve_cfg(
                &blocks,
                &insts,
                num_vars,
                &summaries,
                max_iters,
                &mut scratch,
                Some(&mut asm_sum),
            );
            let oracle = oracle_solve_cfg(
                &blocks,
                &insts,
                num_vars,
                &summaries,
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
}
