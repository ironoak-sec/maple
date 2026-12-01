# Maple Assembly Runtime ABI (`MAPLE_ABI_VERSION = 1`)

This document specifies the exact C-ABI contract between Maple's Rust host (`crates/maple-runtime`) and the hand-written assembly kernels (`crates/maple-runtime/asm/aarch64.S` and `crates/maple-runtime/asm/x86_64.S`).

## Hard Invariants

1. **Zero Heap Allocations:** None of the assembly entrypoints allocate memory or invoke libc. All state buffers (`in_states`, `out_states`, `origins`, `block_reach`, `key_table`, `hits`, `out_offsets`) are caller-owned and bounds-checked.
2. **Strict Capacity Enforcement:** Any write that would exceed `hit_cap` or `cap` aborts immediately with `MAPLE_ERR_HIT_CAP` (`-3`) or `MAPLE_ERR_LINE_CAP` (`-4`) without writing past the buffer boundary.
3. **Architecture Parity:** AArch64 (Mach-O & ELF) and x86_64 (SysV Mach-O/ELF + Win64 COFF thunks) implement identical bit-for-bit semantics, verified against the test-only Rust reference oracle on randomized cyclic CFGs.
4. **`#![forbid(unsafe_code)]` Outside `maple-runtime`:** Only `crates/maple-runtime` contains `unsafe` FFI calls to these four symbols.

## Struct Sizes & Field Offsets

| Struct | Size | Alignment | Key Offsets |
| :--- | :---: | :---: | :--- |
| `MapleSlot` | 16 B | 16 B | `taint @ 0`, `val @ 8` |
| `MapleInst` | 16 B | 8 B | `op @ 0`, `aux @ 1`, `dst @ 2`, `src1 @ 4`, `src2 @ 6`, `imm @ 8` |
| `MapleBlock` | 16 B | 4 B | `inst_start @ 0`, `inst_len @ 4`, `succ_true @ 8`, `succ_false @ 12` |
| `MapleKeyEntry` | 24 B | 8 B | `obj_id @ 0`, `occupied @ 4`, `key_hash @ 8`, `taint @ 16` |
| `MapleHit` | 32 B | 8 B | `rule_id @ 0`, `inst_idx @ 4`, `var_id @ 8`, `origin_inst @ 12`, `taint_mask @ 16`, `sink_mask @ 24` |
| `MapleFuncSummary` | 192 B | 8 B | `param_to_ret @ 0`, `param_to_sink @ 64`, `sink_rule_id @ 128`, `ret_sources @ 160`, `guard_clear_mask @ 168`, `param_to_receiver @ 176`, `flags @ 184`, `num_params @ 188` |
| `MapleSummaryEdge` | 32 B | 8 B | `caller_idx @ 0`, `callee_idx @ 4`, `arg_param_map @ 8`, `ret_reaches_caller_ret @ 16`, `arg_sanitize_mask @ 24` |
| `MapleSolveCtx` | 128 B | 8 B | `abi_version @ 0`, `num_blocks @ 4`, `num_vars @ 8`, `num_insts @ 12`, `blocks @ 16`, `insts @ 24`, `summaries @ 32`, `num_summaries @ 40`, `max_iters @ 44`, `in_states @ 48`, `out_states @ 56`, `origins @ 64`, `block_reach @ 72`, `key_table @ 80`, `key_cap @ 88`, `hit_cap @ 92`, `hits @ 96`, `hit_count @ 104`, `iters_run @ 108`, `out_summary @ 112`, `reserved @ 120` |
| `MapleNeedle` | 16 B | 4 B | `bytes @ 0`, `len @ 8`, `bit_index @ 9`, `flags @ 10` |

## Canonical `MapleInst` Operand Layouts

| Opcode | Value | `aux` | `dst` | `src1` | `src2` | `imm` | Semantics |
| :--- | :---: | :--- | :--- | :--- | :--- | :--- | :--- |
| `OP_NOP` | 0 | `0` | `0` | `0` | `0` | `0` | No-op |
| `OP_SOURCE` | 1 | `0` | `var` | `0` | `0` | `taint_mask` | `out[dst].taint \|= imm; out[dst].val = CONST_TOP` |
| `OP_COPY` | 2 | `0` | `dst` | `src` | `0` | `0` | `out[dst] = out[src]` |
| `OP_MERGE` | 3 | `0` | `dst` | `lhs` | `rhs` | `0` | `out[dst].taint = out[lhs].taint \| out[rhs].taint; val = CONST_TOP` |
| `OP_SANITIZE` | 4 | `0` | `dst` | `src` | `0` | `clear_mask` | `out[dst].taint = out[src].taint & ~imm; val = CONST_TOP` |
| `OP_KILL` | 5 | `0` | `dst` | `0` | `0` | `packed_val` | `out[dst].taint = 0; out[dst].val = imm` |
| `OP_CONST_BINOP` | 6 | `BIN_*` | `dst` | `lhs` | `rhs` | `0` | Fold 56-bit signed `CONST_INT` / `CONST_STR` eq/ne + OR taint |
| `OP_BRANCH_CONST` | 7 | `0` | `0` | `cond` | `0` | `0` | Prune infeasible CFG edge when `cond` is `CONST_INT` |
| `OP_GUARD_SANITIZE` | 8 | `0` | `0` | `var` | `0` | `clear_mask` | `out[src1].taint &= ~imm` |
| `OP_STORE_KEY` | 9 | `1=static, 0=dyn` | `obj` | `key_var` (dyn) | `val_var` | `key_hash` (static) | Monotonic join (`\|=`) into `(obj, key_hash)` slot in `key_table` |
| `OP_LOAD_KEY` | 10 | `1=static, 0=dyn` | `dst` | `obj` | `key_var` (dyn) | `key_hash` (static) | Load `(obj, key_hash)` slot or conservative `out[obj].taint` |
| `OP_SINK` | 11 | `0` | `rule_id` | `var` | `0` | `sink_mask` | Emit `MapleHit` + update `out_summary.param_to_sink` if `(taint & imm) != 0` |
| `OP_CALL_SUMMARY` | 12 | `0` | `ret_var` | `recv_var` (`0xFFFF`=none) | `0` | `summary_idx` | Apply `summaries[imm]` across `arg_slots[0..8]` |
| `OP_ARG` | 13 | `arg_idx (0..7)` | `0` | `var` | `0` | `0` | Stage `arg_slots[aux] = out[src1]` for next `OP_CALL_SUMMARY` |
| `OP_RETURN` | 14 | `0` | `0` | `var` | `0` | `0` | Accumulate `ret_sources` & `param_to_ret` in `out_summary` |
| `OP_STORE_FIELD_SUMMARY` | 15 | `0` | `0` | `recv` | `val_var` | `0` | `out_summary.param_to_receiver \|= out[src2].taint & ~PARAM_TAG_MASK` |

## Entrypoints

1. `int32_t maple_solve_cfg(MapleSolveCtx* ctx)` — 128-bit dual-lane bitvector fixed-point solver with NEON/SSE2 state joining, constant folding, infeasible-branch pruning (`OP_BRANCH_CONST`), key-sensitive container slots (`OP_STORE_KEY` / `OP_LOAD_KEY`), bitmask sanitizers, inter-procedural `OP_CALL_SUMMARY`, and `out_summary` extraction.
2. `int32_t maple_compose_summaries(const MapleSummaryEdge* edges, uint32_t num_edges, MapleFuncSummary* summaries, uint32_t num_funcs)` — Fixed-point Kleene bit-matrix composition propagating transitive `param_to_ret`, `param_to_sink`, and `ret_sources` across the cross-file call graph.
3. `int32_t maple_index_lines(const uint8_t* src, size_t len, uint32_t* out_offsets, size_t cap, size_t* out_count)` — NEON/SSE2 16-byte vectorized newline offset indexer (always writes line-1 offset `0` first, then byte offset immediately following each `\n`).
4. `int32_t maple_scan_bytes(const uint8_t* src, size_t len, const MapleNeedle* needles, size_t num_needles, uint64_t* out_mask)` — NEON/SSE2 first-byte vectorized multi-needle prefilter returning a 64-bit hit mask.
