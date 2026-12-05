# Maple Assembly Runtime ABI (`MAPLE_ABI_VERSION = 3`)

Maple ABI v3 implements the **256-bit 3-Plane Abstract Virtual Machine** with **Inter-Procedural Assembly Typestate (`param_typestate_out`)** and **Hardware Integer/Bounds Verification (`OP_INT_CHECK`)** in hand-written AArch64 NEON (`crates/maple-runtime/asm/aarch64.S`) and x86_64 SSE2 (`crates/maple-runtime/asm/x86_64.S`):

- **Plane 1 (`MapleCharSet128`, 128 bits):** Exact attacker-controllable ASCII character set (`0x00..=0x7F`, 1 bit per byte) operated on natively in NEON `q` / SSE2 `xmm` registers. Compiles arbitrary regex whitelists, character replacements, encoders, and custom user sanitizers into single-cycle SIMD bitwise intersections, and intersects against Ironoak secondary-AST required metacharacter masks at sinks.
- **Plane 2 (`val: i64`, 64 bits):** Micro-symbolic constant integer / string-hash lane enabling constant folding, dead-branch pruning (`OP_BRANCH_CONST`), key-sensitive container slots, and hardware integer/bounds checking (`OP_INT_CHECK`).
- **Plane 3 (`taint: u64`, 64 bits):** Source provenance (`0..16`), hazard bitmasks (`16..36`), unified object typestate (`36..52`, including `TS_FIXED_BUF` bit 45, `HAZ_MEM_OOB` bit 46, `TS_ALLOCATED` bit 47, `TS_PTR_OFFSET` bit 48), and parameter tags (`56..64`). CFG predecessor-to-successor merges use a **Dual-Lattice Product**: on the first reachable predecessor (`block_reach[succ] == 0`), all 64 bits copy verbatim; on subsequent predecessors, `TS_FREED` (bit 41) joins as a **MUST-lattice** (`AND`) while the remaining 63 bits (`!TS_FREED`) join as a **MAY-lattice** (`OR`).

## Hard Invariants

1. **Zero Heap Allocations** inside assembly; every buffer is caller-owned and bounds-checked.
2. **Strict Capacity Enforcement** (`MAPLE_ERR_HIT_CAP = -3`, `MAPLE_ERR_LINE_CAP = -4`).
3. **Architecture Parity:** AArch64 (Mach-O & ELF) and x86_64 (SysV Mach-O/ELF + Win64 COFF thunks) maintain bit-for-bit parity verified by differential oracle fuzzing. Both Linux ELF `.S` files emit `.section .note.GNU-stack,"",@progbits`.
4. **`#![forbid(unsafe_code)]` Outside `maple-runtime`.**

## Struct Sizes & Field Offsets (`MAPLE_ABI_VERSION = 3`)

| Struct | Size | Align | Key Offsets |
| :--- | :---: | :---: | :--- |
| `MapleCharSet128` | 16 B | 16 B | `lo @ 0` (`0x00..=0x3F`), `hi @ 8` (`0x40..=0x7F`) |
| `MapleSlot` | 32 B | 16 B | `taint @ 0`, `val @ 8`, `charset @ 16` (`lo @ 16`, `hi @ 24`) |
| `MapleInst` | 16 B | 8 B | `op @ 0`, `aux @ 1`, `dst @ 2`, `src1 @ 4`, `src2 @ 6`, `imm @ 8` |
| `MapleBlock` | 16 B | 4 B | `inst_start @ 0`, `inst_len @ 4`, `succ_true @ 8`, `succ_false @ 12` |
| `MapleKeyEntry` | 40 B | 8 B | `obj_id @ 0`, `occupied @ 4`, `key_hash @ 8`, `taint @ 16`, `charset_lo @ 24`, `charset_hi @ 32` |
| `MapleHit` | 48 B | 8 B | `rule_id @ 0`, `inst_idx @ 4`, `var_id @ 8`, `origin_inst @ 12`, `taint_mask @ 16`, `sink_mask @ 24`, `charset_lo @ 32`, `charset_hi @ 40` |
| `MapleFuncSummary` | 384 B | 16 B | `param_to_ret @ 0`, `param_to_sink @ 64`, `sink_rule_id @ 128`, `ret_sources @ 160`, `guard_clear_mask @ 168`, `param_to_receiver @ 176`, `flags @ 184`, `num_params @ 188`, `param_charset_out @ 192`, `param_typestate_out @ 320` |
| `MapleSummaryEdge` | 32 B | 8 B | `caller_idx @ 0`, `callee_idx @ 4`, `arg_param_map @ 8`, `ret_reaches_caller_ret @ 16`, `arg_sanitize_mask @ 24` |
| `MapleSolveCtx` | 144 B | 8 B | `abi_version @ 0`, `num_blocks @ 4`, `num_vars @ 8`, `num_insts @ 12`, `blocks @ 16`, `insts @ 24`, `summaries @ 32`, `num_summaries @ 40`, `max_iters @ 44`, `in_states @ 48`, `out_states @ 56`, `origins @ 64`, `block_reach @ 72`, `key_table @ 80`, `key_cap @ 88`, `hit_cap @ 92`, `hits @ 96`, `hit_count @ 104`, `iters_run @ 108`, `out_summary @ 112`, `charset_masks @ 120`, `num_charset_masks @ 128`, `pad_v2 @ 132`, `reserved @ 136` |
| `MapleNeedle` | 16 B | 4 B | `bytes @ 0`, `len @ 8`, `bit_index @ 9`, `flags @ 10` |
| `MapleMnetView` | 48 B | 8 B | `w1 @ 0`, `b1 @ 8`, `w2 @ 16`, `b2 @ 24`, `input_dim @ 32`, `hidden_dim @ 36`, `num_classes @ 40`, `shift1 @ 44` |

## Canonical `MapleInst` Operand Layouts (21 Opcodes)

| Opcode | Value | `aux` | `dst` | `src1` | `src2` | `imm` | Semantics |
| :--- | :---: | :--- | :--- | :--- | :--- | :--- | :--- |
| `OP_NOP` | 0 | `0` | `0` | `0` | `0` | `0` | No-op |
| `OP_SOURCE` | 1 | `0` | `var` | `0` | `0` | `taint_mask` | `taint \|= imm; val = TOP; if (imm & (SRC\|HAZ)) != 0 { charset = ALL }` |
| `OP_COPY` | 2 | `0` | `dst` | `src` | `0` | `0` | Full 32-byte copy (`taint`, `val`, `charset`) |
| `OP_MERGE` | 3 | `0` | `dst` | `lhs` | `rhs` | `0` | `taint = lhs \| rhs; val = TOP; charset = lhs \| rhs` (SIMD OR) |
| `OP_SANITIZE` | 4 | `0` | `dst` | `src` | `0` | `clear_mask` | `taint = src.taint & ~imm; val = TOP; charset = src.charset` (if `(taint & ALL_INJECTION_HAZ) == 0`, clears `charset`) |
| `OP_KILL` | 5 | `0` | `dst` | `0` | `0` | `packed_val` | `taint = 0; val = imm; charset = EMPTY` |
| `OP_CONST_BINOP` | 6 | `BIN_*` | `dst` | `lhs` | `rhs` | `0` | Fold 56-bit signed `CONST_INT` / `CONST_STR` eq/ne + OR `taint` & `charset` |
| `OP_BRANCH_CONST` | 7 | `0` | `0` | `cond` | `0` | `0` | Prune infeasible CFG edge when `cond` is `CONST_INT` |
| `OP_GUARD_SANITIZE` | 8 | `0` | `0` | `var` | `0` | `clear_mask` | `out[src1].taint &= ~imm` |
| `OP_STORE_KEY` | 9 | `1=static, 0=dyn` | `obj` | `key_var` (dyn) | `val_var` | `key_hash` (static) | Monotonic join (`\|=`) of `taint` and `charset` into `(obj, key_hash)` slot |
| `OP_LOAD_KEY` | 10 | `1=static, 0=dyn` | `dst` | `obj` | `key_var` (dyn) | `key_hash` (static) | Load `(obj, key_hash)` `taint` + `charset` or conservative `out[obj]` |
| `OP_SINK` | 11 | `0` | `rule_id` | `var` | `0` | `sink_mask` | Emit `MapleHit` (including `charset`) + update `param_to_sink` if `(taint & imm) != 0` |
| `OP_CALL_SUMMARY` | 12 | `0` | `ret_var` | `recv_var` (`0xFFFF`=none) | `0` | `summary_idx` | Apply `summaries[imm]` across `arg_slots[0..8]` (preserving `ALL_SOURCE_BITS \| PARAM_TAG_MASK` on return/receiver flows whenever `contrib != 0`), `param_charset_out` SIMD intersection, and `param_typestate_out` back-propagation to caller arg vars; if unresolved (`summaries == NULL` or `imm >= num_summaries`) and `dst < num_vars`, sets `out[dst].val = CONST_TOP_VAL` (leaving taint/charset/origin unchanged) |
| `OP_ARG` | 13 | `arg_idx (0..7)` | `0` | `var` | `0` | `0` | Stage full 32-byte `arg_slots[aux] = out[src1]`, `arg_origins[aux]`, and `arg_vars[aux] = src1` |
| `OP_RETURN` | 14 | `0` | `0` | `var` | `0` | `0` | Accumulate `ret_sources`, `param_to_ret`, and `param_charset_out` |
| `OP_STORE_FIELD_SUMMARY` | 15 | `0` | `0` | `recv` | `val_var` | `0` | `out_summary.param_to_receiver \|= out[src2].taint & ~PARAM_TAG_MASK` |
| `OP_CHARSET_INTERSECT` | 16 | `0` | `dst` | `src` | `0` | `mask_idx` | `out[dst].taint = src.taint; out[dst].charset = src.charset & charset_masks[imm]` (SIMD AND) |
| `OP_CHARSET_GUARD` | 17 | `0=self, 1=+parent` | `parent_var` | `var` | `0` | `mask_idx` | `out[src1].charset &= charset_masks[imm]` (+ `out[dst]` if `aux == 1`) |
| `OP_CHARSET_SINK` | 18 | `0` | `rule_id` | `var` | `0` | `mask_idx` | Emit `MapleHit` if `(out[src1].charset & charset_masks[imm]) != 0` (SIMD AND + non-zero check) |
| `OP_TYPESTATE` | 19 | `0=SET, 1=CLR, 2=CHK` | `var` (0/1) / `rule_id` (2) | `var` (2) | `0` | `ts_mask` | Unified typestate set/clear/check on `taint` bits `36..52` |
| `OP_INT_CHECK` | 20 | `0=NONZERO, 1=IN_BOUNDS, 2=SIZE_LE, 3=I32_RANGE` | `rule_id` | `val_or_idx` | `cap_var` (1/2) | `guard_haz_mask` | Final-pass integer zero / constant OOB / tainted dynamic bounds / 32-bit signed range check emitting `MapleHit` |

### Dual-Lattice CFG Join & Pass-By-Value `param_typestate_out` Semantics

1. **Dual-Lattice Predecessor Join (`maple_solve_cfg`):**
   - First reachable predecessor reaching `succ` (`block_reach[succ] == 0`): sets `block_reach[succ] = 1`, copies `out[pred][v]` verbatim into `in[succ][v]` (preserving `TS_FREED`, `val`, and `charset`).
   - Subsequent reachable predecessors (`block_reach[succ] != 0`): joins `taint` via `((old | pred) & !TS_FREED) | ((old & pred) & TS_FREED)` — `TS_FREED` (bit 41) is strictly **MUST** (`AND`, monotone `1 -> 0`) while all other 63 bits are **MAY** (`OR`, monotone `0 -> 1`).
2. **Pass-By-Value `param_typestate_out` Extraction:**
   - `OP_TYPESTATE (TS_OP_SET)` and `OP_CALL_SUMMARY` never OR local typestate bits directly into `out_summary.param_typestate_out`.
   - At the end of `maple_solve_cfg` (when `out_summary != NULL`), an exit-block post-pass scans all reachable exit blocks (`block_reach[b] != 0`, `succ_true == MAPLE_NO_BLOCK`, `succ_false == MAPLE_NO_BLOCK`), skipping only trivial non-entry void null-guard returns (`b > 0`, no parameter freed in `out[b]`, and `inst_len == 0` or sole instruction is `OP_NOP` / `OP_TYPESTATE(TS_OP_CLEAR)`).
   - `out_summary.param_typestate_out[p]` is set to `TS_FREED` iff parameter `p` carries `TS_FREED` in **every** non-skipped reachable exit block (and at least one such exit block exists); otherwise `0`. Local value-level states (`TS_MAYBE_NULL`, `TS_ALLOCATED`, `TS_PTR_OFFSET`, etc.) are never exported.

## Quantized Assembly INT8 Micro-Classifier Formats (`MNET0002` & `MNET0003`)

`maple_infer_int8` evaluates any sparse-feature 2-layer INT8 MLP with `input_dim >= 1`, `hidden_dim == 32`, `num_classes in 1..=64`, and `shift1 in 0..=31`. Binary images use a 24-byte little-endian header:

| Offset | Type | Field |
| :---: | :--- | :--- |
| `0..8` | `[u8; 8]` | Magic: `"MNET0002"` (legacy callsite-only) or `"MNET0003"` (graph + structural / distributional) |
| `8..12` | `u32` | `input_dim` (`512` for `MNET0002`; `768` for `MNET0003` API/Graph; `256` for `MNET0003` Config/Secret) |
| `12..16` | `u32` | `hidden_dim` (`32`) |
| `16..20` | `u32` | `num_classes` (`24` for `MNET0002`; `28` for `MNET0003` API/Graph; `3` for `MNET0003` Config/Secret) |
| `20..24` | `u32` | `shift1` (`0..=31`) |

Followed immediately by `w1: [i8; input_dim * 32]` (row-major `[feat_idx * 32 + h]`), `b1: [i32; 32]`, `w2: [i8; num_classes * 32]` (row-major `[cls * 32 + h]`), and `b2: [i32; num_classes]`.

### `MNET0003` Class Extensions
- **Graph + Structural API Role Model (`768 -> 32 -> 28`):**
  - Classes `0..24`: identical to `MNET0002` (`MNET_CLS_NONE`..`MNET_CLS_SAFE_DESER_XML`).
  - `24` (`MNET_CLS_ASSERTION_GUARD`), `25` (`MNET_CLS_FRAMEWORK_SINK_WRAPPER`), `26` (`MNET_CLS_NULLABLE_CONTRACT`), `27` (`MNET_CLS_NONNULL_CONTRACT`).
  - Buckets `0..512`: FNV-1a hashed callsite lexical/structural features; buckets `512..768`: zero-collision graph, CFG, belief-ratio, and Pass 1 charset/lattice features.
- **Distributional Config/Secret Anomaly Model (`256 -> 32 -> 3`):**
  - `0` (`MNET_CFG_BENIGN_SCHEMA`), `1` (`MNET_CFG_HARDCODED_SECRET`), `2` (`MNET_CFG_PLACEHOLDER_REF`).
  - Buckets `0..128`: FNV-1a hashed key/section tokens; buckets `128..256`: zero-collision entropy, repo key frequency, z-score, character-class, length, and interaction features.
