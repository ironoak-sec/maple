//! `#![no_std]` C-ABI descriptors, opcodes, 64-bit capability bitmasks, and 128-bit
//! dual-lane abstract state encoding shared between Rust and Maple's hand-written
//! AArch64 (`aarch64.S`) and x86_64 (`x86_64.S`) assembly kernels.

#![no_std]
#![forbid(unsafe_code)]

/// Current Maple assembly runtime ABI version.
pub const MAPLE_ABI_VERSION: u32 = 1;

/// Sentinel indicating no outgoing CFG edge or no origin instruction.
pub const MAPLE_NO_BLOCK: u32 = u32::MAX;
pub const MAPLE_NO_ORIGIN: u32 = u32::MAX;

/// Maximum function parameters modeled in `MapleFuncSummary`.
pub const MAPLE_MAX_PARAMS: usize = 8;

/// Sentinel in `MapleSummaryEdge::arg_param_map` meaning the argument does not come from a caller param.
pub const MAPLE_ARG_NONE: u8 = 0xFF;

// -----------------------------------------------------------------------------
// Status codes returned by assembly kernels
// -----------------------------------------------------------------------------

pub const MAPLE_OK: i32 = 0;
pub const MAPLE_ERR_BAD_ABI: i32 = -1;
pub const MAPLE_ERR_NULL_PTR: i32 = -2;
pub const MAPLE_ERR_HIT_CAP: i32 = -3;
pub const MAPLE_ERR_LINE_CAP: i32 = -4;
pub const MAPLE_ERR_BAD_CFG: i32 = -5;
pub const MAPLE_ERR_KEY_CAP: i32 = -6;

// -----------------------------------------------------------------------------
// 64-bit Taint & Capability Lattice Bitmasks
// -----------------------------------------------------------------------------

// Bits 0..16: Source provenance channels
pub const BIT_HTTP_PARAM: u64 = 1 << 0;
pub const BIT_HTTP_HEADER: u64 = 1 << 1;
pub const BIT_HTTP_BODY: u64 = 1 << 2;
pub const BIT_HTTP_COOKIE: u64 = 1 << 3;
pub const BIT_CLI_ARG: u64 = 1 << 4;
pub const BIT_ENV_VAR: u64 = 1 << 5;
pub const BIT_FILE_INPUT: u64 = 1 << 6;
pub const BIT_DB_DATA: u64 = 1 << 7;
pub const BIT_IPC_NET: u64 = 1 << 8;
pub const BIT_SECRET_MAT: u64 = 1 << 9;
pub const BIT_GENERIC_EXT: u64 = 1 << 10;
pub const ALL_SOURCE_BITS: u64 = 0x0000_FFFF;

// Bits 16..36: Active vulnerability hazard bits (cleared independently by sanitizers)
pub const HAZ_SQLI: u64 = 1 << 16;
pub const HAZ_CMDI: u64 = 1 << 17;
pub const HAZ_XSS: u64 = 1 << 18;
pub const HAZ_PATH: u64 = 1 << 19;
pub const HAZ_SSRF: u64 = 1 << 20;
pub const HAZ_DESER: u64 = 1 << 21;
pub const HAZ_XXE: u64 = 1 << 22;
pub const HAZ_LDAPI: u64 = 1 << 23;
pub const HAZ_XPATHI: u64 = 1 << 24;
pub const HAZ_CODEI: u64 = 1 << 25;
pub const HAZ_REDIRECT: u64 = 1 << 26;
pub const HAZ_HEADER: u64 = 1 << 27;
pub const HAZ_LOGI: u64 = 1 << 28;
pub const HAZ_SSTI: u64 = 1 << 29;
pub const HAZ_TRUSTBOUND: u64 = 1 << 30;
pub const HAZ_CRYPTO_WEAK: u64 = 1 << 31;
pub const HAZ_TLS_BYPASS: u64 = 1 << 32;
pub const HAZ_COOKIE_INSEC: u64 = 1 << 33;
pub const HAZ_SECRET_LEAK: u64 = 1 << 34;
pub const HAZ_IAC_MISCONFIG: u64 = 1 << 35;

/// All classic injection hazards (bits 16..=30).
pub const ALL_INJECTION_HAZ: u64 = 0x7FFF_0000;

/// Bits 56..63 in `taint`: parameter provenance tags (bit `56 + p` set when value derives from param `p`).
pub const PARAM_TAG_SHIFT: u32 = 56;
pub const PARAM_TAG_MASK: u64 = 0xFF00_0000_0000_0000;

#[inline]
pub const fn param_tag_bit(param_idx: u8) -> u64 {
    if param_idx < 8 {
        1u64 << (PARAM_TAG_SHIFT + param_idx as u32)
    } else {
        0
    }
}

// -----------------------------------------------------------------------------
// 128-bit Dual-Lane Variable State (`MapleSlot`) — Lane 1 Constant Tag Encoding
// -----------------------------------------------------------------------------

pub const CONST_TAG_SHIFT: u32 = 56;
pub const CONST_PAYLOAD_MASK: u64 = 0x00FF_FFFF_FFFF_FFFF;

pub const CONST_UNINIT: u8 = 0;
pub const CONST_INT: u8 = 1;
pub const CONST_STR: u8 = 2;
pub const CONST_TOP: u8 = 3;

/// Canonical sentinel for `CONST_TOP` (unknown / conflicting constant join).
pub const CONST_TOP_VAL: i64 = (CONST_TOP as i64) << CONST_TAG_SHIFT;

/// Packs a 56-bit signed integer into Lane 1 (`CONST_INT`).
#[inline]
pub const fn pack_const_int(v: i64) -> i64 {
    let payload = (v as u64) & CONST_PAYLOAD_MASK;
    (((CONST_INT as u64) << CONST_TAG_SHIFT) | payload) as i64
}

/// Packs a 56-bit FNV-1a string hash into Lane 1 (`CONST_STR`).
#[inline]
pub const fn pack_const_str(hash56: u64) -> i64 {
    let payload = hash56 & CONST_PAYLOAD_MASK;
    (((CONST_STR as u64) << CONST_TAG_SHIFT) | payload) as i64
}

/// Extracts the 8-bit `ConstTag` from Lane 1.
#[inline]
pub const fn const_tag(val: i64) -> u8 {
    ((val as u64) >> CONST_TAG_SHIFT) as u8
}

/// Extracts the sign-extended 56-bit signed integer payload from Lane 1.
#[inline]
pub const fn unpack_const_int(val: i64) -> i64 {
    (val << 8) >> 8
}

/// Extracts the unsigned 56-bit payload (string hash) from Lane 1.
#[inline]
pub const fn unpack_const_u56(val: i64) -> u64 {
    (val as u64) & CONST_PAYLOAD_MASK
}

/// Deterministic 56-bit FNV-1a hash used for string literals & key-sensitive map slots.
#[inline]
pub const fn fnv1a_56(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < bytes.len() {
        h ^= bytes[i] as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    h & CONST_PAYLOAD_MASK
}

// -----------------------------------------------------------------------------
// 16-Byte Fixed-Width Micro-IR Opcodes (`MapleOp`)
// -----------------------------------------------------------------------------

pub const OP_NOP: u8 = 0;
pub const OP_SOURCE: u8 = 1;
pub const OP_COPY: u8 = 2;
pub const OP_MERGE: u8 = 3;
pub const OP_SANITIZE: u8 = 4;
pub const OP_KILL: u8 = 5;
pub const OP_CONST_BINOP: u8 = 6;
pub const OP_BRANCH_CONST: u8 = 7;
pub const OP_GUARD_SANITIZE: u8 = 8;
pub const OP_STORE_KEY: u8 = 9;
pub const OP_LOAD_KEY: u8 = 10;
pub const OP_SINK: u8 = 11;
pub const OP_CALL_SUMMARY: u8 = 12;
pub const OP_ARG: u8 = 13;
pub const OP_RETURN: u8 = 14;
pub const OP_STORE_FIELD_SUMMARY: u8 = 15;

// Sub-opcodes for `OP_CONST_BINOP` (`aux` field)
pub const BIN_ADD: u8 = 0;
pub const BIN_SUB: u8 = 1;
pub const BIN_MUL: u8 = 2;
pub const BIN_DIV: u8 = 3;
pub const BIN_MOD: u8 = 4;
pub const BIN_EQ: u8 = 5;
pub const BIN_NE: u8 = 6;
pub const BIN_LT: u8 = 7;
pub const BIN_LE: u8 = 8;
pub const BIN_GT: u8 = 9;
pub const BIN_GE: u8 = 10;
pub const BIN_AND: u8 = 11;
pub const BIN_OR: u8 = 12;
pub const BIN_XOR: u8 = 13;

// Flags for `MapleFuncSummary::flags`
pub const SUMMARY_HAS_GUARD: u32 = 1 << 0;
pub const SUMMARY_RETURNS_CONST: u32 = 1 << 1;

// Flags for `MapleNeedle::flags`
pub const NEEDLE_CASE_INSENSITIVE: u16 = 1 << 0;

// -----------------------------------------------------------------------------
// Exact C-ABI Struct Definitions
// -----------------------------------------------------------------------------

/// 128-bit dual-lane abstract state for one SSA/local variable.
/// Fits in a single AArch64 NEON `q` register or x86_64 SSE2 `xmm` register.
#[repr(C, align(16))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleSlot {
    pub taint: u64,
    pub val: i64,
}

/// Fixed 16-byte Maple Micro-IR instruction (4 instructions per 64-byte cache line).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleInst {
    pub op: u8,
    pub aux: u8,
    pub dst: u16,
    pub src1: u16,
    pub src2: u16,
    pub imm: u64,
}

/// Basic block descriptor with up to two outgoing CFG edges.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapleBlock {
    pub inst_start: u32,
    pub inst_len: u32,
    pub succ_true: u32,
    pub succ_false: u32,
}

impl Default for MapleBlock {
    fn default() -> Self {
        Self {
            inst_start: 0,
            inst_len: 0,
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
        }
    }
}

/// Direct-mapped / open-addressed key-sensitive container/field slot entry.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleKeyEntry {
    pub obj_id: u32,
    pub occupied: u32,
    pub key_hash: u64,
    pub taint: u64,
}

/// Security finding emitted by `maple_solve_cfg` into caller-supplied hit buffer.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleHit {
    pub rule_id: u32,
    pub inst_idx: u32,
    pub var_id: u32,
    pub origin_inst: u32,
    pub taint_mask: u64,
    pub sink_mask: u64,
}

/// Compact 192-byte algebraic Kleene bit-matrix summary for one function.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapleFuncSummary {
    pub param_to_ret: [u64; MAPLE_MAX_PARAMS],
    pub param_to_sink: [u64; MAPLE_MAX_PARAMS],
    pub sink_rule_id: [u32; MAPLE_MAX_PARAMS],
    pub ret_sources: u64,
    pub guard_clear_mask: u64,
    pub param_to_receiver: u64,
    pub flags: u32,
    pub num_params: u32,
}

impl Default for MapleFuncSummary {
    fn default() -> Self {
        Self {
            param_to_ret: [0; MAPLE_MAX_PARAMS],
            param_to_sink: [0; MAPLE_MAX_PARAMS],
            sink_rule_id: [0; MAPLE_MAX_PARAMS],
            ret_sources: 0,
            guard_clear_mask: 0,
            param_to_receiver: 0,
            flags: 0,
            num_params: 0,
        }
    }
}

/// Inter-procedural call edge descriptor used by `maple_compose_summaries`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapleSummaryEdge {
    pub caller_idx: u32,
    pub callee_idx: u32,
    pub arg_param_map: [u8; MAPLE_MAX_PARAMS],
    pub ret_reaches_caller_ret: u32,
    pub pad: u32,
    pub arg_sanitize_mask: u64,
}

impl Default for MapleSummaryEdge {
    fn default() -> Self {
        Self {
            caller_idx: 0,
            callee_idx: 0,
            arg_param_map: [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS],
            ret_reaches_caller_ret: 0,
            pad: 0,
            arg_sanitize_mask: 0,
        }
    }
}

/// Caller-supplied execution context for `maple_solve_cfg` (exact 128-byte C-ABI).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct MapleSolveCtx {
    pub abi_version: u32,
    pub num_blocks: u32,
    pub num_vars: u32,
    pub num_insts: u32,
    pub blocks: *const MapleBlock,
    pub insts: *const MapleInst,
    pub summaries: *const MapleFuncSummary,
    pub num_summaries: u32,
    pub max_iters: u32,
    pub in_states: *mut MapleSlot,
    pub out_states: *mut MapleSlot,
    pub origins: *mut u32,
    pub block_reach: *mut u8,
    pub key_table: *mut MapleKeyEntry,
    pub key_cap: u32,
    pub hit_cap: u32,
    pub hits: *mut MapleHit,
    pub hit_count: u32,
    pub iters_run: u32,
    pub out_summary: *mut MapleFuncSummary,
    pub reserved: u64,
}

/// Signature needle for `maple_scan_bytes` (SIMD byte prefilter).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleNeedle {
    pub bytes: [u8; 8],
    pub len: u8,
    pub bit_index: u8,
    pub flags: u16,
    pub pad: u32,
}

impl MapleNeedle {
    /// Constructs a needle from an ASCII/UTF-8 byte slice of length `1..=8`.
    pub const fn new(pattern: &[u8], bit_index: u8, case_insensitive: bool) -> Self {
        let mut bytes = [0u8; 8];
        let len = if pattern.len() > 8 { 8 } else { pattern.len() };
        let mut i = 0;
        while i < len {
            bytes[i] = pattern[i];
            i += 1;
        }
        Self {
            bytes,
            len: len as u8,
            bit_index,
            flags: if case_insensitive {
                NEEDLE_CASE_INSENSITIVE
            } else {
                0
            },
            pad: 0,
        }
    }
}
