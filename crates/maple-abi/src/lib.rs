//! `#![no_std]` C-ABI descriptors, opcodes, 64-bit capability + typestate bitmasks,
//! 128-bit hardware-register ASCII character-set lattice (`MapleCharSet128`), and
//! 256-bit dual-SIMD abstract state (`MapleSlot`) shared between Rust and Maple's
//! hand-written AArch64 (`aarch64.S`) and x86_64 (`x86_64.S`) assembly kernels.

#![no_std]
#![forbid(unsafe_code)]

/// Current Maple assembly runtime ABI version (v3: 256-bit CharSet128 + Inter-Procedural Typestate + Hardware Int/Bounds Check VM).
pub const MAPLE_ABI_VERSION: u32 = 3;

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
// 64-bit Taint, Capability & Typestate Lattice Bitmasks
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

// Bits 36..52: Unified Typestate & Object-Safety Machine Bits
pub const TS_XML_UNSAFE: u64 = 1 << 36;
pub const TS_DESER_SAFE: u64 = 1 << 37;
pub const TS_COOKIE_NO_SECURE: u64 = 1 << 38;
pub const TS_COOKIE_NO_HTTPONLY: u64 = 1 << 39;
pub const TS_MAYBE_NULL: u64 = 1 << 40;
pub const TS_FREED: u64 = 1 << 41;
pub const TS_TLS_INSECURE: u64 = 1 << 42;
pub const TS_URL_VALIDATED: u64 = 1 << 43;
pub const TS_DESER_UNSAFE: u64 = 1 << 44;
/// Fixed-size stack/static buffer typestate bit (e.g., `char buf[N]`).
pub const TS_FIXED_BUF: u64 = 1 << 45;
/// Memory out-of-bounds / integer-bounds hazard bit (cleared by bounds guards).
pub const HAZ_MEM_OOB: u64 = 1 << 46;
/// Heap-allocated object typestate bit (e.g., `malloc`/`calloc`/`new`, cleared on `free`).
pub const TS_ALLOCATED: u64 = 1 << 47;
/// Pointer arithmetic offset typestate bit (tracks pointer displacement before `free(p)`).
pub const TS_PTR_OFFSET: u64 = 1 << 48;
pub const ALL_TYPESTATE_BITS: u64 = 0x000F_FFF0_0000_0000;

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
// 128-bit Hardware-Register ASCII Character-Set Lattice (`MapleCharSet128`)
// -----------------------------------------------------------------------------

/// Exact 128-bit ASCII character set (`0x00..=0x7F`), 1 bit per ASCII byte.
/// Fits natively in a single AArch64 NEON `q` register or x86_64 SSE2 `xmm` register.
///
/// - `lo`: ASCII bytes `0..=63` (`0x00..=0x3F`, incl. `\0`, `\t`, `\n`, `\r`, space, `"'&();<>=?/$%#`)
/// - `hi`: ASCII bytes `64..=127` (`0x40..=0x7F`, incl. `@`, `A-Z`, `[\]^_`, `` ` ``, `a-z`, `{|}~`)
#[repr(C, align(16))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MapleCharSet128 {
    pub lo: u64,
    pub hi: u64,
}

impl MapleCharSet128 {
    pub const EMPTY: Self = Self { lo: 0, hi: 0 };
    pub const ALL: Self = Self {
        lo: u64::MAX,
        hi: u64::MAX,
    };

    #[inline]
    pub const fn is_empty(self) -> bool {
        (self.lo | self.hi) == 0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self {
            lo: self.lo | other.lo,
            hi: self.hi | other.hi,
        }
    }

    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self {
            lo: self.lo & other.lo,
            hi: self.hi & other.hi,
        }
    }

    #[inline]
    pub const fn difference(self, remove: Self) -> Self {
        Self {
            lo: self.lo & !remove.lo,
            hi: self.hi & !remove.hi,
        }
    }

    #[inline]
    pub const fn complement(self) -> Self {
        Self {
            lo: !self.lo,
            hi: !self.hi,
        }
    }

    #[inline]
    pub const fn contains_byte(self, b: u8) -> bool {
        if b < 64 {
            (self.lo & (1u64 << b)) != 0
        } else if b < 128 {
            (self.hi & (1u64 << (b - 64))) != 0
        } else {
            false
        }
    }

    #[inline]
    pub const fn with_byte(self, b: u8) -> Self {
        if b < 64 {
            Self {
                lo: self.lo | (1u64 << b),
                hi: self.hi,
            }
        } else if b < 128 {
            Self {
                lo: self.lo,
                hi: self.hi | (1u64 << (b - 64)),
            }
        } else {
            self
        }
    }

    #[inline]
    pub const fn from_bytes(bytes: &[u8]) -> Self {
        let mut s = Self::EMPTY;
        let mut i = 0;
        while i < bytes.len() {
            s = s.with_byte(bytes[i]);
            i += 1;
        }
        s
    }

    #[inline]
    pub const fn from_range(start: u8, end_inclusive: u8) -> Self {
        let mut s = Self::EMPTY;
        let mut b = start;
        while b <= end_inclusive && b < 128 {
            s = s.with_byte(b);
            if b == 127 {
                break;
            }
            b += 1;
        }
        s
    }

    #[inline]
    pub const fn digits() -> Self {
        Self::from_range(b'0', b'9')
    }

    #[inline]
    pub const fn alpha() -> Self {
        Self::from_range(b'A', b'Z').union(Self::from_range(b'a', b'z'))
    }

    #[inline]
    pub const fn alnum() -> Self {
        Self::alpha().union(Self::digits())
    }

    #[inline]
    pub const fn word() -> Self {
        Self::alnum().with_byte(b'_')
    }

    #[inline]
    pub const fn hex() -> Self {
        Self::digits()
            .union(Self::from_range(b'a', b'f'))
            .union(Self::from_range(b'A', b'F'))
    }

    #[inline]
    pub const fn whitespace() -> Self {
        Self::from_bytes(b" \t\n\r\x0b\x0c")
    }

    /// Characters produced by standard Base64 encoding (`A-Z`, `a-z`, `0-9`, `+`, `/`, `=`, `-`, `_`).
    #[inline]
    pub const fn base64_alphabet() -> Self {
        Self::alnum().union(Self::from_bytes(b"+/=-_"))
    }

    /// Characters produced by RFC 3986 percent/URL encoding (`A-Z`, `a-z`, `0-9`, `-`, `_`, `.`, `~`, `%`, `+`).
    #[inline]
    pub const fn urlencoded_alphabet() -> Self {
        Self::alnum().union(Self::from_bytes(b"-_.~%+"))
    }

    /// Characters remaining after standard HTML entity escaping (`<`, `>`, `&`, `"`, `'` removed).
    #[inline]
    pub const fn after_html_escape() -> Self {
        Self::ALL.difference(Self::from_bytes(b"<>&\"'"))
    }

    /// Exact 128-bit ASCII charset remaining after SQL quote/backslash escaping
    /// (e.g. `mysqli_real_escape_string`, `pg_escape_string`, `escape_sql`):
    /// strips `'`, `\`, and `\0` while leaving whitespace, `;`, `(`, `)`, and operators
    /// intact — so quoted SQL literals are proven AST-invariant while unquoted SQL slots
    /// (`WHERE id = {escape_sql(u)}`) are still caught by Ironoak's differential SQL prover.
    #[inline]
    pub const fn after_sql_escape() -> Self {
        Self::ALL.difference(Self::from_bytes(b"'\\\0"))
    }
}

// -----------------------------------------------------------------------------
// Lane 1 Constant Tag Encoding (`MapleSlot.val`)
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
/// `out[dst].taint = out[src1].taint; out[dst].charset = out[src1].charset & charset_masks[imm]`.
/// If `out[dst].charset` becomes empty, clears `ALL_INJECTION_HAZ` from `out[dst].taint`.
pub const OP_CHARSET_INTERSECT: u8 = 16;
/// Path/relational guard: `out[src1].charset &= charset_masks[imm]`.
/// When `aux == 1` and `dst < num_vars`, also applies `out[dst].charset &= charset_masks[imm]`
/// (relational projection back-propagation to parent variable `dst`).
pub const OP_CHARSET_GUARD: u8 = 17;
/// Metacharacter-exact sink check: fires if `(out[src1].charset & charset_masks[imm]) != 0`
/// (in final pass), emitting `MapleHit` with `rule_id = dst`.
pub const OP_CHARSET_SINK: u8 = 18;
/// Unified Typestate machine instruction:
/// - `aux = 0` (`TS_OP_SET`): `out[dst].taint |= imm` (+ records `param_typestate_out` on `out_summary`)
/// - `aux = 1` (`TS_OP_CLEAR`): `out[dst].taint &= !imm`
/// - `aux = 2` (`TS_OP_CHECK`): in final pass, if `(out[src1].taint & imm) != 0` emit `MapleHit` (`rule_id = dst`)
pub const OP_TYPESTATE: u8 = 19;
/// Hardware integer & buffer bounds check instruction (final pass only):
/// - `aux = 0` (`INT_CHECK_NONZERO`): fire if `src1` is `CONST_INT` and `== 0` (div/mod by zero)
/// - `aux = 1` (`INT_CHECK_IN_BOUNDS`): when `src2` is `CONST_INT` with `cap > 0`, fire if `src1` is
///   const OOB (`v1 < 0 || v1 >= cap`) or tainted dynamic (`(taint & ALL_SOURCE_BITS) != 0 && (imm == 0 || (taint & imm) != 0)`)
/// - `aux = 2` (`INT_CHECK_SIZE_LE`): when `src2` is `CONST_INT` with `cap > 0`, fire if `src1` is
///   const OOB (`v1 < 0 || v1 > cap`) or tainted dynamic (`(taint & ALL_SOURCE_BITS) != 0 && (imm == 0 || (taint & imm) != 0)`)
/// - `aux = 3` (`INT_CHECK_I32_RANGE`): fire if `src1` is `CONST_INT` and outside signed 32-bit range (`v1 < i32::MIN || v1 > i32::MAX`)
pub const OP_INT_CHECK: u8 = 20;

// Sub-tag for `OP_MERGE` (`aux` field)
/// Sub-tag on `OP_MERGE.aux`: marks ordered string concatenation (`dst = str(src1) ++ str(src2)`),
/// distinguishing real string composition from unrelated taint joins (`aux == 0`).
/// Ignored by the assembly solver (zero ABI or runtime changes).
pub const MERGE_STR_CONCAT: u8 = 1;

// Sub-opcodes for `OP_TYPESTATE` (`aux` field)
pub const TS_OP_SET: u8 = 0;
pub const TS_OP_CLEAR: u8 = 1;
pub const TS_OP_CHECK: u8 = 2;

// Sub-opcodes for `OP_INT_CHECK` (`aux` field)
pub const INT_CHECK_NONZERO: u8 = 0;
pub const INT_CHECK_IN_BOUNDS: u8 = 1;
pub const INT_CHECK_SIZE_LE: u8 = 2;
pub const INT_CHECK_I32_RANGE: u8 = 3;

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
// Exact C-ABI Struct Definitions (v3)
// -----------------------------------------------------------------------------

/// 256-bit dual-SIMD abstract state for one SSA/local variable:
/// - Bytes `0..16`: `(taint: u64, val: i64)` (Plane 2 + Plane 3)
/// - Bytes `16..32`: `MapleCharSet128` (Plane 1: exact 128-bit ASCII metacharacter set)
#[repr(C, align(16))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleSlot {
    pub taint: u64,
    pub val: i64,
    pub charset: MapleCharSet128,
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

/// Direct-mapped / open-addressed key-sensitive container/field slot entry (40 bytes).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleKeyEntry {
    pub obj_id: u32,
    pub occupied: u32,
    pub key_hash: u64,
    pub taint: u64,
    pub charset_lo: u64,
    pub charset_hi: u64,
}

/// Security finding emitted by `maple_solve_cfg` into caller-supplied hit buffer (48 bytes).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapleHit {
    pub rule_id: u32,
    pub inst_idx: u32,
    pub var_id: u32,
    pub origin_inst: u32,
    pub taint_mask: u64,
    pub sink_mask: u64,
    pub charset_lo: u64,
    pub charset_hi: u64,
}

/// Compact 384-byte algebraic Kleene bit-matrix + CharSet128 + Inter-Procedural Typestate summary for one function.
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
    pub param_charset_out: [MapleCharSet128; MAPLE_MAX_PARAMS],
    /// Typestate bits (`ALL_TYPESTATE_BITS`) acquired by each parameter during callee execution
    /// (e.g., `TS_FREED` set by a helper wrapper like `free_helper(p)`), propagated back to caller args.
    pub param_typestate_out: [u64; MAPLE_MAX_PARAMS],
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
            param_charset_out: [MapleCharSet128::EMPTY; MAPLE_MAX_PARAMS],
            param_typestate_out: [0; MAPLE_MAX_PARAMS],
        }
    }
}

/// Inter-procedural call edge descriptor used by `maple_compose_summaries` (32 bytes).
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

/// Caller-supplied execution context for `maple_solve_cfg` (exact 144-byte C-ABI v3).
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
    pub charset_masks: *const MapleCharSet128,
    pub num_charset_masks: u32,
    pub pad_v2: u32,
    pub reserved: u64,
}

// -----------------------------------------------------------------------------
// Zero-Dependency Assembly INT8 Micro-Classifier ABI (`MapleMnetView`, MNET0002 / MNET0003)
// -----------------------------------------------------------------------------

pub const MAPLE_MNET_MAGIC: [u8; 8] = *b"MNET0002";
pub const MAPLE_MNET_INPUT_DIM: u32 = 512;
pub const MAPLE_MNET_HIDDEN_DIM: u32 = 32;
pub const MAPLE_MNET_NUM_CLASSES: u32 = 24;

// MNET0003 Graph + Structural API Role Model (`768 -> 32 ReLU -> 28`)
pub const MAPLE_MNET_V3_MAGIC: [u8; 8] = *b"MNET0003";
pub const MAPLE_MNET_V3_INPUT_DIM: u32 = 768;
pub const MAPLE_MNET_V3_NUM_CLASSES: u32 = 28;

// Class indices returned in `out_logits[0..24]` (MNET0002) and `out_logits[0..28]` (MNET0003)
pub const MNET_CLS_NONE: usize = 0;
pub const MNET_CLS_SOURCE_HTTP: usize = 1;
pub const MNET_CLS_SOURCE_ENV_FILE: usize = 2;
pub const MNET_CLS_SINK_SQLI: usize = 3;
pub const MNET_CLS_SINK_CMDI: usize = 4;
pub const MNET_CLS_SINK_XSS: usize = 5;
pub const MNET_CLS_SINK_PATH: usize = 6;
pub const MNET_CLS_SINK_SSRF: usize = 7;
pub const MNET_CLS_SINK_DESER: usize = 8;
pub const MNET_CLS_SINK_XXE: usize = 9;
pub const MNET_CLS_SINK_LDAPI: usize = 10;
pub const MNET_CLS_SINK_XPATHI: usize = 11;
pub const MNET_CLS_SINK_CODEI: usize = 12;
pub const MNET_CLS_SINK_REDIRECT: usize = 13;
pub const MNET_CLS_SINK_HEADER_LOG: usize = 14;
pub const MNET_CLS_PROPAGATOR: usize = 15;
pub const MNET_CLS_SAN_HTML: usize = 16;
pub const MNET_CLS_SAN_SQL: usize = 17;
pub const MNET_CLS_SAN_SHELL: usize = 18;
pub const MNET_CLS_SAN_PATH: usize = 19;
pub const MNET_CLS_SAN_URL: usize = 20;
pub const MNET_CLS_SAN_STRICT: usize = 21;
pub const MNET_CLS_GUARD_PRED: usize = 22;
pub const MNET_CLS_SAFE_DESER_XML: usize = 23;
// MNET0003 Graph + Structural Repo-Invariant Classes (24..28)
pub const MNET_CLS_ASSERTION_GUARD: usize = 24;
pub const MNET_CLS_FRAMEWORK_SINK_WRAPPER: usize = 25;
pub const MNET_CLS_NULLABLE_CONTRACT: usize = 26;
pub const MNET_CLS_NONNULL_CONTRACT: usize = 27;

// MNET0003 Distributional Config/Secret Anomaly Model (`256 -> 32 ReLU -> 3`)
pub const MAPLE_MNET_CFG_INPUT_DIM: u32 = 256;
pub const MAPLE_MNET_CFG_NUM_CLASSES: u32 = 3;
pub const MNET_CFG_BENIGN_SCHEMA: usize = 0;
pub const MNET_CFG_HARDCODED_SECRET: usize = 1;
pub const MNET_CFG_PLACEHOLDER_REF: usize = 2;

/// Read-only view of a quantized 2-layer INT8 sparse-feature MLP (48 bytes).
/// Total weight footprint is ~16.7 KiB (fits inside L1 data cache).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct MapleMnetView {
    pub w1: *const i8,
    pub b1: *const i32,
    pub w2: *const i8,
    pub b2: *const i32,
    pub input_dim: u32,
    pub hidden_dim: u32,
    pub num_classes: u32,
    pub shift1: u32,
}

/// Signature needle for `maple_scan_bytes` (SIMD byte prefilter, 16 bytes).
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
