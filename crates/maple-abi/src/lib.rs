//! `#![no_std]` C-ABI descriptors, 64-bit capability + typestate bitmasks,
//! 128-bit ASCII character-set lattice (`MapleCharSet128`), and SIMD prefilter
//! needle descriptors (`MapleNeedle`) shared between Rust and Maple's
//! hand-written AArch64 (`aarch64.S`) and x86_64 (`x86_64.S`) assembly kernels.

#![no_std]
#![forbid(unsafe_code)]

/// Current Maple assembly runtime ABI version.
pub const MAPLE_ABI_VERSION: u32 = 3;

// -----------------------------------------------------------------------------
// Status codes returned by assembly kernels
// -----------------------------------------------------------------------------

pub const MAPLE_OK: i32 = 0;
pub const MAPLE_ERR_BAD_ABI: i32 = -1;
pub const MAPLE_ERR_NULL_PTR: i32 = -2;
pub const MAPLE_ERR_LINE_CAP: i32 = -4;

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

// Bits 36..49: Unified Typestate & Object-Safety Machine Bits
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
// SIMD Byte Prefilter Descriptor (`MapleNeedle`)
// -----------------------------------------------------------------------------

/// Flag for `MapleNeedle::flags`: perform ASCII case-insensitive matching.
pub const NEEDLE_CASE_INSENSITIVE: u16 = 1 << 0;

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
