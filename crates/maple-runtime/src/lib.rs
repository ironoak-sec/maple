//! Safe Rust host bindings for Maple's hand-written AArch64 NEON (`asm/aarch64.S`)
//! and x86_64 SSE2 (`asm/x86_64.S`) assembly SIMD kernels.
//!
//! This crate is the ONLY crate in the Maple workspace permitted to contain `unsafe`,
//! strictly scoped to the two audited `extern "C"` assembly entrypoints
//! (`maple_index_lines` and `maple_scan_bytes`).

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

    // -------------------------------------------------------------------------
    // Unit & Edge-Case Tests for Assembly SIMD Kernels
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
    fn test_index_lines_into_exact_and_insufficient_capacity() {
        let src = b"alpha\nbeta\ngamma\n";
        let expected = oracle_index_lines(src, 16).unwrap();
        assert_eq!(expected.len(), 4);

        let mut exact = vec![0u32; expected.len()];
        let count = index_lines_into(src, &mut exact).expect("exact cap succeeds");
        assert_eq!(count, expected.len());
        assert_eq!(exact, expected);

        let mut short = vec![0u32; expected.len() - 1];
        assert_eq!(index_lines_into(src, &mut short), Err(MAPLE_ERR_LINE_CAP));

        let mut empty_buf = [];
        assert_eq!(
            index_lines_into(b"", &mut empty_buf),
            Err(MAPLE_ERR_LINE_CAP)
        );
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

        // Empty needles and invalid needle metadata (ignored without error)
        assert_eq!(scan_bytes(b"SELECT * FROM t", &[]), Ok(0));
        let invalid = [
            MapleNeedle {
                bytes: *b"SELECT\0\0",
                len: 0,
                bit_index: 0,
                flags: 0,
                pad: 0,
            },
            MapleNeedle {
                bytes: *b"12345678",
                len: 9,
                bit_index: 1,
                flags: 0,
                pad: 0,
            },
            MapleNeedle {
                bytes: *b"SELECT\0\0",
                len: 6,
                bit_index: 64,
                flags: 0,
                pad: 0,
            },
        ];
        assert_eq!(scan_bytes(b"SELECT 12345678", &invalid), Ok(0));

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
}
