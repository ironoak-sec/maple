#[cfg(all(target_arch = "aarch64", target_os = "linux", maple_nn_has_sme))]
use super::getauxval;
use super::{AttnShape, MatMulShape, attn_f32, check_bias_ptr};
#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
use super::{
    maple_nn_attn_fmopa_f32, maple_nn_pack_act_f32_sme, maple_nn_q4_matmul_fmopa_f32,
    maple_nn_q4_q8_matmul_sme_f32, maple_nn_q8_matmul_fmopa_f32, maple_nn_q8_q8_matmul_sme_f32,
    maple_nn_sme_svl_b,
};
#[cfg(target_arch = "x86_64")]
use super::{maple_nn_q4_q8_matmul_avx2_f32, maple_nn_q8_q8_matmul_avx2_f32};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use super::{
    maple_nn_q4_q8_matmul_f32, maple_nn_q4_q8_matmul_smmla_f32, maple_nn_q8_q8_matmul_f32,
    maple_nn_q8_q8_matmul_smmla_f32, sysctl_i32,
};
#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
use super::{q4_matmul_f32, q8_matmul_f32};
use crate::format::{
    Q4_BLOCK_BYTES, Q8_BLOCK_BYTES, Q8_BLOCK_ELEMS, QUANT_Q4_0_F32, QUANT_Q8_0_F32,
};

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
unsafe extern "C" {
    fn maple_nn_pack_act_f16_sme2(
        dst_f16: *mut u16,
        src_f32: *const f32,
        rows: usize,
        in_dim: usize,
    );
    fn maple_nn_q4_matmul_fmopa_f16_sme2(
        out: *mut f32,
        act_f16: *const u16,
        w: *const u8,
        b: *const f32,
        seq: usize,
        k: usize,
        o: usize,
    );
    fn maple_nn_q8_matmul_fmopa_f16_sme2(
        out: *mut f32,
        act_f16: *const u16,
        w: *const u8,
        b: *const f32,
        seq: usize,
        k: usize,
        o: usize,
    );
    fn maple_nn_attn_fmopa_f16_sme2(
        out: *mut f32,
        q: *const f32,
        k: *const f32,
        v: *const f32,
        work_f32: *mut f32,
        seq_len: usize,
        num_heads: usize,
    );
    fn maple_nn_gelu_f32_sme2(buf: *mut f32, len: usize);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuantDispatch {
    pub quant_type: u32,
    pub use_fmopa_f16: bool,
    pub use_fmopa: bool,
    pub use_sme: bool,
    pub use_i8mm: bool,
    pub use_avx2: bool,
}

impl QuantDispatch {
    pub fn new(quant_type: u32) -> Self {
        let use_fmopa_f16 = has_sme2_fmopa_f16();
        let use_fmopa = !use_fmopa_f16 && has_sme_fmopa();
        Self {
            quant_type,
            use_fmopa_f16,
            use_fmopa,
            use_sme: !use_fmopa_f16 && !use_fmopa && has_sme(),
            use_i8mm: has_i8mm(),
            use_avx2: has_avx2_fma(),
        }
    }

    pub fn for_throughput(quant_type: u32) -> Self {
        Self {
            quant_type,
            use_fmopa_f16: false,
            use_fmopa: false,
            use_sme: false,
            use_i8mm: has_i8mm(),
            use_avx2: has_avx2_fma(),
        }
    }

    #[cfg(test)]
    pub fn with_i8mm(quant_type: u32, use_i8mm: bool) -> Self {
        Self {
            quant_type,
            use_fmopa_f16: false,
            use_fmopa: false,
            use_sme: false,
            use_i8mm,
            use_avx2: false,
        }
    }

    #[cfg(test)]
    pub fn with_sme(quant_type: u32, use_sme: bool) -> Self {
        Self {
            quant_type,
            use_fmopa_f16: false,
            use_fmopa: false,
            use_sme,
            use_i8mm: !use_sme && has_i8mm(),
            use_avx2: false,
        }
    }

    #[cfg(test)]
    pub fn with_fmopa(quant_type: u32, use_fmopa: bool) -> Self {
        Self {
            quant_type,
            use_fmopa_f16: false,
            use_fmopa,
            use_sme: false,
            use_i8mm: has_i8mm(),
            use_avx2: false,
        }
    }

    #[cfg(test)]
    pub fn with_fmopa_f16(quant_type: u32, use_fmopa_f16: bool) -> Self {
        Self {
            quant_type,
            use_fmopa_f16,
            use_fmopa: false,
            use_sme: false,
            use_i8mm: has_i8mm(),
            use_avx2: false,
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub fn has_i8mm() -> bool {
    use std::sync::OnceLock;
    static HAS_I8MM: OnceLock<bool> = OnceLock::new();
    *HAS_I8MM.get_or_init(|| sysctl_i32(c"hw.optional.arm.FEAT_I8MM") == Some(1))
}

#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
pub fn has_i8mm() -> bool {
    false
}

#[cfg(all(target_arch = "aarch64", target_os = "macos", maple_nn_has_sme))]
fn has_macos_sme_features(feats: &[&std::ffi::CStr]) -> bool {
    if sysctl_i32(c"hw.optional.arm.FEAT_SME") != Some(1)
        || feats.iter().any(|f| sysctl_i32(f) != Some(1))
        || sysctl_i32(c"hw.optional.arm.sme_max_svl_b") != Some(64)
    {
        return false;
    }
    // SAFETY: FEAT_SME is confirmed above; helper saves/restores d8-d15 around smstart sm.
    unsafe { maple_nn_sme_svl_b() == 64 }
}

#[cfg(all(target_arch = "aarch64", target_os = "linux", maple_nn_has_sme))]
fn has_linux_sme_features(feat_mask: std::ffi::c_ulong) -> bool {
    const AT_HWCAP2: std::ffi::c_ulong = 26;
    const HWCAP2_SME: std::ffi::c_ulong = 1 << 23;
    // SAFETY: getauxval(AT_HWCAP2) is read-only and always defined on Linux glibc/musl.
    let hwcap2 = unsafe { getauxval(AT_HWCAP2) };
    if (hwcap2 & HWCAP2_SME) == 0 || (hwcap2 & feat_mask) != feat_mask {
        return false;
    }
    // SAFETY: HWCAP2_SME is confirmed above; helper saves/restores d8-d15 around smstart sm.
    unsafe { maple_nn_sme_svl_b() == 64 }
}

pub fn has_sme() -> bool {
    #[cfg(all(target_arch = "aarch64", target_os = "macos", maple_nn_has_sme))]
    {
        use std::sync::OnceLock;
        static HAS: OnceLock<bool> = OnceLock::new();
        *HAS.get_or_init(|| has_macos_sme_features(&[c"hw.optional.arm.SME_I8I32"]))
    }
    #[cfg(all(target_arch = "aarch64", target_os = "linux", maple_nn_has_sme))]
    {
        use std::sync::OnceLock;
        static HAS: OnceLock<bool> = OnceLock::new();
        const HWCAP2_SME_I8I32: std::ffi::c_ulong = 1 << 26;
        *HAS.get_or_init(|| has_linux_sme_features(HWCAP2_SME_I8I32))
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme)))]
    {
        false
    }
}

pub fn has_sme_fmopa() -> bool {
    #[cfg(all(target_arch = "aarch64", target_os = "macos", maple_nn_has_sme))]
    {
        use std::sync::OnceLock;
        static HAS: OnceLock<bool> = OnceLock::new();
        *HAS.get_or_init(|| has_macos_sme_features(&[c"hw.optional.arm.SME_F32F32"]))
    }
    #[cfg(all(target_arch = "aarch64", target_os = "linux", maple_nn_has_sme))]
    {
        use std::sync::OnceLock;
        static HAS: OnceLock<bool> = OnceLock::new();
        const HWCAP2_SME_F32F32: std::ffi::c_ulong = 1 << 29;
        *HAS.get_or_init(|| has_linux_sme_features(HWCAP2_SME_F32F32))
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme)))]
    {
        false
    }
}

pub fn has_sme2_fmopa_f16() -> bool {
    #[cfg(all(
        target_arch = "aarch64",
        target_os = "macos",
        maple_nn_has_sme,
        maple_nn_has_sme2
    ))]
    {
        use std::sync::OnceLock;
        static HAS: OnceLock<bool> = OnceLock::new();
        *HAS.get_or_init(|| {
            has_macos_sme_features(&[c"hw.optional.arm.FEAT_SME2", c"hw.optional.arm.SME_F16F32"])
        })
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_os = "linux",
        maple_nn_has_sme,
        maple_nn_has_sme2
    ))]
    {
        use std::sync::OnceLock;
        static HAS: OnceLock<bool> = OnceLock::new();
        const HWCAP2_SME_F16F32: std::ffi::c_ulong = 1 << 27;
        const HWCAP2_SME2: std::ffi::c_ulong = 1 << 37;
        *HAS.get_or_init(|| has_linux_sme_features(HWCAP2_SME2 | HWCAP2_SME_F16F32))
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme, maple_nn_has_sme2)))]
    {
        false
    }
}

pub fn act_fmopa_buffer_len(max_seq_len: usize, max_in_dim: usize) -> usize {
    let seq_pad = max_seq_len.next_multiple_of(16);
    if has_sme_fmopa() && (cfg!(test) || !has_sme2_fmopa_f16()) {
        seq_pad.checked_mul(max_in_dim.max(96)).unwrap()
    } else if has_sme2_fmopa_f16() {
        seq_pad.checked_mul(96).unwrap()
    } else {
        0
    }
}

pub fn act_fmopa_f16_buffer_len(max_seq_len: usize, max_in_dim: usize) -> usize {
    if has_sme2_fmopa_f16() {
        max_seq_len
            .next_multiple_of(16)
            .checked_mul(max_in_dim)
            .unwrap()
    } else {
        0
    }
}

#[cfg(target_arch = "x86_64")]
pub fn has_avx2_fma() -> bool {
    std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("fma")
}

#[cfg(not(target_arch = "x86_64"))]
pub fn has_avx2_fma() -> bool {
    false
}

pub fn act_q8_buffer_bytes(max_seq_len: usize, max_in_dim: usize) -> usize {
    let padded_rows = max_seq_len.next_multiple_of(16);
    padded_rows * (max_in_dim / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES
}

#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "aarch64", maple_nn_has_sme),
    target_arch = "x86_64",
))]
pub(super) fn packed_q8_bytes(rows: usize, in_dim: usize, tile_rows: usize) -> usize {
    rows.div_ceil(tile_rows)
        .checked_mul(in_dim / Q8_BLOCK_ELEMS)
        .and_then(|n| n.checked_mul(Q8_BLOCK_BYTES * tile_rows))
        .unwrap()
}

#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "aarch64", maple_nn_has_sme),
    target_arch = "x86_64",
))]
pub(super) type QuantMmFn =
    unsafe extern "C" fn(*mut f32, *const u8, *const u8, *const f32, usize, usize, usize);

#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "aarch64", maple_nn_has_sme),
    target_arch = "x86_64",
))]
pub(super) fn call_quant_matmul(
    out: &mut [f32],
    act: &[u8],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    spec: (usize, usize),
    kernel: QuantMmFn,
) {
    let (tile_rows, weight_block_bytes) = spec;
    assert!(shape.in_dim > 0 && shape.in_dim.is_multiple_of(Q8_BLOCK_ELEMS));
    assert_eq!(out.len(), shape.seq_len.checked_mul(shape.out_dim).unwrap());
    let blocks = shape.in_dim / Q8_BLOCK_ELEMS;
    let expected_w = shape
        .out_dim
        .checked_mul(blocks)
        .and_then(|n| n.checked_mul(weight_block_bytes))
        .unwrap();
    assert_eq!(
        act.len(),
        packed_q8_bytes(shape.seq_len, shape.in_dim, tile_rows)
    );
    assert_eq!(weight.len(), expected_w);
    let bias_ptr = check_bias_ptr(bias_f32, shape.out_dim);
    if shape.seq_len == 0 || shape.out_dim == 0 {
        return;
    }
    // SAFETY: caller verified CPU feature gating; all matrix/bias byte sizes are asserted above.
    unsafe {
        kernel(
            out.as_mut_ptr(),
            act.as_ptr(),
            weight.as_ptr(),
            bias_ptr,
            shape.seq_len,
            shape.in_dim,
            shape.out_dim,
        );
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
pub fn pack_act_f32_sme(dst_sme: &mut [f32], src_f32: &[f32], rows: usize, in_dim: usize) {
    assert!(
        has_sme_fmopa(),
        "SME FMOPA requires FEAT_SME, SME_F32F32, and SVL_B == 64"
    );
    assert!(in_dim > 0 && in_dim.is_multiple_of(Q8_BLOCK_ELEMS));
    assert_eq!(src_f32.len(), rows.checked_mul(in_dim).unwrap());
    let expected = rows.next_multiple_of(16).checked_mul(in_dim).unwrap();
    assert_eq!(dst_sme.len(), expected);
    if rows == 0 {
        return;
    }
    // SAFETY: SME_F32F32, SVL_B == 64, and packed buffer lengths are asserted above.
    unsafe {
        maple_nn_pack_act_f32_sme(dst_sme.as_mut_ptr(), src_f32.as_ptr(), rows, in_dim);
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
pub fn q4_matmul_fmopa_f32(
    out: &mut [f32],
    act_f32_sme: &[f32],
    weight_q4: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
) {
    call_fmopa_matmul(
        out,
        act_f32_sme,
        weight_q4,
        bias_f32,
        shape,
        Q4_BLOCK_BYTES,
        maple_nn_q4_matmul_fmopa_f32,
    );
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
pub fn q8_matmul_fmopa_f32(
    out: &mut [f32],
    act_f32_sme: &[f32],
    weight_q8: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
) {
    call_fmopa_matmul(
        out,
        act_f32_sme,
        weight_q8,
        bias_f32,
        shape,
        Q8_BLOCK_BYTES,
        maple_nn_q8_matmul_fmopa_f32,
    );
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
fn call_fmopa_matmul<T>(
    out: &mut [f32],
    act_sme: &[T],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    weight_block_bytes: usize,
    kernel: unsafe extern "C" fn(*mut f32, *const T, *const u8, *const f32, usize, usize, usize),
) {
    assert!(shape.in_dim > 0 && shape.in_dim.is_multiple_of(Q8_BLOCK_ELEMS));
    assert_eq!(out.len(), shape.seq_len.checked_mul(shape.out_dim).unwrap());
    let expected_a = shape
        .seq_len
        .next_multiple_of(16)
        .checked_mul(shape.in_dim)
        .unwrap();
    let expected_w = shape
        .out_dim
        .checked_mul(shape.in_dim / Q8_BLOCK_ELEMS)
        .and_then(|n| n.checked_mul(weight_block_bytes))
        .unwrap();
    assert_eq!(act_sme.len(), expected_a);
    assert_eq!(weight.len(), expected_w);
    let bias_ptr = check_bias_ptr(bias_f32, shape.out_dim);
    if shape.seq_len == 0 || shape.out_dim == 0 {
        return;
    }
    // SAFETY: caller verified SME feature gating; all tensor/bias byte lengths are asserted above.
    unsafe {
        kernel(
            out.as_mut_ptr(),
            act_sme.as_ptr(),
            weight.as_ptr(),
            bias_ptr,
            shape.seq_len,
            shape.in_dim,
            shape.out_dim,
        );
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
pub fn pack_act_f16_sme2(dst_f16: &mut [u16], src_f32: &[f32], rows: usize, in_dim: usize) {
    assert!(
        has_sme2_fmopa_f16(),
        "SME2 F16F32 requires FEAT_SME, FEAT_SME2, SME_F16F32, and SVL_B == 64"
    );
    assert!(in_dim > 0 && in_dim.is_multiple_of(Q8_BLOCK_ELEMS));
    assert_eq!(src_f32.len(), rows.checked_mul(in_dim).unwrap());
    let expected = rows.next_multiple_of(16).checked_mul(in_dim).unwrap();
    assert_eq!(dst_f16.len(), expected);
    if rows == 0 {
        return;
    }
    // SAFETY: SME2 + SME_F16F32 + SVL_B == 64 and buffer lengths are asserted above.
    unsafe {
        maple_nn_pack_act_f16_sme2(dst_f16.as_mut_ptr(), src_f32.as_ptr(), rows, in_dim);
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
pub fn q4_matmul_fmopa_f16_sme2(
    out: &mut [f32],
    act_f16_sme2: &[u16],
    weight_q4: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
) {
    assert!(
        has_sme2_fmopa_f16(),
        "SME2 F16F32 requires FEAT_SME, FEAT_SME2, SME_F16F32, and SVL_B == 64"
    );
    call_fmopa_matmul(
        out,
        act_f16_sme2,
        weight_q4,
        bias_f32,
        shape,
        Q4_BLOCK_BYTES,
        maple_nn_q4_matmul_fmopa_f16_sme2,
    );
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
pub fn q8_matmul_fmopa_f16_sme2(
    out: &mut [f32],
    act_f16_sme2: &[u16],
    weight_q8: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
) {
    assert!(
        has_sme2_fmopa_f16(),
        "SME2 F16F32 requires FEAT_SME, FEAT_SME2, SME_F16F32, and SVL_B == 64"
    );
    call_fmopa_matmul(
        out,
        act_f16_sme2,
        weight_q8,
        bias_f32,
        shape,
        Q8_BLOCK_BYTES,
        maple_nn_q8_matmul_fmopa_f16_sme2,
    );
}

pub fn prepare_act_fmopa(
    dst_sme_scratch: &mut [f32],
    act_f32: &[f32],
    seq_len: usize,
    in_dim: usize,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    {
        let needed = seq_len.next_multiple_of(16).checked_mul(in_dim).unwrap();
        pack_act_f32_sme(&mut dst_sme_scratch[..needed], act_f32, seq_len, in_dim);
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme)))]
    {
        let _ = (dst_sme_scratch, act_f32, seq_len, in_dim);
        panic!("FMOPA requires aarch64 built with SME support");
    }
}

pub fn quant_matmul_fmopa_f32(
    out: &mut [f32],
    act_f32_sme_scratch: &[f32],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    quant_type: u32,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    {
        assert!(
            has_sme_fmopa(),
            "SME FMOPA requires FEAT_SME, SME_F32F32, and SVL_B == 64"
        );
        let needed = shape
            .seq_len
            .next_multiple_of(16)
            .checked_mul(shape.in_dim)
            .unwrap();
        match quant_type {
            QUANT_Q4_0_F32 => {
                q4_matmul_fmopa_f32(out, &act_f32_sme_scratch[..needed], weight, bias_f32, shape);
            }
            QUANT_Q8_0_F32 => {
                q8_matmul_fmopa_f32(out, &act_f32_sme_scratch[..needed], weight, bias_f32, shape);
            }
            _ => panic!("unsupported quant_type {quant_type}"),
        }
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme)))]
    {
        let _ = (
            out,
            act_f32_sme_scratch,
            weight,
            bias_f32,
            shape,
            quant_type,
        );
        panic!("FMOPA requires aarch64 built with SME support");
    }
}

pub fn prepare_act_fmopa_f16(
    dst_f16_scratch: &mut [u16],
    act_f32: &[f32],
    seq_len: usize,
    in_dim: usize,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
    {
        let needed = seq_len.next_multiple_of(16).checked_mul(in_dim).unwrap();
        pack_act_f16_sme2(&mut dst_f16_scratch[..needed], act_f32, seq_len, in_dim);
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme2)))]
    {
        let _ = (dst_f16_scratch, act_f32, seq_len, in_dim);
        panic!("SME2 F16F32 FMOPA requires aarch64 built with SME2 support");
    }
}

pub fn quant_matmul_fmopa_f16(
    out: &mut [f32],
    act_f16_scratch: &[u16],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    quant_type: u32,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
    {
        let needed = shape
            .seq_len
            .next_multiple_of(16)
            .checked_mul(shape.in_dim)
            .unwrap();
        match quant_type {
            QUANT_Q4_0_F32 => {
                q4_matmul_fmopa_f16_sme2(out, &act_f16_scratch[..needed], weight, bias_f32, shape);
            }
            QUANT_Q8_0_F32 => {
                q8_matmul_fmopa_f16_sme2(out, &act_f16_scratch[..needed], weight, bias_f32, shape);
            }
            _ => panic!("unsupported quant_type {quant_type}"),
        }
    }
    #[cfg(not(all(target_arch = "aarch64", maple_nn_has_sme2)))]
    {
        let _ = (out, act_f16_scratch, weight, bias_f32, shape, quant_type);
        panic!("SME2 F16F32 FMOPA requires aarch64 built with SME2 support");
    }
}

pub fn prepare_act(
    act_q8_scratch: &mut [u8],
    act_f32: &[f32],
    seq_len: usize,
    in_dim: usize,
    dispatch: QuantDispatch,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    if dispatch.use_sme && seq_len > 1 {
        let needed = seq_len
            .div_ceil(16)
            .checked_mul(in_dim / Q8_BLOCK_ELEMS)
            .and_then(|n| n.checked_mul(Q8_BLOCK_BYTES * 16))
            .unwrap();
        super::quantize_act_q8_sme(&mut act_q8_scratch[..needed], act_f32, seq_len, in_dim);
        return;
    }
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        if dispatch.use_i8mm && seq_len > 1 {
            let needed = seq_len
                .div_ceil(2)
                .checked_mul(in_dim / Q8_BLOCK_ELEMS)
                .and_then(|n| n.checked_mul(Q8_BLOCK_BYTES * 2))
                .unwrap();
            super::quantize_act_q8_i8mm(&mut act_q8_scratch[..needed], act_f32, seq_len, in_dim);
        } else {
            let needed = seq_len
                .checked_mul(in_dim / Q8_BLOCK_ELEMS)
                .and_then(|n| n.checked_mul(Q8_BLOCK_BYTES))
                .unwrap();
            super::quantize_act_q8(&mut act_q8_scratch[..needed], act_f32, seq_len, in_dim);
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if dispatch.use_avx2 {
            let needed = seq_len
                .checked_mul(in_dim / Q8_BLOCK_ELEMS)
                .and_then(|n| n.checked_mul(Q8_BLOCK_BYTES))
                .unwrap();
            super::quantize_act_q8_avx2(&mut act_q8_scratch[..needed], act_f32, seq_len, in_dim);
        }
    }
    #[cfg(all(
        not(all(target_arch = "aarch64", target_os = "macos")),
        not(target_arch = "x86_64")
    ))]
    {
        let _ = (act_q8_scratch, act_f32, seq_len, in_dim, dispatch);
    }
}

#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "aarch64", maple_nn_has_sme),
    target_arch = "x86_64",
))]
fn dispatch_quant_q4_q8(
    out: &mut [f32],
    act_q8_scratch: &[u8],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    quant_type: u32,
    pair: (usize, QuantMmFn, QuantMmFn),
) {
    let (tile_rows, q4_fn, q8_fn) = pair;
    let needed = packed_q8_bytes(shape.seq_len, shape.in_dim, tile_rows);
    let (block_bytes, kernel) = match quant_type {
        QUANT_Q4_0_F32 => (Q4_BLOCK_BYTES, q4_fn),
        QUANT_Q8_0_F32 => (Q8_BLOCK_BYTES, q8_fn),
        _ => panic!("unsupported quant_type {quant_type}"),
    };
    call_quant_matmul(
        out,
        &act_q8_scratch[..needed],
        weight,
        bias_f32,
        shape,
        (tile_rows, block_bytes),
        kernel,
    );
}

#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
fn dispatch_f32_fallback(
    out: &mut [f32],
    act_f32: &[f32],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    quant_type: u32,
) {
    match quant_type {
        QUANT_Q4_0_F32 => q4_matmul_f32(
            out,
            act_f32,
            weight,
            bias_f32,
            shape.seq_len,
            shape.in_dim,
            shape.out_dim,
        ),
        QUANT_Q8_0_F32 => q8_matmul_f32(
            out,
            act_f32,
            weight,
            bias_f32,
            shape.seq_len,
            shape.in_dim,
            shape.out_dim,
        ),
        _ => panic!("unsupported quant_type {quant_type}"),
    }
}

pub fn quant_matmul_prepared_f32(
    out: &mut [f32],
    act_f32: &[f32],
    act_q8_scratch: &[u8],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    dispatch: QuantDispatch,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    if dispatch.use_sme && shape.seq_len > 1 {
        let _ = act_f32;
        assert!(
            has_sme(),
            "SME requires FEAT_SME, SME_I8I32, and SVL_B == 64"
        );
        let pair = (
            16,
            maple_nn_q4_q8_matmul_sme_f32 as QuantMmFn,
            maple_nn_q8_q8_matmul_sme_f32 as QuantMmFn,
        );
        dispatch_quant_q4_q8(
            out,
            act_q8_scratch,
            weight,
            bias_f32,
            shape,
            dispatch.quant_type,
            pair,
        );
        return;
    }
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let _ = act_f32;
        let pair = if dispatch.use_i8mm && shape.seq_len > 1 {
            assert!(has_i8mm(), "SMMLA requires FEAT_I8MM");
            (
                2,
                maple_nn_q4_q8_matmul_smmla_f32 as QuantMmFn,
                maple_nn_q8_q8_matmul_smmla_f32 as QuantMmFn,
            )
        } else {
            (
                1,
                maple_nn_q4_q8_matmul_f32 as QuantMmFn,
                maple_nn_q8_q8_matmul_f32 as QuantMmFn,
            )
        };
        dispatch_quant_q4_q8(
            out,
            act_q8_scratch,
            weight,
            bias_f32,
            shape,
            dispatch.quant_type,
            pair,
        );
    }
    #[cfg(target_arch = "x86_64")]
    {
        if dispatch.use_avx2 {
            let _ = act_f32;
            assert!(has_avx2_fma(), "AVX2+FMA fast path requires avx2 and fma");
            let pair = (
                1,
                maple_nn_q4_q8_matmul_avx2_f32 as QuantMmFn,
                maple_nn_q8_q8_matmul_avx2_f32 as QuantMmFn,
            );
            dispatch_quant_q4_q8(
                out,
                act_q8_scratch,
                weight,
                bias_f32,
                shape,
                dispatch.quant_type,
                pair,
            );
            return;
        }
        let _ = act_q8_scratch;
        dispatch_f32_fallback(out, act_f32, weight, bias_f32, shape, dispatch.quant_type);
    }
    #[cfg(all(
        not(all(target_arch = "aarch64", target_os = "macos")),
        not(target_arch = "x86_64")
    ))]
    {
        let _ = act_q8_scratch;
        dispatch_f32_fallback(out, act_f32, weight, bias_f32, shape, dispatch.quant_type);
    }
}

pub fn quant_linear_f32(
    out: &mut [f32],
    act_f32: &[f32],
    act_q8_scratch: &mut [u8],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    dispatch: QuantDispatch,
) {
    prepare_act(
        act_q8_scratch,
        act_f32,
        shape.seq_len,
        shape.in_dim,
        dispatch,
    );
    quant_matmul_prepared_f32(
        out,
        act_f32,
        act_q8_scratch,
        weight,
        bias_f32,
        shape,
        dispatch,
    );
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
fn check_attn_fmopa_args(out: &[f32], q: &[f32], k: &[f32], v: &[f32], shape: AttnShape) -> bool {
    let hidden = shape.num_heads.checked_mul(64).unwrap();
    let total = shape.seq_len.checked_mul(hidden).unwrap();
    assert_eq!(out.len(), total);
    assert_eq!(q.len(), total);
    assert_eq!(k.len(), total);
    assert_eq!(v.len(), total);
    shape.seq_len > 0 && shape.num_heads > 0
}

pub fn attn_fmopa_f32(
    out: &mut [f32],
    q: &[f32],
    k: &[f32],
    v: &[f32],
    work_f32: &mut [f32],
    scores_scratch: &mut [f32],
    shape: AttnShape,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    {
        let seq_pad = shape.seq_len.next_multiple_of(16);
        let needed = seq_pad.checked_mul(96).unwrap();
        if has_sme_fmopa() && shape.head_dim == 64 && work_f32.len() >= needed {
            if check_attn_fmopa_args(out, q, k, v, shape) {
                // SAFETY: SME_F32F32, SVL_B == 64, head_dim == 64, and lengths asserted above.
                unsafe {
                    maple_nn_attn_fmopa_f32(
                        out.as_mut_ptr(),
                        q.as_ptr(),
                        k.as_ptr(),
                        v.as_ptr(),
                        work_f32.as_mut_ptr(),
                        shape.seq_len,
                        shape.num_heads,
                    );
                }
            }
            return;
        }
    }
    let _ = work_f32;
    attn_f32(out, q, k, v, scores_scratch, shape);
}

pub fn attn_fmopa_f16_sme2(
    out: &mut [f32],
    q: &[f32],
    k: &[f32],
    v: &[f32],
    work_f32: &mut [f32],
    scores_scratch: &mut [f32],
    shape: AttnShape,
) {
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
    {
        let seq_pad = shape.seq_len.next_multiple_of(16);
        let needed = seq_pad.checked_mul(96).unwrap();
        if has_sme2_fmopa_f16() && shape.head_dim == 64 && work_f32.len() >= needed {
            if check_attn_fmopa_args(out, q, k, v, shape) {
                // SAFETY: SME2 + SME_F16F32 + SVL_B == 64, head_dim == 64, lengths asserted above.
                unsafe {
                    maple_nn_attn_fmopa_f16_sme2(
                        out.as_mut_ptr(),
                        q.as_ptr(),
                        k.as_ptr(),
                        v.as_ptr(),
                        work_f32.as_mut_ptr(),
                        shape.seq_len,
                        shape.num_heads,
                    );
                }
            }
            return;
        }
    }
    attn_fmopa_f32(out, q, k, v, work_f32, scores_scratch, shape);
}

pub fn gelu_f32_sme2(buf: &mut [f32]) {
    if buf.is_empty() {
        return;
    }
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
    if has_sme2_fmopa_f16() {
        // SAFETY: SME2 + SVL_B == 64 verified by has_sme2_fmopa_f16; valid mutable slice.
        unsafe { maple_nn_gelu_f32_sme2(buf.as_mut_ptr(), buf.len()) };
        return;
    }
    super::gelu_f32(buf);
}
