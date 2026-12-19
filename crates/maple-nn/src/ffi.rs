#[path = "ffi_dispatch.rs"]
mod dispatch;
pub use dispatch::*;

use crate::format::{
    Q4_BLOCK_BYTES, Q4_BLOCK_ELEMS, Q8_BLOCK_BYTES, Q8_BLOCK_ELEMS, QUANT_Q4_0_F32, QUANT_Q8_0_F32,
};

unsafe extern "C" {
    fn maple_nn_embed_lookup_q8(
        out_f32: *mut f32,
        word_q8: *const u8,
        pos_f32: *const f32,
        type0_f32: *const f32,
        token_ids: *const u32,
        seq_len: usize,
        hidden: usize,
        pad_idx: u32,
    );

    fn maple_nn_embed_lookup_q4(
        out_f32: *mut f32,
        word_q4: *const u8,
        pos_f32: *const f32,
        type0_f32: *const f32,
        token_ids: *const u32,
        seq_len: usize,
        hidden: usize,
        pad_idx: u32,
    );

    fn maple_nn_layernorm_f32(
        dst: *mut f32,
        src: *const f32,
        gamma: *const f32,
        beta: *const f32,
        rows: usize,
        dim: usize,
        eps: f32,
    );

    fn maple_nn_add_layernorm_f32(
        dst: *mut f32,
        residual: *const f32,
        gamma: *const f32,
        beta: *const f32,
        rows: usize,
        dim: usize,
        eps: f32,
    );

    #[cfg(any(test, not(all(target_arch = "aarch64", target_os = "macos"))))]
    fn maple_nn_q8_matmul_f32(
        out: *mut f32,
        act_f32: *const f32,
        weight_q8: *const u8,
        bias_f32: *const f32,
        seq_len: usize,
        in_dim: usize,
        out_dim: usize,
    );

    #[cfg(any(test, not(all(target_arch = "aarch64", target_os = "macos"))))]
    fn maple_nn_q4_matmul_f32(
        out: *mut f32,
        act_f32: *const f32,
        weight_q4: *const u8,
        bias_f32: *const f32,
        seq_len: usize,
        in_dim: usize,
        out_dim: usize,
    );

    #[cfg(test)]
    fn maple_nn_add_residual_f32(dst: *mut f32, residual: *const f32, len: usize);

    fn maple_nn_gelu_f32(buf: *mut f32, len: usize);

    fn maple_nn_attn_f32(
        out: *mut f32,
        q: *const f32,
        k: *const f32,
        v: *const f32,
        scores_scratch: *mut f32,
        seq_len: usize,
        num_heads: usize,
        head_dim: usize,
    );

    fn maple_nn_attn_cls_f32(
        out: *mut f32,
        q: *const f32,
        k: *const f32,
        v: *const f32,
        scores_scratch: *mut f32,
        seq_len: usize,
        num_heads: usize,
        head_dim: usize,
    );

    fn maple_nn_tanh_f32(buf: *mut f32, len: usize);

    fn maple_nn_matvec_f32(
        out: *mut f32,
        x: *const f32,
        w: *const f32,
        b: *const f32,
        in_dim: usize,
        out_dim: usize,
    );

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn sysctlbyname(
        name: *const std::ffi::c_char,
        oldp: *mut std::ffi::c_void,
        oldlenp: *mut usize,
        newp: *const std::ffi::c_void,
        newlen: usize,
    ) -> std::ffi::c_int;

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn maple_nn_quantize_act_q8(dst_q8: *mut u8, src_f32: *const f32, rows: usize, in_dim: usize);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn maple_nn_quantize_act_q8_i8mm(
        dst_pair: *mut u8,
        src_f32: *const f32,
        rows: usize,
        in_dim: usize,
    );
    #[cfg(all(target_arch = "aarch64", target_os = "linux", maple_nn_has_sme))]
    fn getauxval(kind: std::ffi::c_ulong) -> std::ffi::c_ulong;
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    fn maple_nn_sme_svl_b() -> usize;
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    fn maple_nn_quantize_act_q8_sme(
        dst_sme: *mut u8,
        src_f32: *const f32,
        rows: usize,
        in_dim: usize,
    );
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    fn maple_nn_pack_act_f32_sme(
        dst_sme: *mut f32,
        src_f32: *const f32,
        rows: usize,
        in_dim: usize,
    );
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
    fn maple_nn_attn_fmopa_f32(
        out: *mut f32,
        q: *const f32,
        k: *const f32,
        v: *const f32,
        work_f32: *mut f32,
        seq_len: usize,
        num_heads: usize,
    );
    #[cfg(target_arch = "x86_64")]
    fn maple_nn_quantize_act_q8_avx2(
        dst_q8: *mut u8,
        src_f32: *const f32,
        rows: usize,
        in_dim: usize,
    );
}

macro_rules! extern_qmm {
    ($($(#[$meta:meta])* fn $name:ident($act_ty:ty);)*) => {
        unsafe extern "C" {
            $($(#[$meta])* fn $name(out: *mut f32, act: $act_ty, w: *const u8, b: *const f32, seq: usize, k: usize, o: usize);)*
        }
    };
}

extern_qmm! {
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] fn maple_nn_q8_q8_matmul_f32(*const u8);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] fn maple_nn_q4_q8_matmul_f32(*const u8);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] fn maple_nn_q4_q8_matmul_smmla_f32(*const u8);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] fn maple_nn_q8_q8_matmul_smmla_f32(*const u8);
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))] fn maple_nn_q4_q8_matmul_sme_f32(*const u8);
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))] fn maple_nn_q8_q8_matmul_sme_f32(*const u8);
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))] fn maple_nn_q4_matmul_fmopa_f32(*const f32);
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))] fn maple_nn_q8_matmul_fmopa_f32(*const f32);
    #[cfg(target_arch = "x86_64")] fn maple_nn_q4_q8_matmul_avx2_f32(*const u8);
    #[cfg(target_arch = "x86_64")] fn maple_nn_q8_q8_matmul_avx2_f32(*const u8);
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn sysctl_i32(name: &std::ffi::CStr) -> Option<i32> {
    let mut val: i32 = 0;
    let mut len = std::mem::size_of::<i32>();
    // SAFETY: caller supplies a static NUL-terminated sysctl name and writable i32 buffer.
    let rc = unsafe {
        sysctlbyname(
            name.as_ptr(),
            (&raw mut val).cast(),
            &raw mut len,
            std::ptr::null(),
            0,
        )
    };
    (rc == 0 && len == std::mem::size_of::<i32>()).then_some(val)
}

#[derive(Debug, Clone, Copy)]
pub struct MatMulShape {
    pub seq_len: usize,
    pub in_dim: usize,
    pub out_dim: usize,
}

#[derive(Debug, Clone, Copy)]
pub struct EmbedConfig {
    pub hidden: usize,
    pub pad_idx: u32,
    pub quant_type: u32,
}

pub fn embed_lookup(
    out_f32: &mut [f32],
    word_quant: &[u8],
    pos_f32: &[f32],
    type0_f32: &[f32],
    token_ids: &[u32],
    cfg: EmbedConfig,
) {
    match cfg.quant_type {
        QUANT_Q8_0_F32 => embed_lookup_q8(
            out_f32,
            word_quant,
            pos_f32,
            type0_f32,
            token_ids,
            cfg.hidden,
            cfg.pad_idx,
        ),
        QUANT_Q4_0_F32 => embed_lookup_q4(
            out_f32,
            word_quant,
            pos_f32,
            type0_f32,
            token_ids,
            cfg.hidden,
            cfg.pad_idx,
        ),
        _ => panic!("unsupported quant_type {}", cfg.quant_type),
    }
}

struct BlockLayout {
    elems: usize,
    bytes: usize,
}

fn check_embed_args(
    lens: (usize, usize, usize, usize),
    token_ids: &[u32],
    hidden: usize,
    pad_idx: u32,
    blk: BlockLayout,
) -> bool {
    let (out_len, word_len, pos_len, type0_len) = lens;
    let seq_len = token_ids.len();
    assert!(hidden > 0 && hidden.is_multiple_of(blk.elems));
    assert_eq!(out_len, seq_len.checked_mul(hidden).unwrap());
    assert_eq!(type0_len, hidden);
    if seq_len == 0 {
        return false;
    }
    let row_bytes = (hidden / blk.elems) * blk.bytes;
    assert_eq!(word_len % row_bytes, 0);
    let vocab_size = word_len / row_bytes;
    for &tid in token_ids {
        assert!((tid as usize) < vocab_size, "token id out of bounds");
    }
    assert_eq!(pos_len % hidden, 0);
    let max_pos = pos_len / hidden;
    let end_pos = (pad_idx as usize)
        .checked_add(1)
        .and_then(|v| v.checked_add(seq_len))
        .expect("position index overflow");
    assert!(end_pos <= max_pos, "position index out of bounds");
    true
}

pub fn embed_lookup_q4(
    out_f32: &mut [f32],
    word_q4: &[u8],
    pos_f32: &[f32],
    type0_f32: &[f32],
    token_ids: &[u32],
    hidden: usize,
    pad_idx: u32,
) {
    let lens = (out_f32.len(), word_q4.len(), pos_f32.len(), type0_f32.len());
    let blk = BlockLayout {
        elems: Q4_BLOCK_ELEMS,
        bytes: Q4_BLOCK_BYTES,
    };
    if !check_embed_args(lens, token_ids, hidden, pad_idx, blk) {
        return;
    }
    // SAFETY: all slice lengths, token indices, and position bounds are asserted above.
    unsafe {
        maple_nn_embed_lookup_q4(
            out_f32.as_mut_ptr(),
            word_q4.as_ptr(),
            pos_f32.as_ptr(),
            type0_f32.as_ptr(),
            token_ids.as_ptr(),
            token_ids.len(),
            hidden,
            pad_idx,
        );
    }
}

pub fn embed_lookup_q8(
    out_f32: &mut [f32],
    word_q8: &[u8],
    pos_f32: &[f32],
    type0_f32: &[f32],
    token_ids: &[u32],
    hidden: usize,
    pad_idx: u32,
) {
    let lens = (out_f32.len(), word_q8.len(), pos_f32.len(), type0_f32.len());
    let blk = BlockLayout {
        elems: Q8_BLOCK_ELEMS,
        bytes: Q8_BLOCK_BYTES,
    };
    if !check_embed_args(lens, token_ids, hidden, pad_idx, blk) {
        return;
    }
    // SAFETY: all slice lengths, token indices, and position bounds are asserted above.
    unsafe {
        maple_nn_embed_lookup_q8(
            out_f32.as_mut_ptr(),
            word_q8.as_ptr(),
            pos_f32.as_ptr(),
            type0_f32.as_ptr(),
            token_ids.as_ptr(),
            token_ids.len(),
            hidden,
            pad_idx,
        );
    }
}

struct LnParams<'a> {
    gamma: &'a [f32],
    beta: &'a [f32],
    rows: usize,
    dim: usize,
    eps: f32,
}

pub fn layernorm_f32_in_place(
    buf: &mut [f32],
    gamma: &[f32],
    beta: &[f32],
    rows: usize,
    dim: usize,
    eps: f32,
) {
    assert_eq!(buf.len(), rows.checked_mul(dim).unwrap());
    assert_eq!((gamma.len(), beta.len()), (dim, dim));
    if rows == 0 || dim == 0 {
        return;
    }
    // SAFETY: buffer sizes are asserted above; assembly reads src before overwriting dst.
    unsafe {
        maple_nn_layernorm_f32(
            buf.as_mut_ptr(),
            buf.as_ptr(),
            gamma.as_ptr(),
            beta.as_ptr(),
            rows,
            dim,
            eps,
        );
    }
}

pub fn add_layernorm_f32_in_place(
    dst: &mut [f32],
    residual: &[f32],
    gamma: &[f32],
    beta: &[f32],
    rows: usize,
    dim: usize,
    eps: f32,
) {
    let p = LnParams {
        gamma,
        beta,
        rows,
        dim,
        eps,
    };
    call_layernorm_pair(dst, residual, p, maple_nn_add_layernorm_f32);
}

#[cfg(test)]
pub fn layernorm_f32(
    dst: &mut [f32],
    src: &[f32],
    gamma: &[f32],
    beta: &[f32],
    rows: usize,
    dim: usize,
    eps: f32,
) {
    let p = LnParams {
        gamma,
        beta,
        rows,
        dim,
        eps,
    };
    call_layernorm_pair(dst, src, p, maple_nn_layernorm_f32);
}

fn call_layernorm_pair(
    dst: &mut [f32],
    other: &[f32],
    p: LnParams<'_>,
    kernel: unsafe extern "C" fn(*mut f32, *const f32, *const f32, *const f32, usize, usize, f32),
) {
    let expected = p.rows.checked_mul(p.dim).unwrap();
    assert_eq!((dst.len(), other.len()), (expected, expected));
    assert_eq!((p.gamma.len(), p.beta.len()), (p.dim, p.dim));
    if p.rows == 0 || p.dim == 0 {
        return;
    }
    // SAFETY: all slice lengths are asserted above.
    unsafe {
        kernel(
            dst.as_mut_ptr(),
            other.as_ptr(),
            p.gamma.as_ptr(),
            p.beta.as_ptr(),
            p.rows,
            p.dim,
            p.eps,
        )
    }
}

#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "aarch64", maple_nn_has_sme),
    target_arch = "x86_64",
))]
fn call_quantize_act(
    dst_q8: &mut [u8],
    src_f32: &[f32],
    rows: usize,
    in_dim: usize,
    tile_rows: usize,
    kernel: unsafe extern "C" fn(*mut u8, *const f32, usize, usize),
) {
    assert!(in_dim > 0 && in_dim.is_multiple_of(Q8_BLOCK_ELEMS));
    assert_eq!(src_f32.len(), rows.checked_mul(in_dim).unwrap());
    assert_eq!(dst_q8.len(), packed_q8_bytes(rows, in_dim, tile_rows));
    if rows == 0 {
        return;
    }
    // SAFETY: caller verified CPU feature gating; source/destination byte lengths asserted above.
    unsafe { kernel(dst_q8.as_mut_ptr(), src_f32.as_ptr(), rows, in_dim) }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub fn quantize_act_q8(dst_q8: &mut [u8], src_f32: &[f32], rows: usize, in_dim: usize) {
    call_quantize_act(dst_q8, src_f32, rows, in_dim, 1, maple_nn_quantize_act_q8);
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub fn quantize_act_q8_i8mm(dst_pair: &mut [u8], src_f32: &[f32], rows: usize, in_dim: usize) {
    call_quantize_act(
        dst_pair,
        src_f32,
        rows,
        in_dim,
        2,
        maple_nn_quantize_act_q8_i8mm,
    );
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
pub fn quantize_act_q8_sme(dst_sme: &mut [u8], src_f32: &[f32], rows: usize, in_dim: usize) {
    assert!(
        has_sme(),
        "SME requires FEAT_SME, SME_I8I32, and SVL_B == 64"
    );
    call_quantize_act(
        dst_sme,
        src_f32,
        rows,
        in_dim,
        16,
        maple_nn_quantize_act_q8_sme,
    );
}

#[cfg(target_arch = "x86_64")]
pub fn quantize_act_q8_avx2(dst_q8: &mut [u8], src_f32: &[f32], rows: usize, in_dim: usize) {
    assert!(has_avx2_fma(), "AVX2+FMA fast path requires avx2 and fma");
    call_quantize_act(
        dst_q8,
        src_f32,
        rows,
        in_dim,
        1,
        maple_nn_quantize_act_q8_avx2,
    );
}

fn check_bias_ptr(bias_f32: Option<&[f32]>, out_dim: usize) -> *const f32 {
    match bias_f32 {
        Some(b) => {
            assert_eq!(b.len(), out_dim);
            b.as_ptr()
        }
        None => std::ptr::null(),
    }
}

#[cfg(test)]
macro_rules! def_quant_mm {
    ($($(#[$meta:meta])* $pub_fn:ident => $ext_fn:ident ($tile:expr, $blk:expr, $gate:expr, $msg:expr);)*) => {
        $($(#[$meta])*
        pub fn $pub_fn(out: &mut [f32], act: &[u8], weight: &[u8], bias_f32: Option<&[f32]>, shape: MatMulShape) {
            assert!($gate, $msg);
            call_quant_matmul(out, act, weight, bias_f32, shape, ($tile, $blk), $ext_fn);
        })*
    };
}

#[cfg(test)]
def_quant_mm! {
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] q8_q8_matmul_f32 => maple_nn_q8_q8_matmul_f32(1, Q8_BLOCK_BYTES, true, "");
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] q4_q8_matmul_f32 => maple_nn_q4_q8_matmul_f32(1, Q4_BLOCK_BYTES, true, "");
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] q4_q8_matmul_smmla_f32 => maple_nn_q4_q8_matmul_smmla_f32(2, Q4_BLOCK_BYTES, has_i8mm(), "SMMLA requires FEAT_I8MM");
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))] q8_q8_matmul_smmla_f32 => maple_nn_q8_q8_matmul_smmla_f32(2, Q8_BLOCK_BYTES, has_i8mm(), "SMMLA requires FEAT_I8MM");
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))] q4_q8_matmul_sme_f32 => maple_nn_q4_q8_matmul_sme_f32(16, Q4_BLOCK_BYTES, has_sme(), "SME requires FEAT_SME, SME_I8I32, and SVL_B == 64");
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme))] q8_q8_matmul_sme_f32 => maple_nn_q8_q8_matmul_sme_f32(16, Q8_BLOCK_BYTES, has_sme(), "SME requires FEAT_SME, SME_I8I32, and SVL_B == 64");
    #[cfg(target_arch = "x86_64")] q4_q8_matmul_avx2_f32 => maple_nn_q4_q8_matmul_avx2_f32(1, Q4_BLOCK_BYTES, has_avx2_fma(), "AVX2+FMA fast path requires avx2 and fma");
    #[cfg(target_arch = "x86_64")] q8_q8_matmul_avx2_f32 => maple_nn_q8_q8_matmul_avx2_f32(1, Q8_BLOCK_BYTES, has_avx2_fma(), "AVX2+FMA fast path requires avx2 and fma");
}

#[cfg(any(test, not(all(target_arch = "aarch64", target_os = "macos"))))]
fn call_f32_matmul(
    out: &mut [f32],
    act_f32: &[f32],
    weight: &[u8],
    bias_f32: Option<&[f32]>,
    shape: MatMulShape,
    blk: BlockLayout,
    kernel: unsafe extern "C" fn(*mut f32, *const f32, *const u8, *const f32, usize, usize, usize),
) {
    assert!(shape.in_dim > 0 && shape.in_dim.is_multiple_of(blk.elems));
    assert_eq!(out.len(), shape.seq_len.checked_mul(shape.out_dim).unwrap());
    assert_eq!(
        act_f32.len(),
        shape.seq_len.checked_mul(shape.in_dim).unwrap()
    );
    let expected_w = shape
        .out_dim
        .checked_mul(shape.in_dim / blk.elems)
        .and_then(|n| n.checked_mul(blk.bytes))
        .unwrap();
    assert_eq!(weight.len(), expected_w);
    let bias_ptr = check_bias_ptr(bias_f32, shape.out_dim);
    if shape.seq_len == 0 || shape.out_dim == 0 {
        return;
    }
    // SAFETY: all matrix/vector byte sizes are asserted above.
    unsafe {
        kernel(
            out.as_mut_ptr(),
            act_f32.as_ptr(),
            weight.as_ptr(),
            bias_ptr,
            shape.seq_len,
            shape.in_dim,
            shape.out_dim,
        )
    }
}

#[cfg(any(test, not(all(target_arch = "aarch64", target_os = "macos"))))]
pub fn q4_matmul_f32(
    out: &mut [f32],
    act_f32: &[f32],
    weight_q4: &[u8],
    bias_f32: Option<&[f32]>,
    seq_len: usize,
    in_dim: usize,
    out_dim: usize,
) {
    let shape = MatMulShape {
        seq_len,
        in_dim,
        out_dim,
    };
    let blk = BlockLayout {
        elems: Q4_BLOCK_ELEMS,
        bytes: Q4_BLOCK_BYTES,
    };
    call_f32_matmul(
        out,
        act_f32,
        weight_q4,
        bias_f32,
        shape,
        blk,
        maple_nn_q4_matmul_f32,
    );
}

#[cfg(any(test, not(all(target_arch = "aarch64", target_os = "macos"))))]
pub fn q8_matmul_f32(
    out: &mut [f32],
    act_f32: &[f32],
    weight_q8: &[u8],
    bias_f32: Option<&[f32]>,
    seq_len: usize,
    in_dim: usize,
    out_dim: usize,
) {
    let shape = MatMulShape {
        seq_len,
        in_dim,
        out_dim,
    };
    let blk = BlockLayout {
        elems: Q8_BLOCK_ELEMS,
        bytes: Q8_BLOCK_BYTES,
    };
    call_f32_matmul(
        out,
        act_f32,
        weight_q8,
        bias_f32,
        shape,
        blk,
        maple_nn_q8_matmul_f32,
    );
}

#[cfg(test)]
pub fn add_residual_f32(dst: &mut [f32], residual: &[f32]) {
    assert_eq!(dst.len(), residual.len());
    if dst.is_empty() {
        return;
    }
    // SAFETY: slices have identical length and valid pointers.
    unsafe {
        maple_nn_add_residual_f32(dst.as_mut_ptr(), residual.as_ptr(), dst.len());
    }
}

pub fn gelu_f32(buf: &mut [f32]) {
    if buf.is_empty() {
        return;
    }
    // SAFETY: valid mutable slice pointer and length.
    unsafe {
        maple_nn_gelu_f32(buf.as_mut_ptr(), buf.len());
    }
}

#[derive(Debug, Clone, Copy)]
pub struct AttnShape {
    pub seq_len: usize,
    pub num_heads: usize,
    pub head_dim: usize,
}

type AttnFn = unsafe extern "C" fn(
    *mut f32,
    *const f32,
    *const f32,
    *const f32,
    *mut f32,
    usize,
    usize,
    usize,
);

fn call_attn(
    out: &mut [f32],
    qkv: (&[f32], &[f32], &[f32]),
    scores_scratch: &mut [f32],
    shape: AttnShape,
    cls_only: bool,
    kernel: AttnFn,
) {
    let (q, k, v) = qkv;
    let hidden = shape.num_heads.checked_mul(shape.head_dim).unwrap();
    let total = shape.seq_len.checked_mul(hidden).unwrap();
    let q_expected = if cls_only { hidden } else { total };
    assert_eq!(out.len(), q_expected);
    assert_eq!(q.len(), q_expected);
    assert_eq!(k.len(), total);
    assert_eq!(v.len(), total);
    assert!(scores_scratch.len() >= shape.seq_len);
    if shape.seq_len == 0 || shape.num_heads == 0 || shape.head_dim == 0 {
        return;
    }
    // SAFETY: all tensor dimensions and scores scratch capacity are asserted above.
    unsafe {
        kernel(
            out.as_mut_ptr(),
            q.as_ptr(),
            k.as_ptr(),
            v.as_ptr(),
            scores_scratch.as_mut_ptr(),
            shape.seq_len,
            shape.num_heads,
            shape.head_dim,
        );
    }
}

pub fn attn_f32(
    out: &mut [f32],
    q: &[f32],
    k: &[f32],
    v: &[f32],
    scores_scratch: &mut [f32],
    shape: AttnShape,
) {
    call_attn(
        out,
        (q, k, v),
        scores_scratch,
        shape,
        false,
        maple_nn_attn_f32,
    );
}

pub fn attn_cls_f32(
    out_cls: &mut [f32],
    q_cls: &[f32],
    k: &[f32],
    v: &[f32],
    scores_scratch: &mut [f32],
    shape: AttnShape,
) {
    call_attn(
        out_cls,
        (q_cls, k, v),
        scores_scratch,
        shape,
        true,
        maple_nn_attn_cls_f32,
    );
}

pub fn tanh_f32(buf: &mut [f32]) {
    if buf.is_empty() {
        return;
    }
    // SAFETY: valid mutable slice pointer and length.
    unsafe { maple_nn_tanh_f32(buf.as_mut_ptr(), buf.len()) }
}

pub fn matvec_f32(
    out: &mut [f32],
    x: &[f32],
    w: &[f32],
    b: Option<&[f32]>,
    in_dim: usize,
    out_dim: usize,
) {
    assert_eq!(out.len(), out_dim);
    assert_eq!(x.len(), in_dim);
    assert_eq!(w.len(), out_dim.checked_mul(in_dim).unwrap());
    let bias_ptr = check_bias_ptr(b, out_dim);
    if out_dim == 0 {
        return;
    }
    // SAFETY: all vector/matrix dimensions are asserted above.
    unsafe {
        maple_nn_matvec_f32(
            out.as_mut_ptr(),
            x.as_ptr(),
            w.as_ptr(),
            bias_ptr,
            in_dim,
            out_dim,
        )
    }
}
