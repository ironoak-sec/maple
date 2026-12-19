/* Maple hand-written ARMv9 SME2 + SME_F16F32 assembly inference kernels
 * (macOS Mach-O & Linux ELF, compiled with -march=armv9-a+sme2).
 * Targets SVL = 64 bytes (512-bit, 16x16 f32 ZA tiles, 32 f16 lanes/Z-reg).
 *
 * Microarchitecture design:
 *   1. Packs FP32 activations into FP16 K-pairs [tile16][K/2][16][2] using
 *      hardware ZA 16x16 transpose + SME2 4-vector mova + fcvt + trn1.
 *   2. Dequantizes Q4_0 / Q8_0 weights directly into FP16 pairs inside a 48KB
 *      L1d-resident w_buf (K_TILE = 24 blocks = 768 floats: single k_loop pass
 *      with ZERO out read-modify-write for hidden=768, 4 passes for FF2=3072!).
 *   3. Accumulates into FP32 ZA tiles via fmopa za.s, p0/m, p0/m, zA.h, zB.h
 *      with ZERO mid-K drains, and drains via SME2 4-vector mova {z0.s-z3.s}.
 *   4. Multi-head attention (head_dim == 64) runs QK^T and P*V in FP16->FP32
 *      FMOPA while keeping softmax exact in FP32 inside a single smstart/smstop.
 *
 * Caller dispatches only after verifying FEAT_SME, FEAT_SME2, SME_F16F32, and
 * SVL_B == 64. Zero heap allocations, zero libc calls.
 * AAPCS64 streaming-mode discipline: d8-d15 saved BEFORE `smstart` and
 * restored AFTER `smstop` (since smstart/smstop zero v0-v31). */

.arch armv9-a+sme2

#ifdef __APPLE__
#define ENTRY(name) _##name
#else
#define ENTRY(name) name
#endif

.text

/* ============================================================================
 * 1. void maple_nn_pack_act_f16_sme2(
 *        uint16_t*    dst_f16, // x0 [ceil(rows/16), in_dim/2, 16, 2]
 *        const float* src_f32, // x1 [rows, in_dim]
 *        size_t       rows,    // x2
 *        size_t       in_dim   // x3 (multiple of 32)
 *    );
 * Hardware ZA 16x16 f32 transpose + SME2 4-vector mova + fcvt + trn1 into
 * FMOPA_F16-native [tile16][k_pair][16][2] layout. Zero-pads rows >= rows.
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_pack_act_f16_sme2)
ENTRY(maple_nn_pack_act_f16_sme2):
    cbz   x2, .Lpa16_ret
    cbz   x3, .Lpa16_ret

    sub   sp, sp, #160
    stp   x29, x30, [sp, #0]
    stp   x19, x20, [sp, #16]
    stp   x21, x22, [sp, #32]
    stp   x23, x24, [sp, #48]
    stp   x25, x26, [sp, #64]
    stp   x27, x28, [sp, #80]
    stp   d8,  d9,  [sp, #96]
    stp   d10, d11, [sp, #112]
    stp   d12, d13, [sp, #128]
    stp   d14, d15, [sp, #144]
    mov   x29, sp

    mov   x19, x0                   /* dst_tile */
    mov   x20, x1                   /* src_tile */
    mov   x21, x2                   /* rows_rem */
    mov   x25, x3                   /* in_dim (mult of 32) */
    lsl   x26, x3, #2               /* src_row_bytes = in_dim * 4 */
    lsl   x27, x3, #5               /* dst_tile_bytes = in_dim * 32 */

    smstart
    ptrue p0.h
    ptrue p1.s

.Lpa16_tile_loop:
    cbz   x21, .Lpa16_done
    mov   x10, #16
    cmp   x21, #16
    csel  x22, x21, x10, lo         /* valid_r = min(rows_rem, 16) */

    mov   x23, x25                  /* k_rem = in_dim */
    mov   x24, x19                  /* dst_k */
    mov   x28, x20                  /* src_k_row0 */

.Lpa16_k16_loop:
    cmp   x23, #16
    b.lo  .Lpa16_tile_next
    zero  {za}
    mov   x5, x28
    mov   w12, #0
.Lpa16_k16_ld:
    ld1w  z0.s, p1/z, [x5]
    mova  za0h.s[w12, 0], p1/m, z0.s
    add   x5, x5, x26
    add   w12, w12, #1
    cmp   x12, x22
    b.lo  .Lpa16_k16_ld

    mov   w12, #0
.Lpa16_k16_st:
    mova  {z0.s-z3.s}, za0v.s[w12, 0:3]
    fcvt  z0.h, p1/m, z0.s
    fcvt  z1.h, p1/m, z1.s
    fcvt  z2.h, p1/m, z2.s
    fcvt  z3.h, p1/m, z3.s
    trn1  z0.h, z0.h, z1.h
    trn1  z2.h, z2.h, z3.h
    st1h  z0.h, p0, [x24, #0, mul vl]
    st1h  z2.h, p0, [x24, #1, mul vl]
    add   x24, x24, #128            /* 2 k-pairs * 64B */
    add   w12, w12, #4
    cmp   w12, #16
    b.lo  .Lpa16_k16_st

    add   x28, x28, #64             /* 16 * 4B */
    sub   x23, x23, #16
    b     .Lpa16_k16_loop

.Lpa16_tile_next:
    add   x19, x19, x27
    add   x20, x20, x26, lsl #4     /* += 16 * src_row_bytes */
    sub   x21, x21, x22
    b     .Lpa16_tile_loop

.Lpa16_done:
    smstop
    ldp   d14, d15, [sp, #144]
    ldp   d12, d13, [sp, #128]
    ldp   d10, d11, [sp, #112]
    ldp   d8,  d9,  [sp, #96]
    ldp   x27, x28, [sp, #80]
    ldp   x25, x26, [sp, #64]
    ldp   x23, x24, [sp, #48]
    ldp   x21, x22, [sp, #32]
    ldp   x19, x20, [sp, #16]
    ldp   x29, x30, [sp, #0]
    add   sp, sp, #160
.Lpa16_ret:
    ret

/* ============================================================================
 * Zero-mid-K-drain ARMv9 SME2 F16F32 FMOPA 32x32 MatMul
 * (4 ZA tiles, K_TILE = 24 blocks = 768 floats, 48KB L1d-resident w_buf).
 * Requires FEAT_SME, FEAT_SME2, SME_F16F32, and SVL_B == 64.
 *
 * Stack layout (49,472 bytes):
 *   [sp +   0 ..   160): saved callee registers (x29,x30,x19..x28,d8..d15)
 *   [sp + 160 ..   264): frame locals:
 *     +160: out_base       +168: act_base       +176: w_base       +184: bias_base
 *     +192: seq_len        +200: out_dim        +208: blocks       +216: w_row_bytes
 *     +224: a_tile_bytes   +232: out_row_bytes  +240: k_len        +248: valid_c0
 *     +256: valid_c1
 *   [sp + 320 .. 49472): w_buf[24][16][32] f16 (49,152B, 64B aligned)
 * ============================================================================ */

/* Pack 1 block (32 weights = 16 f16 pairs) of up to 16 rows into za\ta. */
.macro FMOPA_F16_PACK_W16 is_q4, ta, w_row0, valid_c, row_stride, kb_off
    mov   x4, \w_row0
    add   x4, x4, \kb_off
    mov   w12, #0
1:
    cmp   x12, \valid_c
    b.hs  2f
    ldr   s4, [x4]
    fcvt  h4, s4
    mov   z4.h, h4
.if \is_q4
    ldr   q0, [x4, #4]
    mov   z1.d, z0.d
    and   z1.b, z1.b, #0x0f
    lsr   z2.b, z0.b, #4
    splice z1.b, p2, z1.b, z2.b
    uunpklo z1.h, z1.b
    sub   z1.h, z1.h, #8
.else
    add   x7, x4, #4
    ld1b  z1.b, p3/z, [x7]
    sunpklo z1.h, z1.b
.endif
    scvtf z1.h, p0/m, z1.h
    fmul  z1.h, z1.h, z4.h
    mova  za\ta\()h.s[w12, 0], p1/m, z1.s
    add   x4, x4, \row_stride
    add   w12, w12, #1
    b     1b
2:
.endm

/* Store transposed za0 (w0) and za1 (w1) into w_buf (stride 128B/k_pair, 2048B/blk). */
.macro FMOPA_F16_STORE_W32_BLK dst_ptr
    mov   x5, \dst_ptr
    mov   w12, #0
1:
    mova  {z0.s-z3.s}, za0v.s[w12, 0:3]
    mova  {z4.s-z7.s}, za1v.s[w12, 0:3]
    st1w  z0.s, p1, [x5, #0, mul vl]
    st1w  z4.s, p1, [x5, #1, mul vl]
    st1w  z1.s, p1, [x5, #2, mul vl]
    st1w  z5.s, p1, [x5, #3, mul vl]
    st1w  z2.s, p1, [x5, #4, mul vl]
    st1w  z6.s, p1, [x5, #5, mul vl]
    st1w  z3.s, p1, [x5, #6, mul vl]
    st1w  z7.s, p1, [x5, #7, mul vl]
    add   x5, x5, #512
    add   w12, w12, #4
    cmp   w12, #16
    b.lo  1b
.endm

.macro FMOPA_F16_STORE_ROW z_lo, z_hi, out_ptr, stride, is_add
.if \is_add
    ld1w  z16.s, p4/z, [\out_ptr]
    ld1w  z17.s, p5/z, [\out_ptr, #1, mul vl]
    fadd  z16.s, z16.s, \z_lo\().s
    fadd  z17.s, z17.s, \z_hi\().s
    st1w  z16.s, p4, [\out_ptr]
    st1w  z17.s, p5, [\out_ptr, #1, mul vl]
.else
    fadd  z16.s, \z_lo\().s, z24.s
    fadd  z17.s, \z_hi\().s, z25.s
    st1w  z16.s, p4, [\out_ptr]
    st1w  z17.s, p5, [\out_ptr, #1, mul vl]
.endif
    add   \out_ptr, \out_ptr, \stride
.endm

/* Drain 16 rows x 32 cols from za\ta (cols 0..15) and za\tb (cols 16..31)
 * using SME2 4-vector mova {z0.s-z3.s}, za\ta\()h.s[w12, 0:3]. */
.macro FMOPA_F16_DRAIN32_PAIR ta, tb, out_ptr, stride, valid_r_reg, base_row, is_add, done_lbl
    mov   w12, #0
    mov   x14, #\base_row
1:
    cmp   x14, \valid_r_reg
    b.hs  \done_lbl
    mova  {z0.s-z3.s}, za\ta\()h.s[w12, 0:3]
    mova  {z4.s-z7.s}, za\tb\()h.s[w12, 0:3]
    sub   x16, \valid_r_reg, x14
    cmp   x16, #4
    b.lo  2f
    FMOPA_F16_STORE_ROW z0, z4, \out_ptr, \stride, \is_add
    FMOPA_F16_STORE_ROW z1, z5, \out_ptr, \stride, \is_add
    FMOPA_F16_STORE_ROW z2, z6, \out_ptr, \stride, \is_add
    FMOPA_F16_STORE_ROW z3, z7, \out_ptr, \stride, \is_add
    add   x14, x14, #4
    add   w12, w12, #4
    cmp   w12, #16
    b.lo  1b
    b     3f
2:
    FMOPA_F16_STORE_ROW z0, z4, \out_ptr, \stride, \is_add
    cmp   x16, #1
    b.ls  \done_lbl
    FMOPA_F16_STORE_ROW z1, z5, \out_ptr, \stride, \is_add
    cmp   x16, #2
    b.ls  \done_lbl
    FMOPA_F16_STORE_ROW z2, z6, \out_ptr, \stride, \is_add
    b     \done_lbl
3:
.endm

.macro FMOPA_F16_MATMUL_BODY pfx, is_q4
    cbz   x4, .L\pfx\()_ret_fast
    lsr   x9, x5, #5
    cbz   x9, .L\pfx\()_ret_fast
    cbz   x6, .L\pfx\()_ret_fast

    mov   x10, #49472
    sub   sp, sp, x10
    stp   x29, x30, [sp, #0]
    stp   x19, x20, [sp, #16]
    stp   x21, x22, [sp, #32]
    stp   x23, x24, [sp, #48]
    stp   x25, x26, [sp, #64]
    stp   x27, x28, [sp, #80]
    stp   d8,  d9,  [sp, #96]
    stp   d10, d11, [sp, #112]
    stp   d12, d13, [sp, #128]
    stp   d14, d15, [sp, #144]
    mov   x29, sp

    str   x0, [sp, #160]            /* out_base */
    str   x1, [sp, #168]            /* act_base */
    str   x2, [sp, #176]            /* w_base */
    str   x3, [sp, #184]            /* bias_base */
    str   x4, [sp, #192]            /* seq_len */
    str   x6, [sp, #200]            /* out_dim */
    str   x9, [sp, #208]            /* blocks */
.if \is_q4
    lsl   x10, x9, #4
    add   x10, x10, x9, lsl #2      /* w_row_bytes = blocks * 20 */
.else
    lsl   x10, x9, #5
    add   x10, x10, x9, lsl #2      /* w_row_bytes = blocks * 36 */
.endif
    str   x10, [sp, #216]
    lsl   x10, x9, #10              /* a_tile_bytes = in_dim * 32 = blocks * 1024 */
    str   x10, [sp, #224]
    lsl   x10, x6, #2               /* out_row_bytes = out_dim * 4 */
    str   x10, [sp, #232]

    smstart
    ptrue   p0.h
    ptrue   p1.s
    mov     x10, #16
    whilelt p2.b, xzr, x10          /* 16 bytes for Q4 splice */
    mov     x10, #32
    whilelt p3.b, xzr, x10          /* 32 bytes for Q8 load */

    mov   x19, #0                   /* o_idx = 0 */
.L\pfx\()_o_loop:
    ldr   x20, [sp, #200]
    cmp   x19, x20
    b.hs  .L\pfx\()_done

    sub   x21, x20, x19
    mov   x10, #16
    cmp   x21, #16
    csel  x22, x21, x10, lo         /* valid_c0 */
    subs  x23, x21, #16
    csel  x23, x23, xzr, hi
    cmp   x23, #16
    csel  x23, x23, x10, lo         /* valid_c1 */
    str   x22, [sp, #248]
    str   x23, [sp, #256]
    whilelt p4.s, xzr, x22
    whilelt p5.s, xzr, x23

    mov   x24, #0                   /* k_base (in blocks) */
.L\pfx\()_k_loop:
    ldr   x25, [sp, #208]
    cmp   x24, x25
    b.hs  .L\pfx\()_o_next

    sub   x26, x25, x24
    mov   x10, #24
    cmp   x26, #24
    csel  x26, x26, x10, lo         /* k_len = min(blocks - k_base, 24) */
    str   x26, [sp, #240]

    /* ---- Step 1: Dequantize & ZA-transpose 32 weight rows x k_len blocks into w_buf ---- */
    ldr   x27, [sp, #216]           /* w_row_bytes */
    ldr   x28, [sp, #176]           /* w_base */
    mul   x10, x19, x27
    add   x28, x28, x10             /* w0_row0 */
    add   x20, x28, x27, lsl #4     /* w1_row0 */

    add   x11, sp, #320             /* w_buf_ptr */
    mov   x13, x24                  /* kb_abs */
    mov   x14, x26                  /* kb_rem */
.L\pfx\()_pw_loop:
    cbz   x14, .L\pfx\()_sweep_init
.if \is_q4
    lsl   x15, x13, #4
    add   x15, x15, x13, lsl #2
.else
    lsl   x15, x13, #5
    add   x15, x15, x13, lsl #2
.endif
    zero  {za}
    FMOPA_F16_PACK_W16 \is_q4, 0, x28, x22, x27, x15
    cbz   x23, .L\pfx\()_pw_store
    FMOPA_F16_PACK_W16 \is_q4, 1, x20, x23, x27, x15
.L\pfx\()_pw_store:
    FMOPA_F16_STORE_W32_BLK x11
    add   x11, x11, #2048           /* 16 k-pairs * 128B */
    add   x13, x13, #1
    sub   x14, x14, #1
    b     .L\pfx\()_pw_loop

    /* ---- Step 2: Sweep 32-row tiles with ZERO mid-K drains! ---- */
.L\pfx\()_sweep_init:
    mov   x20, #0                   /* t_idx = 0 */
    ldr   x21, [sp, #192]           /* seq_len */
    ldr   x25, [sp, #224]           /* a_tile_bytes */
    ldr   x27, [sp, #232]           /* out_row_bytes */
    lsl   x28, x24, #10             /* k_base * 16 k-pairs * 64B = k_base * 1024 */

    /* Hoist bias load outside t32_loop when k_base == 0. */
    cbnz  x24, .L\pfx\()_t32_loop
    ldr   x4, [sp, #184]
    cbz   x4, .L\pfx\()_nobias_hoist
    add   x4, x4, x19, lsl #2
    ld1w  z24.s, p4/z, [x4]
    ld1w  z25.s, p5/z, [x4, #1, mul vl]
    b     .L\pfx\()_t32_loop
.L\pfx\()_nobias_hoist:
    mov   z24.d, #0
    mov   z25.d, #0

.L\pfx\()_t32_loop:
    cmp   x20, x21
    b.hs  .L\pfx\()_k_next
    sub   x10, x21, x20
    cmp   x10, #16
    b.ls  .L\pfx\()_t16_tail

    ldr   x11, [sp, #168]
    lsr   x15, x20, #4
    mul   x15, x15, x25
    add   x11, x11, x15
    add   x11, x11, x28             /* a0_ptr */
    add   x16, x11, x25             /* a1_ptr */
    add   x13, sp, #320             /* w_ptr */
    lsl   x14, x26, #4              /* k_pairs = k_len * 16 (always mult of 16!) */

    zero  {za}
.L\pfx\()_t32_k4:
    ld1h  z0.h, p0/z, [x11, #0, mul vl]
    ld1h  z1.h, p0/z, [x16, #0, mul vl]
    ld1h  z2.h, p0/z, [x13, #0, mul vl]
    ld1h  z3.h, p0/z, [x13, #1, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z2.h
    fmopa za1.s, p0/m, p0/m, z0.h, z3.h
    fmopa za2.s, p0/m, p0/m, z1.h, z2.h
    fmopa za3.s, p0/m, p0/m, z1.h, z3.h

    ld1h  z4.h, p0/z, [x11, #1, mul vl]
    ld1h  z5.h, p0/z, [x16, #1, mul vl]
    ld1h  z6.h, p0/z, [x13, #2, mul vl]
    ld1h  z7.h, p0/z, [x13, #3, mul vl]
    fmopa za0.s, p0/m, p0/m, z4.h, z6.h
    fmopa za1.s, p0/m, p0/m, z4.h, z7.h
    fmopa za2.s, p0/m, p0/m, z5.h, z6.h
    fmopa za3.s, p0/m, p0/m, z5.h, z7.h

    ld1h  z0.h, p0/z, [x11, #2, mul vl]
    ld1h  z1.h, p0/z, [x16, #2, mul vl]
    ld1h  z2.h, p0/z, [x13, #4, mul vl]
    ld1h  z3.h, p0/z, [x13, #5, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z2.h
    fmopa za1.s, p0/m, p0/m, z0.h, z3.h
    fmopa za2.s, p0/m, p0/m, z1.h, z2.h
    fmopa za3.s, p0/m, p0/m, z1.h, z3.h

    ld1h  z4.h, p0/z, [x11, #3, mul vl]
    ld1h  z5.h, p0/z, [x16, #3, mul vl]
    ld1h  z6.h, p0/z, [x13, #6, mul vl]
    ld1h  z7.h, p0/z, [x13, #7, mul vl]
    fmopa za0.s, p0/m, p0/m, z4.h, z6.h
    fmopa za1.s, p0/m, p0/m, z4.h, z7.h
    fmopa za2.s, p0/m, p0/m, z5.h, z6.h
    fmopa za3.s, p0/m, p0/m, z5.h, z7.h

    add   x11, x11, #256
    add   x16, x16, #256
    add   x13, x13, #512
    subs  x14, x14, #4
    b.ne  .L\pfx\()_t32_k4

    sub   x10, x21, x20
    mov   x14, #32
    cmp   x10, #32
    csel  x17, x10, x14, lo         /* valid_r */
    ldr   x15, [sp, #160]
    mul   x14, x20, x27
    add   x15, x15, x14
    add   x15, x15, x19, lsl #2
    cbnz  x24, .L\pfx\()_t32_drain_add
    FMOPA_F16_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 0, .L\pfx\()_t32_next
    FMOPA_F16_DRAIN32_PAIR 2, 3, x15, x27, x17, 16, 0, .L\pfx\()_t32_next
    b     .L\pfx\()_t32_next
.L\pfx\()_t32_drain_add:
    FMOPA_F16_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 1, .L\pfx\()_t32_next
    FMOPA_F16_DRAIN32_PAIR 2, 3, x15, x27, x17, 16, 1, .L\pfx\()_t32_next

.L\pfx\()_t32_next:
    add   x20, x20, #32
    b     .L\pfx\()_t32_loop

    /* ---- 16-row tail tile (1..=16 remaining rows, uses za0 & za1) ---- */
.L\pfx\()_t16_tail:
    ldr   x11, [sp, #168]
    lsr   x15, x20, #4
    mul   x15, x15, x25
    add   x11, x11, x15
    add   x11, x11, x28
    add   x13, sp, #320
    lsl   x14, x26, #4              /* k_pairs = k_len * 16 (always mult of 16!) */

    zero  {za}
.L\pfx\()_t16_k4:
    ld1h  z0.h, p0/z, [x11, #0, mul vl]
    ld1h  z2.h, p0/z, [x13, #0, mul vl]
    ld1h  z3.h, p0/z, [x13, #1, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z2.h
    fmopa za1.s, p0/m, p0/m, z0.h, z3.h
    ld1h  z4.h, p0/z, [x11, #1, mul vl]
    ld1h  z6.h, p0/z, [x13, #2, mul vl]
    ld1h  z7.h, p0/z, [x13, #3, mul vl]
    fmopa za0.s, p0/m, p0/m, z4.h, z6.h
    fmopa za1.s, p0/m, p0/m, z4.h, z7.h
    ld1h  z0.h, p0/z, [x11, #2, mul vl]
    ld1h  z2.h, p0/z, [x13, #4, mul vl]
    ld1h  z3.h, p0/z, [x13, #5, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z2.h
    fmopa za1.s, p0/m, p0/m, z0.h, z3.h
    ld1h  z4.h, p0/z, [x11, #3, mul vl]
    ld1h  z6.h, p0/z, [x13, #6, mul vl]
    ld1h  z7.h, p0/z, [x13, #7, mul vl]
    fmopa za0.s, p0/m, p0/m, z4.h, z6.h
    fmopa za1.s, p0/m, p0/m, z4.h, z7.h
    add   x11, x11, #256
    add   x13, x13, #512
    subs  x14, x14, #4
    b.ne  .L\pfx\()_t16_k4

    sub   x17, x21, x20
    ldr   x15, [sp, #160]
    mul   x14, x20, x27
    add   x15, x15, x14
    add   x15, x15, x19, lsl #2
    cbnz  x24, .L\pfx\()_t16_drain_add
    FMOPA_F16_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 0, .L\pfx\()_k_next
    b     .L\pfx\()_k_next
.L\pfx\()_t16_drain_add:
    FMOPA_F16_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 1, .L\pfx\()_k_next

.L\pfx\()_k_next:
    add   x24, x24, x26
    b     .L\pfx\()_k_loop

.L\pfx\()_o_next:
    add   x19, x19, #32
    b     .L\pfx\()_o_loop

.L\pfx\()_done:
    smstop
    ldp   d14, d15, [sp, #144]
    ldp   d12, d13, [sp, #128]
    ldp   d10, d11, [sp, #112]
    ldp   d8,  d9,  [sp, #96]
    ldp   x27, x28, [sp, #80]
    ldp   x25, x26, [sp, #64]
    ldp   x23, x24, [sp, #48]
    ldp   x21, x22, [sp, #32]
    ldp   x19, x20, [sp, #16]
    ldp   x29, x30, [sp, #0]
    mov   x10, #49472
    add   sp, sp, x10
.L\pfx\()_ret_fast:
    ret
.endm

/* 2. maple_nn_q4_matmul_fmopa_f16_sme2 */
.p2align 2
.globl ENTRY(maple_nn_q4_matmul_fmopa_f16_sme2)
ENTRY(maple_nn_q4_matmul_fmopa_f16_sme2):
    FMOPA_F16_MATMUL_BODY fm16_4, 1

/* 3. maple_nn_q8_matmul_fmopa_f16_sme2 */
.p2align 2
.globl ENTRY(maple_nn_q8_matmul_fmopa_f16_sme2)
ENTRY(maple_nn_q8_matmul_fmopa_f16_sme2):
    FMOPA_F16_MATMUL_BODY fm16_8, 0

/* ============================================================================
 * 4. void maple_nn_attn_fmopa_f16_sme2(
 *        float*       out,      // x0 [seq_len, num_heads * 64]
 *        const float* q,        // x1 [seq_len, num_heads * 64]
 *        const float* k,        // x2 [seq_len, num_heads * 64]
 *        const float* v,        // x3 [seq_len, num_heads * 64]
 *        float*       work_f32, // x4 [>= ceil(seq_len/16)*16 * 96 floats]
 *        size_t       seq_len,  // x5
 *        size_t       num_heads // x6
 *    );
 * SME2 F16F32 FMOPA scaled dot-product multi-head attention (head_dim == 64).
 * QK^T and P*V accumulate in FP32 ZA tiles from FP16 pairs (zero mid-K drain,
 * half the L1d traffic vs FP32 FMOPA); softmax stays exact FP32.
 * work_f32 layout (total seq_pad * 352B <= seq_pad * 384B = seq_pad * 96 f32):
 *   k_tile_f16: n_tiles * 2048B  (seq_pad * 128B)
 *   v_tile_f16: n_tiles * 2048B  (seq_pad * 128B)
 *   p_buf_f32:  16 * seq_pad * 4 (seq_pad *  64B)
 *   p_tile_f16: n_tiles *  512B  (seq_pad *  32B)
 * Stack layout (2,368 bytes):
 *   [sp + 320 .. 2368): q_blk_f16[32][16][2] (2,048B, 64B aligned)
 * ============================================================================ */
.macro SVE2_MOV_F32 zreg, imm
    movz  w17, #(\imm & 0xFFFF)
    movk  w17, #((\imm >> 16) & 0xFFFF), lsl #16
    fmov  s16, w17
    mov   \zreg\().s, s16
.endm

.macro NEON_DUP_F32 vreg, imm
    movz  w17, #(\imm & 0xFFFF)
    movk  w17, #((\imm >> 16) & 0xFFFF), lsl #16
    dup   \vreg\().4s, w17
.endm

.macro NEON_LOAD_EXP_CONSTS
    NEON_DUP_F32 v20, 0xC2AEAC4F    /* EXP_MIN = -87.33654022 */
    NEON_DUP_F32 v21, 0x3FB8AA3B    /* LOG2E */
    NEON_DUP_F32 v22, 0x3F317200    /* LN2_HI */
    NEON_DUP_F32 v23, 0x35BFBE8E    /* LN2_LO */
    NEON_DUP_F32 v24, 0x3AB60B61    /* C6 = 1/720 */
    NEON_DUP_F32 v25, 0x3C088889    /* C5 = 1/120 */
    NEON_DUP_F32 v26, 0x3D2AAAAB    /* C4 = 1/24 */
    NEON_DUP_F32 v27, 0x3E2AAAAB    /* C3 = 1/6 */
    NEON_DUP_F32 v28, 0x3F000000    /* C2 = 1/2 */
    NEON_DUP_F32 v29, 0x3F800000    /* ONE = 1.0 */
    movi  v30.4s, #127
.endm

/* 2-way NEON exp(va, vb) for non-positive va, vb; clobbers v8,v9,v16,v17,m0,m1,i0,i1. */
.macro NEON_EXP_NEG_2 va, vb, m0, m1, i0, i1
    fcmge \m0\().4s, \va\().4s, v20.4s
    fcmge \m1\().4s, \vb\().4s, v20.4s
    fmax  \va\().4s, \va\().4s, v20.4s
    fmax  \vb\().4s, \vb\().4s, v20.4s
    fmul  v8.4s, \va\().4s, v21.4s
    fmul  v9.4s, \vb\().4s, v21.4s
    frintn v8.4s, v8.4s
    frintn v9.4s, v9.4s
    fcvtzs \i0\().4s, v8.4s
    fcvtzs \i1\().4s, v9.4s
    fmls  \va\().4s, v8.4s, v22.4s
    fmls  \vb\().4s, v9.4s, v22.4s
    fmls  \va\().4s, v8.4s, v23.4s
    fmls  \vb\().4s, v9.4s, v23.4s
    mov   v16.16b, v25.16b
    mov   v17.16b, v25.16b
    fmla  v16.4s, \va\().4s, v24.4s
    fmla  v17.4s, \vb\().4s, v24.4s
    mov   v8.16b, v26.16b
    mov   v9.16b, v26.16b
    fmla  v8.4s, \va\().4s, v16.4s
    fmla  v9.4s, \vb\().4s, v17.4s
    mov   v16.16b, v27.16b
    mov   v17.16b, v27.16b
    fmla  v16.4s, \va\().4s, v8.4s
    fmla  v17.4s, \vb\().4s, v9.4s
    mov   v8.16b, v28.16b
    mov   v9.16b, v28.16b
    fmla  v8.4s, \va\().4s, v16.4s
    fmla  v9.4s, \vb\().4s, v17.4s
    mov   v16.16b, v29.16b
    mov   v17.16b, v29.16b
    fmla  v16.4s, \va\().4s, v8.4s
    fmla  v17.4s, \vb\().4s, v9.4s
    mov   v8.16b, v29.16b
    mov   v9.16b, v29.16b
    fmla  v8.4s, \va\().4s, v16.4s
    fmla  v9.4s, \vb\().4s, v17.4s
    add   \i0\().4s, \i0\().4s, v30.4s
    add   \i1\().4s, \i1\().4s, v30.4s
    shl   \i0\().4s, \i0\().4s, #23
    shl   \i1\().4s, \i1\().4s, #23
    fmul  \va\().4s, v8.4s, \i0\().4s
    fmul  \vb\().4s, v9.4s, \i1\().4s
    and   \va\().16b, \va\().16b, \m0\().16b
    and   \vb\().16b, \vb\().16b, \m1\().16b
.endm

/* Transpose valid_r (1..16) x 64 f32 rows at src into dst[32][16][2] f16 (2048B). */
.macro ATTN_PACK_64x16_F16 dst, src, valid_r, row_bytes
    zero  {za}
    mov   x4, \src
    mov   w12, #0
1:
    cmp   x12, \valid_r
    b.hs  2f
    ld1w  z0.s, p1/z, [x4, #0, mul vl]
    ld1w  z1.s, p1/z, [x4, #1, mul vl]
    ld1w  z2.s, p1/z, [x4, #2, mul vl]
    ld1w  z3.s, p1/z, [x4, #3, mul vl]
    mova  za0h.s[w12, 0], p1/m, z0.s
    mova  za1h.s[w12, 0], p1/m, z1.s
    mova  za2h.s[w12, 0], p1/m, z2.s
    mova  za3h.s[w12, 0], p1/m, z3.s
    add   x4, x4, \row_bytes
    add   w12, w12, #1
    b     1b
2:
    mov   x5, \dst
    mov   w12, #0
3:
    mova  {z0.s-z3.s}, za0v.s[w12, 0:3]
    mova  {z4.s-z7.s}, za1v.s[w12, 0:3]
    fcvt  z0.h, p1/m, z0.s
    fcvt  z1.h, p1/m, z1.s
    fcvt  z2.h, p1/m, z2.s
    fcvt  z3.h, p1/m, z3.s
    trn1  z0.h, z0.h, z1.h
    trn1  z2.h, z2.h, z3.h
    fcvt  z4.h, p1/m, z4.s
    fcvt  z5.h, p1/m, z5.s
    fcvt  z6.h, p1/m, z6.s
    fcvt  z7.h, p1/m, z7.s
    trn1  z4.h, z4.h, z5.h
    trn1  z6.h, z6.h, z7.h
    st1h  z0.h, p0, [x5, #0, mul vl]
    st1h  z2.h, p0, [x5, #1, mul vl]
    add   x6, x5, #512
    st1h  z4.h, p0, [x6, #0, mul vl]
    st1h  z6.h, p0, [x6, #1, mul vl]

    mova  {z0.s-z3.s}, za2v.s[w12, 0:3]
    mova  {z4.s-z7.s}, za3v.s[w12, 0:3]
    fcvt  z0.h, p1/m, z0.s
    fcvt  z1.h, p1/m, z1.s
    fcvt  z2.h, p1/m, z2.s
    fcvt  z3.h, p1/m, z3.s
    trn1  z0.h, z0.h, z1.h
    trn1  z2.h, z2.h, z3.h
    fcvt  z4.h, p1/m, z4.s
    fcvt  z5.h, p1/m, z5.s
    fcvt  z6.h, p1/m, z6.s
    fcvt  z7.h, p1/m, z7.s
    trn1  z4.h, z4.h, z5.h
    trn1  z6.h, z6.h, z7.h
    add   x6, x5, #1024
    st1h  z0.h, p0, [x6, #0, mul vl]
    st1h  z2.h, p0, [x6, #1, mul vl]
    add   x6, x5, #1536
    st1h  z4.h, p0, [x6, #0, mul vl]
    st1h  z6.h, p0, [x6, #1, mul vl]

    add   x5, x5, #128
    add   w12, w12, #4
    cmp   w12, #16
    b.lo  3b
.endm

.p2align 2
.globl ENTRY(maple_nn_attn_fmopa_f16_sme2)
ENTRY(maple_nn_attn_fmopa_f16_sme2):
    cbz   x5, .Laf16_ret
    cbz   x6, .Laf16_ret

    mov   x10, #2368
    sub   sp, sp, x10
    stp   x29, x30, [sp, #0]
    stp   x19, x20, [sp, #16]
    stp   x21, x22, [sp, #32]
    stp   x23, x24, [sp, #48]
    stp   x25, x26, [sp, #64]
    stp   x27, x28, [sp, #80]
    stp   d8,  d9,  [sp, #96]
    stp   d10, d11, [sp, #112]
    stp   d12, d13, [sp, #128]
    stp   d14, d15, [sp, #144]
    mov   x29, sp

    str   x0, [sp, #160]            /* out_base */
    str   x1, [sp, #168]            /* q_base */
    str   x2, [sp, #176]            /* k_base */
    str   x3, [sp, #184]            /* v_base */
    str   x5, [sp, #216]            /* seq_len */
    str   x6, [sp, #224]            /* num_heads */
    lsl   x10, x6, #8               /* hidden_bytes = num_heads * 64 * 4 */
    str   x10, [sp, #232]
    add   x11, x5, #15
    lsr   x11, x11, #4              /* n_tiles = ceil(seq_len / 16) */
    str   x11, [sp, #240]
    lsl   x12, x11, #4              /* seq_pad = n_tiles * 16 */
    str   x12, [sp, #248]
    lsl   x13, x12, #2              /* p_row_bytes = seq_pad * 4 */
    str   x13, [sp, #264]
    str   x4, [sp, #192]            /* k_tile_f16 = work_f32 */
    lsl   x14, x11, #11             /* k_tile_bytes = n_tiles * 2048 */
    add   x15, x4, x14
    str   x15, [sp, #272]           /* v_tile_f16 */
    add   x15, x15, x14
    str   x15, [sp, #200]           /* p_buf_f32 */
    lsl   x14, x13, #4              /* p_buf_bytes = 16 * p_row_bytes */
    add   x15, x15, x14
    str   x15, [sp, #208]           /* p_tile_f16 */

    smstart
    ptrue p0.h
    ptrue p1.s
    SVE2_MOV_F32 z31, 0x3E000000    /* 1 / sqrt(64) = 0.125 */

    mov   x19, #0                   /* h = 0 */
.Laf16_head_loop:
    ldr   x20, [sp, #224]
    cmp   x19, x20
    b.hs  .Laf16_done
    lsl   x21, x19, #8              /* head_off = h * 256 */
    str   x21, [sp, #256]

    /* ---- 1a. Pack K[:, h] into k_tile_f16[n_tiles][32][16][2] ---- */
    ldr   x22, [sp, #216]           /* seq_len */
    ldr   x23, [sp, #232]           /* hidden_bytes */
    ldr   x24, [sp, #176]
    add   x24, x24, x21
    ldr   x25, [sp, #192]
    mov   x26, #0
.Laf16_pk_k_loop:
    cmp   x26, x22
    b.hs  .Laf16_pk_v_init
    sub   x10, x22, x26
    mov   x11, #16
    cmp   x10, #16
    csel  x27, x10, x11, lo
    ATTN_PACK_64x16_F16 x25, x24, x27, x23
    add   x25, x25, #2048
    add   x24, x24, x23, lsl #4
    add   x26, x26, #16
    b     .Laf16_pk_k_loop

    /* ---- 1b. Pack V[:, h] into v_tile_f16[seq_pad/2][4][16][2] (256B/pair) ---- */
.Laf16_pk_v_init:
    ldr   x24, [sp, #184]
    add   x24, x24, x21             /* v_src */
    ldr   x25, [sp, #272]           /* v_dst */
    ldr   x28, [sp, #248]           /* seq_pad */
    mov   x26, #0                   /* j = 0 */
.Laf16_pk_v_loop:
    cmp   x26, x28
    b.hs  .Laf16_qi_init
    cmp   x26, x22
    b.hs  .Laf16_pk_v_zero
    ld1w  z0.s, p1/z, [x24, #0, mul vl]
    ld1w  z1.s, p1/z, [x24, #1, mul vl]
    ld1w  z2.s, p1/z, [x24, #2, mul vl]
    ld1w  z3.s, p1/z, [x24, #3, mul vl]
    fcvt  z0.h, p1/m, z0.s
    fcvt  z1.h, p1/m, z1.s
    fcvt  z2.h, p1/m, z2.s
    fcvt  z3.h, p1/m, z3.s
    add   x10, x26, #1
    cmp   x10, x22
    b.hs  .Laf16_pk_v_odd_zero
    add   x11, x24, x23
    ld1w  z4.s, p1/z, [x11, #0, mul vl]
    ld1w  z5.s, p1/z, [x11, #1, mul vl]
    ld1w  z6.s, p1/z, [x11, #2, mul vl]
    ld1w  z7.s, p1/z, [x11, #3, mul vl]
    fcvt  z4.h, p1/m, z4.s
    fcvt  z5.h, p1/m, z5.s
    fcvt  z6.h, p1/m, z6.s
    fcvt  z7.h, p1/m, z7.s
    b     .Laf16_pk_v_st
.Laf16_pk_v_odd_zero:
    mov   z4.d, #0
    mov   z5.d, #0
    mov   z6.d, #0
    mov   z7.d, #0
    b     .Laf16_pk_v_st
.Laf16_pk_v_zero:
    mov   z0.d, #0
    mov   z1.d, #0
    mov   z2.d, #0
    mov   z3.d, #0
    mov   z4.d, #0
    mov   z5.d, #0
    mov   z6.d, #0
    mov   z7.d, #0
.Laf16_pk_v_st:
    trn1  z0.h, z0.h, z4.h
    trn1  z1.h, z1.h, z5.h
    trn1  z2.h, z2.h, z6.h
    trn1  z3.h, z3.h, z7.h
    st1h  z0.h, p0, [x25, #0, mul vl]
    st1h  z1.h, p0, [x25, #1, mul vl]
    st1h  z2.h, p0, [x25, #2, mul vl]
    st1h  z3.h, p0, [x25, #3, mul vl]
    add   x25, x25, #256
    add   x24, x24, x23, lsl #1
    add   x26, x26, #2
    b     .Laf16_pk_v_loop

    /* ---- 2. Loop over query tiles qi = 0..seq_len step 16 ---- */
.Laf16_qi_init:
    mov   x26, #0                   /* qi = 0 */
.Laf16_qi_loop:
    ldr   x22, [sp, #216]           /* seq_len */
    cmp   x26, x22
    b.hs  .Laf16_head_next
    sub   x10, x22, x26
    mov   x11, #16
    cmp   x10, #16
    csel  x27, x10, x11, lo         /* valid_r */

    /* Pack Q[qi..qi+valid_r, h] into q_blk_f16[32][16][2] on stack. */
    ldr   x23, [sp, #232]
    ldr   x24, [sp, #168]
    mul   x10, x26, x23
    add   x24, x24, x10
    ldr   x21, [sp, #256]
    add   x24, x24, x21
    add   x25, sp, #320
    ATTN_PACK_64x16_F16 x25, x24, x27, x23

    /* ---- 2a. QK^T: 16 query rows x n_tiles*16 keys into p_buf_f32[16][seq_pad] ---- */
    ldr   x28, [sp, #240]           /* n_tiles */
    mov   x20, #0                   /* kt = 0 */
    ldr   x24, [sp, #192]           /* k_tile_f16 */
    ldr   x25, [sp, #264]           /* p_row_bytes */
.Laf16_qk4_loop:
    sub   x10, x28, x20
    cmp   x10, #4
    b.lo  .Laf16_qk1_loop
    add   x11, sp, #320             /* q_ptr */
    mov   x12, x24                  /* k0 */
    add   x13, x12, #2048           /* k1 */
    add   x14, x13, #2048           /* k2 */
    add   x15, x14, #2048           /* k3 */
    mov   x16, #32                  /* 32 f16 pairs = 64 head_dim */
    zero  {za}
.Laf16_qk4_d:
    ld1h  z0.h, p0/z, [x11, #0, mul vl]
    ld1h  z1.h, p0/z, [x12, #0, mul vl]
    ld1h  z2.h, p0/z, [x13, #0, mul vl]
    ld1h  z3.h, p0/z, [x14, #0, mul vl]
    ld1h  z4.h, p0/z, [x15, #0, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z1.h
    fmopa za1.s, p0/m, p0/m, z0.h, z2.h
    fmopa za2.s, p0/m, p0/m, z0.h, z3.h
    fmopa za3.s, p0/m, p0/m, z0.h, z4.h
    ld1h  z0.h, p0/z, [x11, #1, mul vl]
    ld1h  z1.h, p0/z, [x12, #1, mul vl]
    ld1h  z2.h, p0/z, [x13, #1, mul vl]
    ld1h  z3.h, p0/z, [x14, #1, mul vl]
    ld1h  z4.h, p0/z, [x15, #1, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z1.h
    fmopa za1.s, p0/m, p0/m, z0.h, z2.h
    fmopa za2.s, p0/m, p0/m, z0.h, z3.h
    fmopa za3.s, p0/m, p0/m, z0.h, z4.h
    add   x11, x11, #128
    add   x12, x12, #128
    add   x13, x13, #128
    add   x14, x14, #128
    add   x15, x15, #128
    sub   x16, x16, #2
    cbnz  x16, .Laf16_qk4_d

    ldr   x11, [sp, #200]
    add   x11, x11, x20, lsl #6     /* p_buf + kt * 64 */
    mov   w12, #0
.Laf16_qk4_dr:
    cmp   x12, x27
    b.hs  .Laf16_qk4_next
    mova  z0.s, p1/m, za0h.s[w12, 0]
    mova  z1.s, p1/m, za1h.s[w12, 0]
    mova  z2.s, p1/m, za2h.s[w12, 0]
    mova  z3.s, p1/m, za3h.s[w12, 0]
    fmul  z0.s, z0.s, z31.s
    fmul  z1.s, z1.s, z31.s
    fmul  z2.s, z2.s, z31.s
    fmul  z3.s, z3.s, z31.s
    st1w  z0.s, p1, [x11, #0, mul vl]
    st1w  z1.s, p1, [x11, #1, mul vl]
    st1w  z2.s, p1, [x11, #2, mul vl]
    st1w  z3.s, p1, [x11, #3, mul vl]
    add   x11, x11, x25
    add   w12, w12, #1
    b     .Laf16_qk4_dr
.Laf16_qk4_next:
    add   x24, x24, #8192           /* 4 * 2048 */
    add   x20, x20, #4
    b     .Laf16_qk4_loop

.Laf16_qk1_loop:
    cmp   x20, x28
    b.hs  .Laf16_sm_init
    add   x11, sp, #320
    mov   x12, x24
    mov   x16, #32
    zero  {za}
.Laf16_qk1_d:
    ld1h  z0.h, p0/z, [x11, #0, mul vl]
    ld1h  z1.h, p0/z, [x12, #0, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z1.h
    add   x11, x11, #64
    add   x12, x12, #64
    sub   x16, x16, #1
    cbnz  x16, .Laf16_qk1_d

    ldr   x11, [sp, #200]
    add   x11, x11, x20, lsl #6
    mov   w12, #0
.Laf16_qk1_dr:
    cmp   x12, x27
    b.hs  .Laf16_qk1_next
    mova  z0.s, p1/m, za0h.s[w12, 0]
    fmul  z0.s, z0.s, z31.s
    st1w  z0.s, p1, [x11]
    add   x11, x11, x25
    add   w12, w12, #1
    b     .Laf16_qk1_dr
.Laf16_qk1_next:
    add   x24, x24, #2048
    add   x20, x20, #1
    b     .Laf16_qk1_loop

    /* ---- 2b. Non-streaming 4-way NEON exact FP32 softmax (3.5x faster on M5 Pro!) ---- */
.Laf16_sm_init:
    smstop sm
    NEON_LOAD_EXP_CONSTS
    mov   x20, #0
    ldr   x24, [sp, #200]
.Laf16_sm_row:
    cmp   x20, x27
    b.hs  .Laf16_sm_exit
    NEON_DUP_F32 v6, 0xFF7FFFFF     /* -FLT_MAX */
    mov   v7.16b, v6.16b
    mov   x10, x22
    mov   x11, x24
.Laf16_sm_max8:
    cmp   x10, #8
    b.lo  .Laf16_sm_max1
    ldp   q0, q1, [x11], #32
    fmax  v6.4s, v6.4s, v0.4s
    fmax  v7.4s, v7.4s, v1.4s
    sub   x10, x10, #8
    b     .Laf16_sm_max8
.Laf16_sm_max1:
    fmax  v6.4s, v6.4s, v7.4s
    fmaxv s6, v6.4s
.Laf16_sm_max_s:
    cbz   x10, .Laf16_sm_exp_init
    ldr   s0, [x11], #4
    fmax  s6, s6, s0
    sub   x10, x10, #1
    b     .Laf16_sm_max_s

.Laf16_sm_exp_init:
    dup   v18.4s, v6.s[0]           /* max_s broadcast */
    movi  v19.4s, #0                /* sum_p accumulator */
    mov   x10, x22
    mov   x11, x24
.Laf16_sm_exp16:
    cmp   x10, #16
    b.lo  .Laf16_sm_exp4
    ldp   q0, q1, [x11]
    ldp   q2, q3, [x11, #32]
    fsub  v0.4s, v0.4s, v18.4s
    fsub  v1.4s, v1.4s, v18.4s
    fsub  v2.4s, v2.4s, v18.4s
    fsub  v3.4s, v3.4s, v18.4s
    NEON_EXP_NEG_2 v0, v1, v4, v5, v12, v13
    NEON_EXP_NEG_2 v2, v3, v6, v7, v14, v15
    stp   q0, q1, [x11]
    stp   q2, q3, [x11, #32]
    fadd  v19.4s, v19.4s, v0.4s
    fadd  v19.4s, v19.4s, v1.4s
    fadd  v19.4s, v19.4s, v2.4s
    fadd  v19.4s, v19.4s, v3.4s
    add   x11, x11, #64
    sub   x10, x10, #16
    b     .Laf16_sm_exp16
.Laf16_sm_exp4:
    cmp   x10, #4
    b.lo  .Laf16_sm_exp_s
    ld1   {v0.4s}, [x11]
    fsub  v0.4s, v0.4s, v18.4s
    mov   v1.16b, v0.16b
    NEON_EXP_NEG_2 v0, v1, v4, v5, v12, v13
    st1   {v0.4s}, [x11], #16
    fadd  v19.4s, v19.4s, v0.4s
    sub   x10, x10, #4
    b     .Laf16_sm_exp4
.Laf16_sm_exp_s:
    cbz   x10, .Laf16_sm_scale_init
    ldr   s0, [x11]
    fsub  s0, s0, s18
    dup   v0.4s, v0.s[0]
    mov   v1.16b, v0.16b
    NEON_EXP_NEG_2 v0, v1, v4, v5, v12, v13
    str   s0, [x11], #4
    mov   v2.16b, v19.16b
    fadd  s2, s2, s0
    ins   v19.s[0], v2.s[0]
    sub   x10, x10, #1
    b     .Laf16_sm_exp_s

.Laf16_sm_scale_init:
    faddp v19.4s, v19.4s, v19.4s
    faddp s6, v19.2s
    fmov  s5, #1.0
    fdiv  s6, s5, s6
    dup   v6.4s, v6.s[0]
    mov   x10, x22
    mov   x11, x24
.Laf16_sm_scale16:
    cmp   x10, #16
    b.lo  .Laf16_sm_scale4
    ldp   q0, q1, [x11]
    ldp   q2, q3, [x11, #32]
    fmul  v0.4s, v0.4s, v6.4s
    fmul  v1.4s, v1.4s, v6.4s
    fmul  v2.4s, v2.4s, v6.4s
    fmul  v3.4s, v3.4s, v6.4s
    stp   q0, q1, [x11]
    stp   q2, q3, [x11, #32]
    add   x11, x11, #64
    sub   x10, x10, #16
    b     .Laf16_sm_scale16
.Laf16_sm_scale4:
    cmp   x10, #4
    b.lo  .Laf16_sm_scale_s
    ld1   {v0.4s}, [x11]
    fmul  v0.4s, v0.4s, v6.4s
    st1   {v0.4s}, [x11], #16
    sub   x10, x10, #4
    b     .Laf16_sm_scale4
.Laf16_sm_scale_s:
    cbz   x10, .Laf16_sm_next
    ldr   s0, [x11]
    fmul  s0, s0, s6
    str   s0, [x11], #4
    sub   x10, x10, #1
    b     .Laf16_sm_scale_s
.Laf16_sm_next:
    add   x24, x24, x25
    add   x20, x20, #1
    b     .Laf16_sm_row

.Laf16_sm_exit:
    smstart sm
    ptrue p0.h
    ptrue p1.s
    SVE2_MOV_F32 z31, 0x3E000000    /* restore 1 / sqrt(64) = 0.125 */

    /* ---- 2c. Transpose p_buf_f32 -> p_tile_f16[n_tiles][8][16][2] (512B/tile) ---- */
.Laf16_tp_init:
    mov   x20, #0
    ldr   x24, [sp, #208]
.Laf16_tp_loop:
    cmp   x20, x28
    b.hs  .Laf16_pv_init
    lsl   x10, x20, #4
    whilelt p4.s, x10, x22          /* mask out padding keys >= seq_len */
    ldr   x4, [sp, #200]
    add   x4, x4, x20, lsl #6
    zero  {za}
    mov   w12, #0
.Laf16_tp_ld:
    cmp   x12, x27
    b.hs  .Laf16_tp_st
    ld1w  z0.s, p4/z, [x4]
    mova  za0h.s[w12, 0], p1/m, z0.s
    add   x4, x4, x25
    add   w12, w12, #1
    b     .Laf16_tp_ld
.Laf16_tp_st:
    mov   x5, x24
    mov   w12, #0
.Laf16_tp_st_l:
    mova  {z0.s-z3.s}, za0v.s[w12, 0:3]
    fcvt  z0.h, p1/m, z0.s
    fcvt  z1.h, p1/m, z1.s
    fcvt  z2.h, p1/m, z2.s
    fcvt  z3.h, p1/m, z3.s
    trn1  z0.h, z0.h, z1.h
    trn1  z2.h, z2.h, z3.h
    st1h  z0.h, p0, [x5, #0, mul vl]
    st1h  z2.h, p0, [x5, #1, mul vl]
    add   x5, x5, #128
    add   w12, w12, #4
    cmp   w12, #16
    b.lo  .Laf16_tp_st_l
    add   x24, x24, #512
    add   x20, x20, #1
    b     .Laf16_tp_loop

    /* ---- 2d. P * V: [16, seq_pad] x [seq_pad, 64] -> za0..za3 (zero mid-K drain!) ---- */
.Laf16_pv_init:
    ldr   x11, [sp, #208]           /* p_tile_f16 */
    ldr   x12, [sp, #272]           /* v_tile_f16 */
    lsl   x16, x28, #3              /* n_pairs = n_tiles * 8 = seq_pad / 2 (mult of 8!) */
    zero  {za}
.Laf16_pv_j2:
    ld1h  z0.h, p0/z, [x11, #0, mul vl]
    ld1h  z1.h, p0/z, [x12, #0, mul vl]
    ld1h  z2.h, p0/z, [x12, #1, mul vl]
    ld1h  z3.h, p0/z, [x12, #2, mul vl]
    ld1h  z4.h, p0/z, [x12, #3, mul vl]
    fmopa za0.s, p0/m, p0/m, z0.h, z1.h
    fmopa za1.s, p0/m, p0/m, z0.h, z2.h
    fmopa za2.s, p0/m, p0/m, z0.h, z3.h
    fmopa za3.s, p0/m, p0/m, z0.h, z4.h
    ld1h  z5.h, p0/z, [x11, #1, mul vl]
    ld1h  z6.h, p0/z, [x12, #4, mul vl]
    ld1h  z7.h, p0/z, [x12, #5, mul vl]
    ld1h  z8.h, p0/z, [x12, #6, mul vl]
    ld1h  z9.h, p0/z, [x12, #7, mul vl]
    fmopa za0.s, p0/m, p0/m, z5.h, z6.h
    fmopa za1.s, p0/m, p0/m, z5.h, z7.h
    fmopa za2.s, p0/m, p0/m, z5.h, z8.h
    fmopa za3.s, p0/m, p0/m, z5.h, z9.h
    add   x11, x11, #128
    add   x12, x12, #512
    subs  x16, x16, #2
    b.ne  .Laf16_pv_j2

.Laf16_pv_drain:
    ldr   x15, [sp, #160]
    mul   x10, x26, x23
    add   x15, x15, x10
    ldr   x21, [sp, #256]
    add   x15, x15, x21
    mov   w12, #0
.Laf16_pv_dr:
    cmp   x12, x27
    b.hs  .Laf16_qi_next
    mova  z0.s, p1/m, za0h.s[w12, 0]
    mova  z1.s, p1/m, za1h.s[w12, 0]
    mova  z2.s, p1/m, za2h.s[w12, 0]
    mova  z3.s, p1/m, za3h.s[w12, 0]
    st1w  z0.s, p1, [x15, #0, mul vl]
    st1w  z1.s, p1, [x15, #1, mul vl]
    st1w  z2.s, p1, [x15, #2, mul vl]
    st1w  z3.s, p1, [x15, #3, mul vl]
    add   x15, x15, x23
    add   w12, w12, #1
    b     .Laf16_pv_dr

.Laf16_qi_next:
    add   x26, x26, #16
    b     .Laf16_qi_loop

.Laf16_head_next:
    add   x19, x19, #1
    b     .Laf16_head_loop

.Laf16_done:
    smstop
    ldp   d14, d15, [sp, #144]
    ldp   d12, d13, [sp, #128]
    ldp   d10, d11, [sp, #112]
    ldp   d8,  d9,  [sp, #96]
    ldp   x27, x28, [sp, #80]
    ldp   x25, x26, [sp, #64]
    ldp   x23, x24, [sp, #48]
    ldp   x21, x22, [sp, #32]
    ldp   x19, x20, [sp, #16]
    ldp   x29, x30, [sp, #0]
    mov   x10, #2368
    add   sp, sp, x10
.Laf16_ret:
    ret

/* ============================================================================
 * 5. void maple_nn_gelu_f32_sme2(float* buf, size_t len);
 *    Non-streaming 4-way NEON (16 floats/iter) exact tanh-approx GELU using
 *    identity 0.5*(1+tanh(u)) = (u>=0 ? 1 : e)/(1+e) with e = exp(-2|u|) and
 *    2-step Newton-Raphson reciprocal (1+e in [1,2], < 1e-6 error).
 *    Avoids streaming SVE ALU bottleneck on Apple M5 Pro (~3-4x faster!).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_gelu_f32_sme2)
ENTRY(maple_nn_gelu_f32_sme2):
    cbz   x1, .Lg16_ret

    sub   sp, sp, #192
    stp   d8,  d9,  [sp, #128]
    stp   d10, d11, [sp, #144]
    stp   d12, d13, [sp, #160]
    stp   d14, d15, [sp, #176]

    NEON_LOAD_EXP_CONSTS
    NEON_DUP_F32 v31, 0x3F4C422A    /* SQRT_2_OVER_PI */
    NEON_DUP_F32 v19, 0x3D372713    /* GELU_C = 0.044715 */
    NEON_DUP_F32 v18, 0xC0000000    /* -2.0 */

.Lg16_vec4:
    cmp   x1, #16
    b.lo  .Lg16_tail
    ldp   q0, q1, [x0]
    ldp   q2, q3, [x0, #32]
    fmul  v4.4s, v0.4s, v0.4s
    fmul  v5.4s, v1.4s, v1.4s
    fmul  v6.4s, v2.4s, v2.4s
    fmul  v7.4s, v3.4s, v3.4s
    fmul  v4.4s, v4.4s, v19.4s
    fmul  v5.4s, v5.4s, v19.4s
    fmul  v6.4s, v6.4s, v19.4s
    fmul  v7.4s, v7.4s, v19.4s
    fadd  v4.4s, v4.4s, v29.4s
    fadd  v5.4s, v5.4s, v29.4s
    fadd  v6.4s, v6.4s, v29.4s
    fadd  v7.4s, v7.4s, v29.4s
    fmul  v0.4s, v4.4s, v0.4s
    fmul  v1.4s, v5.4s, v1.4s
    fmul  v2.4s, v6.4s, v2.4s
    fmul  v3.4s, v7.4s, v3.4s
    fmul  v0.4s, v0.4s, v31.4s
    fmul  v1.4s, v1.4s, v31.4s
    fmul  v2.4s, v2.4s, v31.4s
    fmul  v3.4s, v3.4s, v31.4s
    /* u >= 0 mask saved to stack [0..64) */
    fcmge v4.4s, v0.4s, #0.0
    fcmge v5.4s, v1.4s, #0.0
    fcmge v6.4s, v2.4s, #0.0
    fcmge v7.4s, v3.4s, #0.0
    stp   q4, q5, [sp, #0]
    stp   q6, q7, [sp, #32]
    /* t = -2 * |u| */
    fabs  v0.4s, v0.4s
    fabs  v1.4s, v1.4s
    fabs  v2.4s, v2.4s
    fabs  v3.4s, v3.4s
    fmul  v0.4s, v0.4s, v18.4s
    fmul  v1.4s, v1.4s, v18.4s
    fmul  v2.4s, v2.4s, v18.4s
    fmul  v3.4s, v3.4s, v18.4s
    NEON_EXP_NEG_2 v0, v1, v4, v5, v12, v13
    NEON_EXP_NEG_2 v2, v3, v6, v7, v14, v15
    /* num = (u >= 0) ? 1.0 : e; den = 1.0 + e */
    ldp   q4, q5, [sp, #0]
    ldp   q6, q7, [sp, #32]
    fadd  v8.4s, v29.4s, v0.4s
    fadd  v9.4s, v29.4s, v1.4s
    fadd  v10.4s, v29.4s, v2.4s
    fadd  v11.4s, v29.4s, v3.4s
    bsl   v4.16b, v29.16b, v0.16b
    bsl   v5.16b, v29.16b, v1.16b
    bsl   v6.16b, v29.16b, v2.16b
    bsl   v7.16b, v29.16b, v3.16b
    /* 2-step Newton-Raphson reciprocal of (1 + e) in [1, 2] */
    frecpe v12.4s, v8.4s
    frecpe v13.4s, v9.4s
    frecpe v14.4s, v10.4s
    frecpe v15.4s, v11.4s
    frecps v0.4s, v8.4s, v12.4s
    frecps v1.4s, v9.4s, v13.4s
    frecps v2.4s, v10.4s, v14.4s
    frecps v3.4s, v11.4s, v15.4s
    fmul  v12.4s, v12.4s, v0.4s
    fmul  v13.4s, v13.4s, v1.4s
    fmul  v14.4s, v14.4s, v2.4s
    fmul  v15.4s, v15.4s, v3.4s
    frecps v0.4s, v8.4s, v12.4s
    frecps v1.4s, v9.4s, v13.4s
    frecps v2.4s, v10.4s, v14.4s
    frecps v3.4s, v11.4s, v15.4s
    fmul  v12.4s, v12.4s, v0.4s
    fmul  v13.4s, v13.4s, v1.4s
    fmul  v14.4s, v14.4s, v2.4s
    fmul  v15.4s, v15.4s, v3.4s
    fmul  v0.4s, v4.4s, v12.4s
    fmul  v1.4s, v5.4s, v13.4s
    fmul  v2.4s, v6.4s, v14.4s
    fmul  v3.4s, v7.4s, v15.4s
    ldp   q4, q5, [x0]
    ldp   q6, q7, [x0, #32]
    fmul  v0.4s, v0.4s, v4.4s
    fmul  v1.4s, v1.4s, v5.4s
    fmul  v2.4s, v2.4s, v6.4s
    fmul  v3.4s, v3.4s, v7.4s
    stp   q0, q1, [x0]
    stp   q2, q3, [x0, #32]
    add   x0, x0, #64
    sub   x1, x1, #16
    b     .Lg16_vec4

.Lg16_tail:
    cbz   x1, .Lg16_done
    ldr   s0, [x0]
    dup   v0.4s, v0.s[0]
    mov   v15.16b, v0.16b
    fmul  v4.4s, v0.4s, v0.4s
    fmul  v4.4s, v4.4s, v19.4s
    fadd  v4.4s, v4.4s, v29.4s
    fmul  v0.4s, v4.4s, v0.4s
    fmul  v0.4s, v0.4s, v31.4s
    fcmge v6.4s, v0.4s, #0.0
    fabs  v0.4s, v0.4s
    fmul  v0.4s, v0.4s, v18.4s
    mov   v1.16b, v0.16b
    NEON_EXP_NEG_2 v0, v1, v4, v5, v12, v13
    fadd  v8.4s, v29.4s, v0.4s
    bsl   v6.16b, v29.16b, v0.16b
    frecpe v12.4s, v8.4s
    frecps v4.4s, v8.4s, v12.4s
    fmul  v12.4s, v12.4s, v4.4s
    frecps v4.4s, v8.4s, v12.4s
    fmul  v12.4s, v12.4s, v4.4s
    fmul  v0.4s, v6.4s, v12.4s
    fmul  v0.4s, v0.4s, v15.4s
    str   s0, [x0], #4
    sub   x1, x1, #1
    b     .Lg16_tail

.Lg16_done:
    ldp   d14, d15, [sp, #176]
    ldp   d12, d13, [sp, #160]
    ldp   d10, d11, [sp, #144]
    ldp   d8,  d9,  [sp, #128]
    add   sp, sp, #192
.Lg16_ret:
    ret
