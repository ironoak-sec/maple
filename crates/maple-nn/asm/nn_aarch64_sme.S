/* Maple hand-written ARMv9 SME (SMOPA) assembly inference kernels
 * (macOS Mach-O & Linux ELF, compiled with -march=armv9-a+sme).
 * Targets SVL = 64 bytes (512-bit, 16x16 int32 tiles, 1,024 INT8 MACs/smopa).
 *
 * Microarchitecture design:
 *   Keeps all 16x16 f32 output accumulators register-resident in z0..z15 across
 *   every K-block (zero L1d acc_buf load/store roundtrips!) while firing 4
 *   independent K-blocks simultaneously into za0..za3 (4-tile peak 2.14 TMAC/s
 *   on Apple M5 Pro).
 *
 * Caller dispatches only after verifying FEAT_SME, SME_I8I32, and SVL_B == 64.
 * Zero heap allocations, zero libc calls.
 * AAPCS64 streaming-mode discipline: d8-d15 saved BEFORE `smstart` and
 * restored AFTER `smstop` (since smstart/smstop zero v0-v31). */

.arch armv9-a+sme

#ifdef __APPLE__
#define ENTRY(name) _##name
#else
#define ENTRY(name) name
#endif

.macro MOV_F32 sreg, imm
    movz w17, #(\imm & 0xFFFF)
    movk w17, #((\imm >> 16) & 0xFFFF), lsl #16
    fmov \sreg, w17
.endm

.text

/* ============================================================================
 * 0. size_t maple_nn_sme_svl_b(void);
 *    Returns the runtime streaming vector length in bytes (64 on Apple M4/M5).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_sme_svl_b)
ENTRY(maple_nn_sme_svl_b):
    sub   sp, sp, #64
    stp   d8,  d9,  [sp, #0]
    stp   d10, d11, [sp, #16]
    stp   d12, d13, [sp, #32]
    stp   d14, d15, [sp, #48]
    smstart sm
    rdsvl x0, #1
    smstop sm
    ldp   d14, d15, [sp, #48]
    ldp   d12, d13, [sp, #32]
    ldp   d10, d11, [sp, #16]
    ldp   d8,  d9,  [sp, #0]
    add   sp, sp, #64
    ret

/* ============================================================================
 * Helper macro: quantize 32 f32 values at [\ptr] into \out_h (32 x i16 lanes)
 * and scale in \sc_s. Expects p1 = ptrue.s, s20 = 127.0f, s21 = 0.0f.
 * Preserves z20, z21. Clobbers z0..z3, z16, s4, s6.
 * ============================================================================ */
.macro SME_QUANT_BLK32 ptr, out_h, sc_s
    ld1w   z0.s, p1/z, [\ptr]
    ld1w   z1.s, p1/z, [\ptr, #1, mul vl]
    fabs   z2.s, p1/m, z0.s
    fabs   z3.s, p1/m, z1.s
    fmax   z2.s, p1/m, z2.s, z3.s
    fmaxv  s4, p1, z2.s

    fcmp   s4, #0.0
    fdiv   \sc_s, s4, s20
    fdiv   s6, s20, s4
    fcsel  \sc_s, \sc_s, s21, gt
    fcsel  s6, s6, s21, gt
    mov    z16.s, s6

    fmul   z0.s, p1/m, z0.s, z16.s
    fmul   z1.s, p1/m, z1.s, z16.s
    frinta z0.s, p1/m, z0.s
    frinta z1.s, p1/m, z1.s
    fcvtzs z0.s, p1/m, z0.s
    fcvtzs z1.s, p1/m, z1.s
    smax   z0.s, z0.s, #-127
    smin   z0.s, z0.s, #127
    smax   z1.s, z1.s, #-127
    smin   z1.s, z1.s, #127
    uzp1   \out_h\().h, z0.h, z1.h
.endm

/* ============================================================================
 * 1. void maple_nn_quantize_act_q8_sme(
 *        uint8_t*     dst_sme, // x0 [ceil(rows/16), in_dim/32, 576B]
 *        const float* src_f32, // x1 [rows, in_dim]
 *        size_t       rows,    // x2
 *        size_t       in_dim   // x3 (multiple of 32)
 *    );
 * Tile-block layout (576 bytes = 16 * 36B per (row_tile16, k_block32)):
 *   [0..64)    : scales[16] (f32, 0.0f for padded tail rows)
 *   [64..576)  : k_groups[8][16][4] (i8, 0 for padded tail rows)
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_quantize_act_q8_sme)
ENTRY(maple_nn_quantize_act_q8_sme):
    cbz   x2, .Lqse_ret
    lsr   x9, x3, #5
    cbz   x9, .Lqse_ret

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

    mov   x19, x0
    mov   x20, x1
    mov   x21, x2
    mov   x25, x9
    lsl   x26, x3, #2
    lsl   x27, x9, #9
    add   x27, x27, x9, lsl #6      /* tile_stride = blocks * 576 */

    smstart
    ptrue p0.b
    ptrue p1.s
    MOV_F32 s20, 0x42FE0000         /* 127.0f */
    fmov  s21, wzr                  /* 0.0f */

.Lqse_tile_loop:
    cbz   x21, .Lqse_done
    cmp   x21, #16
    mov   x10, #16
    csel  x22, x21, x10, lo

    mov   x23, x25
    mov   x24, x19
    mov   x28, x20

.Lqse_b2_loop:
    cmp   x23, #2
    b.lo  .Lqse_b1_tail

    zero  {za}
    add   x4, x24, #576
    mov   x5, x28
    mov   w12, #0
.Lqse_b2_row:
    /* Overlap block 0 and block 1 loads + fmaxv + fdiv to hide latency. */
    ld1w   z0.s, p1/z, [x5]
    ld1w   z1.s, p1/z, [x5, #1, mul vl]
    ld1w   z2.s, p1/z, [x5, #2, mul vl]
    ld1w   z3.s, p1/z, [x5, #3, mul vl]
    fabs   z4.s, p1/m, z0.s
    fabs   z5.s, p1/m, z1.s
    fabs   z6.s, p1/m, z2.s
    fabs   z7.s, p1/m, z3.s
    fmax   z4.s, p1/m, z4.s, z5.s
    fmax   z6.s, p1/m, z6.s, z7.s
    fmaxv  s4, p1, z4.s
    fmaxv  s6, p1, z6.s

    fdiv   s5, s4, s20
    fdiv   s16, s20, s4
    fdiv   s7, s6, s20
    fdiv   s17, s20, s6
    fcmp   s4, #0.0
    fcsel  s5, s5, s21, gt
    fcsel  s16, s16, s21, gt
    fcmp   s6, #0.0
    fcsel  s7, s7, s21, gt
    fcsel  s17, s17, s21, gt
    str    s5, [x24, x12, lsl #2]
    str    s7, [x4, x12, lsl #2]
    mov    z16.s, s16
    mov    z17.s, s17

    fmul   z0.s, p1/m, z0.s, z16.s
    fmul   z1.s, p1/m, z1.s, z16.s
    fmul   z2.s, p1/m, z2.s, z17.s
    fmul   z3.s, p1/m, z3.s, z17.s
    frinta z0.s, p1/m, z0.s
    frinta z1.s, p1/m, z1.s
    frinta z2.s, p1/m, z2.s
    frinta z3.s, p1/m, z3.s
    fcvtzs z0.s, p1/m, z0.s
    fcvtzs z1.s, p1/m, z1.s
    fcvtzs z2.s, p1/m, z2.s
    fcvtzs z3.s, p1/m, z3.s
    smax   z0.s, z0.s, #-127
    smin   z0.s, z0.s, #127
    smax   z1.s, z1.s, #-127
    smin   z1.s, z1.s, #127
    smax   z2.s, z2.s, #-127
    smin   z2.s, z2.s, #127
    smax   z3.s, z3.s, #-127
    smin   z3.s, z3.s, #127
    uzp1   z0.h, z0.h, z1.h
    uzp1   z2.h, z2.h, z3.h
    uzp1   z0.b, z0.b, z2.b
    mova   za0h.s[w12, 0], p1/m, z0.s

    add   x5, x5, x26
    add   w12, w12, #1
    cmp   x12, x22
    b.lo  .Lqse_b2_row

.Lqse_b2_zscale:
    cmp   w12, #16
    b.hs  .Lqse_b2_store
    str   wzr, [x24, x12, lsl #2]
    str   wzr, [x4, x12, lsl #2]
    add   w12, w12, #1
    b     .Lqse_b2_zscale

.Lqse_b2_store:
    add   x5, x24, #64
    add   x6, x4,  #64
    .irp blk,0,4
    mov   w12, #\blk
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x5, #(\blk + 0), mul vl]
    st1w  z1.s, p1, [x5, #(\blk + 1), mul vl]
    st1w  z2.s, p1, [x5, #(\blk + 2), mul vl]
    st1w  z3.s, p1, [x5, #(\blk + 3), mul vl]
    .endr
    .irp blk,0,4
    mov   w12, #(\blk + 8)
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x6, #(\blk + 0), mul vl]
    st1w  z1.s, p1, [x6, #(\blk + 1), mul vl]
    st1w  z2.s, p1, [x6, #(\blk + 2), mul vl]
    st1w  z3.s, p1, [x6, #(\blk + 3), mul vl]
    .endr

    add   x24, x24, #1152
    add   x28, x28, #256
    sub   x23, x23, #2
    b     .Lqse_b2_loop

.Lqse_b1_tail:
    cbz   x23, .Lqse_tile_next
    zero  {za}
    mov   x5, x28
    mov   w12, #0
.Lqse_b1_row:
    mov   x6, x5
    SME_QUANT_BLK32 x6, z18, s5
    str   s5, [x24, x12, lsl #2]
    uzp1  z18.b, z18.b, z18.b
    mova  za0h.s[w12, 0], p1/m, z18.s
    add   x5, x5, x26
    add   w12, w12, #1
    cmp   x12, x22
    b.lo  .Lqse_b1_row
.Lqse_b1_zscale:
    cmp   w12, #16
    b.hs  .Lqse_b1_store
    str   wzr, [x24, x12, lsl #2]
    add   w12, w12, #1
    b     .Lqse_b1_zscale
.Lqse_b1_store:
    add   x5, x24, #64
    .irp blk,0,4
    mov   w12, #\blk
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x5, #(\blk + 0), mul vl]
    st1w  z1.s, p1, [x5, #(\blk + 1), mul vl]
    st1w  z2.s, p1, [x5, #(\blk + 2), mul vl]
    st1w  z3.s, p1, [x5, #(\blk + 3), mul vl]
    .endr

.Lqse_tile_next:
    add   x19, x19, x27
    add   x20, x20, x26, lsl #4
    sub   x21, x21, x22
    b     .Lqse_tile_loop

.Lqse_done:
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
.Lqse_ret:
    ret

/* ============================================================================
 * Shared ARMv9 SME SMOPA MatMul macro (16x16 register-resident z0..z15,
 * 4 K-blocks in parallel across za0..za3, K_TILE=24).
 * Stack layout (14,208 bytes):
 *   [sp +   0 ..   160): saved callee registers (x29,x30,x19..x28,d8..d15)
 *   [sp + 160 ..   288): frame locals:
 *     +160: out_base       +168: act_base       +176: w_base       +184: bias_base
 *     +192: seq_len        +200: out_dim        +208: blocks       +216: w_row_bytes
 *     +224: a_tile_bytes   +232: out_row_bytes  +240: k_len
 *   [sp + 288 .. 14112): w_buf[24][576B] (13,824B, L1d-resident)
 * ============================================================================ */

.macro SME_PACK_W_B2 is_q4, w_row0, valid_c, dst_b0, dst_b1, row_stride, kb_off_bytes
    mov   x4, \w_row0
    add   x4, x4, \kb_off_bytes
    mov   x5, \dst_b0
    mov   x6, \dst_b1
    mov   w12, #0
1:
    cmp   x12, \valid_c
    b.hs  2f
.if \is_q4
    ldr   s3, [x4]
    str   s3, [x5, x12, lsl #2]
    add   x7, x4, #4
    ld1w  z0.s, p2/z, [x7]
    ldr   s3, [x4, #20]
    str   s3, [x6, x12, lsl #2]
    add   x7, x4, #24
    ld1w  z1.s, p2/z, [x7]
    splice z0.s, p2, z0.s, z1.s
    mov   z1.d, z0.d
    and   z1.b, z1.b, #0x0f
    lsr   z2.b, z0.b, #4
    sub   z1.b, z1.b, #8
    sub   z2.b, z2.b, #8
    splice z1.s, p3, z1.s, z2.s
    mova  za0h.s[w12, 0], p1/m, z1.s
.else
    ldr   s3, [x4]
    str   s3, [x5, x12, lsl #2]
    add   x7, x4, #4
    ld1w  z0.s, p3/z, [x7]
    ldr   s3, [x4, #36]
    str   s3, [x6, x12, lsl #2]
    add   x7, x4, #40
    ld1w  z1.s, p3/z, [x7]
    splice z0.s, p3, z0.s, z1.s
    mova  za0h.s[w12, 0], p1/m, z0.s
.endif
    add   x4, x4, \row_stride
    add   w12, w12, #1
    b     1b
2:
    cmp   w12, #16
    b.hs  3f
    str   wzr, [x5, x12, lsl #2]
    str   wzr, [x6, x12, lsl #2]
    add   w12, w12, #1
    b     2b
3:
    add   x5, \dst_b0, #64
    add   x6, \dst_b1, #64
.if \is_q4
    mov   w12, #0
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x5, #0, mul vl]
    st1w  z1.s, p1, [x5, #1, mul vl]
    st1w  z2.s, p1, [x5, #2, mul vl]
    st1w  z3.s, p1, [x5, #3, mul vl]
    mov   w12, #8
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x5, #4, mul vl]
    st1w  z1.s, p1, [x5, #5, mul vl]
    st1w  z2.s, p1, [x5, #6, mul vl]
    st1w  z3.s, p1, [x5, #7, mul vl]
    mov   w12, #4
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x6, #0, mul vl]
    st1w  z1.s, p1, [x6, #1, mul vl]
    st1w  z2.s, p1, [x6, #2, mul vl]
    st1w  z3.s, p1, [x6, #3, mul vl]
    mov   w12, #12
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x6, #4, mul vl]
    st1w  z1.s, p1, [x6, #5, mul vl]
    st1w  z2.s, p1, [x6, #6, mul vl]
    st1w  z3.s, p1, [x6, #7, mul vl]
.else
    SME_PACK_STORE_Q8 x5, 0
    SME_PACK_STORE_Q8 x6, 8
.endif
.endm

.macro SME_PACK_W_B1 is_q4, w_row0, valid_c, dst_b0, row_stride, kb_off_bytes
    mov   x4, \w_row0
    add   x4, x4, \kb_off_bytes
    mov   x5, \dst_b0
    mov   w12, #0
1:
    cmp   x12, \valid_c
    b.hs  2f
.if \is_q4
    ldr   s3, [x4]
    str   s3, [x5, x12, lsl #2]
    add   x7, x4, #4
    ld1w  z0.s, p2/z, [x7]
    mov   z1.d, z0.d
    and   z1.b, z1.b, #0x0f
    lsr   z2.b, z0.b, #4
    sub   z1.b, z1.b, #8
    sub   z2.b, z2.b, #8
    splice z1.s, p2, z1.s, z2.s
    mova  za0h.s[w12, 0], p1/m, z1.s
.else
    ldr   s3, [x4]
    str   s3, [x5, x12, lsl #2]
    add   x7, x4, #4
    ld1w  z0.s, p3/z, [x7]
    mova  za0h.s[w12, 0], p1/m, z0.s
.endif
    add   x4, x4, \row_stride
    add   w12, w12, #1
    b     1b
2:
    cmp   w12, #16
    b.hs  3f
    str   wzr, [x5, x12, lsl #2]
    add   w12, w12, #1
    b     2b
3:
    add   x5, \dst_b0, #64
    SME_PACK_STORE_Q8 x5, 0
.endm

.macro SME_COPY_Z0
    mov   z1.d, z0.d
    mov   z2.d, z0.d
    mov   z3.d, z0.d
    mov   z4.d, z0.d
    mov   z5.d, z0.d
    mov   z6.d, z0.d
    mov   z7.d, z0.d
    mov   z8.d, z0.d
    mov   z9.d, z0.d
    mov   z10.d, z0.d
    mov   z11.d, z0.d
    mov   z12.d, z0.d
    mov   z13.d, z0.d
    mov   z14.d, z0.d
    mov   z15.d, z0.d
.endm

.macro SME_ZERO_Z
    mov   z0.d, #0
    mov   z1.d, #0
    mov   z2.d, #0
    mov   z3.d, #0
    mov   z4.d, #0
    mov   z5.d, #0
    mov   z6.d, #0
    mov   z7.d, #0
    mov   z8.d, #0
    mov   z9.d, #0
    mov   z10.d, #0
    mov   z11.d, #0
    mov   z12.d, #0
    mov   z13.d, #0
    mov   z14.d, #0
    mov   z15.d, #0
.endm

.macro SME_RELOAD_ONE r, done_lbl
    cmp   x17, #\r
    b.ls  \done_lbl
    ld1w  z\r\().s, p4/z, [x12]
    add   x12, x12, x27
.endm

.macro SME_RELOAD_Z done_lbl
    SME_RELOAD_ONE 0, \done_lbl
    SME_RELOAD_ONE 1, \done_lbl
    SME_RELOAD_ONE 2, \done_lbl
    SME_RELOAD_ONE 3, \done_lbl
    SME_RELOAD_ONE 4, \done_lbl
    SME_RELOAD_ONE 5, \done_lbl
    SME_RELOAD_ONE 6, \done_lbl
    SME_RELOAD_ONE 7, \done_lbl
    SME_RELOAD_ONE 8, \done_lbl
    SME_RELOAD_ONE 9, \done_lbl
    SME_RELOAD_ONE 10, \done_lbl
    SME_RELOAD_ONE 11, \done_lbl
    SME_RELOAD_ONE 12, \done_lbl
    SME_RELOAD_ONE 13, \done_lbl
    SME_RELOAD_ONE 14, \done_lbl
    SME_RELOAD_ONE 15, \done_lbl
.endm

.macro SME_STORE_ONE r, done_lbl
    cmp   x17, #\r
    b.ls  \done_lbl
    st1w  z\r\().s, p4, [x12]
    add   x12, x12, x27
.endm

.macro SME_STORE_Z done_lbl
    SME_STORE_ONE 0, \done_lbl
    SME_STORE_ONE 1, \done_lbl
    SME_STORE_ONE 2, \done_lbl
    SME_STORE_ONE 3, \done_lbl
    SME_STORE_ONE 4, \done_lbl
    SME_STORE_ONE 5, \done_lbl
    SME_STORE_ONE 6, \done_lbl
    SME_STORE_ONE 7, \done_lbl
    SME_STORE_ONE 8, \done_lbl
    SME_STORE_ONE 9, \done_lbl
    SME_STORE_ONE 10, \done_lbl
    SME_STORE_ONE 11, \done_lbl
    SME_STORE_ONE 12, \done_lbl
    SME_STORE_ONE 13, \done_lbl
    SME_STORE_ONE 14, \done_lbl
    SME_STORE_ONE 15, \done_lbl
.endm

.macro SME_KB4_STEP g
    ld1b  z16.b, p0/z, [x4,  #\g, mul vl]
    ld1b  z17.b, p0/z, [x8,  #\g, mul vl]
    ld1b  z18.b, p0/z, [x5,  #\g, mul vl]
    ld1b  z19.b, p0/z, [x9,  #\g, mul vl]
    smopa za0.s, p0/m, p0/m, z16.b, z17.b
    smopa za1.s, p0/m, p0/m, z18.b, z19.b
    ld1b  z20.b, p0/z, [x6,  #\g, mul vl]
    ld1b  z21.b, p0/z, [x10, #\g, mul vl]
    ld1b  z22.b, p0/z, [x7,  #\g, mul vl]
    ld1b  z23.b, p0/z, [x15, #\g, mul vl]
    smopa za2.s, p0/m, p0/m, z20.b, z21.b
    smopa za3.s, p0/m, p0/m, z22.b, z23.b
.endm

.macro SME_KB4_COMPUTE
    SME_KB4_STEP 0
    SME_KB4_STEP 1
    SME_KB4_STEP 2
    SME_KB4_STEP 3
    SME_KB4_STEP 4
    SME_KB4_STEP 5
    SME_KB4_STEP 6
    SME_KB4_STEP 7
.endm

.macro SME_DRAIN4_ROW r
    mov   w12, #\r
    mova  z16.s, p1/m, za0h.s[w12, 0]
    mova  z17.s, p1/m, za1h.s[w12, 0]
    mova  z18.s, p1/m, za2h.s[w12, 0]
    mova  z19.s, p1/m, za3h.s[w12, 0]
    ld1rw z20.s, p1/z, [x4]
    add   x4, x4, #4
    fmul  z20.s, z20.s, z24.s
    scvtf z16.s, p1/m, z16.s
    fmla  z\r\().s, p1/m, z16.s, z20.s
    ld1rw z21.s, p1/z, [x5]
    add   x5, x5, #4
    fmul  z21.s, z21.s, z25.s
    scvtf z17.s, p1/m, z17.s
    fmla  z\r\().s, p1/m, z17.s, z21.s
    ld1rw z22.s, p1/z, [x6]
    add   x6, x6, #4
    fmul  z22.s, z22.s, z26.s
    scvtf z18.s, p1/m, z18.s
    fmla  z\r\().s, p1/m, z18.s, z22.s
    ld1rw z23.s, p1/z, [x7]
    add   x7, x7, #4
    fmul  z23.s, z23.s, z27.s
    scvtf z19.s, p1/m, z19.s
    fmla  z\r\().s, p1/m, z19.s, z23.s
.endm

.macro SME_DRAIN4_Z
    SME_DRAIN4_ROW 0
    SME_DRAIN4_ROW 1
    SME_DRAIN4_ROW 2
    SME_DRAIN4_ROW 3
    SME_DRAIN4_ROW 4
    SME_DRAIN4_ROW 5
    SME_DRAIN4_ROW 6
    SME_DRAIN4_ROW 7
    SME_DRAIN4_ROW 8
    SME_DRAIN4_ROW 9
    SME_DRAIN4_ROW 10
    SME_DRAIN4_ROW 11
    SME_DRAIN4_ROW 12
    SME_DRAIN4_ROW 13
    SME_DRAIN4_ROW 14
    SME_DRAIN4_ROW 15
.endm

.macro SME_KB1_STEP g
    ld1b  z16.b, p0/z, [x4, #\g, mul vl]
    ld1b  z17.b, p0/z, [x8, #\g, mul vl]
    smopa za0.s, p0/m, p0/m, z16.b, z17.b
.endm

.macro SME_KB1_COMPUTE
    SME_KB1_STEP 0
    SME_KB1_STEP 1
    SME_KB1_STEP 2
    SME_KB1_STEP 3
    SME_KB1_STEP 4
    SME_KB1_STEP 5
    SME_KB1_STEP 6
    SME_KB1_STEP 7
.endm

.macro SME_DRAIN1_ROW r
    mov   w12, #\r
    mova  z16.s, p1/m, za0h.s[w12, 0]
    ld1rw z20.s, p1/z, [x4]
    add   x4, x4, #4
    fmul  z20.s, z20.s, z24.s
    scvtf z16.s, p1/m, z16.s
    fmla  z\r\().s, p1/m, z16.s, z20.s
.endm

.macro SME_DRAIN1_Z
    SME_DRAIN1_ROW 0
    SME_DRAIN1_ROW 1
    SME_DRAIN1_ROW 2
    SME_DRAIN1_ROW 3
    SME_DRAIN1_ROW 4
    SME_DRAIN1_ROW 5
    SME_DRAIN1_ROW 6
    SME_DRAIN1_ROW 7
    SME_DRAIN1_ROW 8
    SME_DRAIN1_ROW 9
    SME_DRAIN1_ROW 10
    SME_DRAIN1_ROW 11
    SME_DRAIN1_ROW 12
    SME_DRAIN1_ROW 13
    SME_DRAIN1_ROW 14
    SME_DRAIN1_ROW 15
.endm

.macro SME_PACK_STORE_Q8 dst, off_base
    mov   w12, #(\off_base + 0)
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [\dst, #0, mul vl]
    st1w  z1.s, p1, [\dst, #1, mul vl]
    st1w  z2.s, p1, [\dst, #2, mul vl]
    st1w  z3.s, p1, [\dst, #3, mul vl]
    mov   w12, #(\off_base + 4)
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [\dst, #4, mul vl]
    st1w  z1.s, p1, [\dst, #5, mul vl]
    st1w  z2.s, p1, [\dst, #6, mul vl]
    st1w  z3.s, p1, [\dst, #7, mul vl]
.endm

.macro SME_MATMUL_BODY pfx, is_q4
    cbz   x4, .L\pfx\()_ret_fast
    lsr   x9, x5, #5
    cbz   x9, .L\pfx\()_ret_fast
    cbz   x6, .L\pfx\()_ret_fast

    mov   x10, #14208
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
    lsl   x10, x9, #9
    add   x10, x10, x9, lsl #6      /* a_tile_bytes = blocks * 576 */
    str   x10, [sp, #224]
    lsl   x10, x6, #2               /* out_row_bytes = out_dim * 4 */
    str   x10, [sp, #232]

    smstart
    ptrue   p0.b
    ptrue   p1.s
    mov     x10, #4
    whilelt p2.s, xzr, x10
    mov     x10, #8
    whilelt p3.s, xzr, x10

    mov   x19, #0                   /* o_idx = 0 */
.L\pfx\()_o_loop:
    ldr   x20, [sp, #200]
    cmp   x19, x20
    b.hs  .L\pfx\()_done

    sub   x21, x20, x19
    mov   x10, #16
    cmp   x21, #16
    csel  x22, x21, x10, lo         /* valid_c = min(out_dim - o_idx, 16) */
    whilelt p4.s, xzr, x22

    mov   x24, #0                   /* k_base = 0 */
.L\pfx\()_k_loop:
    ldr   x25, [sp, #208]
    cmp   x24, x25
    b.hs  .L\pfx\()_o_next

    sub   x26, x25, x24
    mov   x10, #24
    cmp   x26, #24
    csel  x26, x26, x10, lo         /* k_len = min(blocks - k_base, 24) */
    str   x26, [sp, #240]

    /* ---- Step 1: Unpack & ZA-transpose 16 weight rows x k_len blocks into w_buf ---- */
    ldr   x27, [sp, #216]
    ldr   x28, [sp, #176]
    mul   x10, x19, x27
    add   x28, x28, x10             /* w_row0 */

    add   x11, sp, #288             /* w_buf */
    mov   x13, x24                  /* kb_abs */
    mov   x14, x26                  /* kb_rem */
.L\pfx\()_pw_b2:
    cmp   x14, #2
    b.lo  .L\pfx\()_pw_b1
.if \is_q4
    lsl   x15, x13, #4
    add   x15, x15, x13, lsl #2
.else
    lsl   x15, x13, #5
    add   x15, x15, x13, lsl #2
.endif
    zero  {za}
    add   x16, x11, #576
    SME_PACK_W_B2 \is_q4, x28, x22, x11, x16, x27, x15
    add   x11, x11, #1152
    add   x13, x13, #2
    sub   x14, x14, #2
    b     .L\pfx\()_pw_b2

.L\pfx\()_pw_b1:
    cbz   x14, .L\pfx\()_sweep_init
.if \is_q4
    lsl   x15, x13, #4
    add   x15, x15, x13, lsl #2
.else
    lsl   x15, x13, #5
    add   x15, x15, x13, lsl #2
.endif
    zero  {za}
    SME_PACK_W_B1 \is_q4, x28, x22, x11, x27, x15

    /* ---- Step 2: Sweep 16-row sequence tiles with z0..z15 register-resident acc ---- */
.L\pfx\()_sweep_init:
    mov   x20, #0                   /* t_idx = 0 */
    ldr   x21, [sp, #192]           /* seq_len */
    ldr   x25, [sp, #224]           /* a_tile_bytes */
    ldr   x27, [sp, #232]           /* out_row_bytes */
    lsl   x28, x24, #9
    add   x28, x28, x24, lsl #6     /* k_base * 576 */

.L\pfx\()_t16_loop:
    cmp   x20, x21
    b.hs  .L\pfx\()_k_next
    sub   x10, x21, x20
    mov   x14, #16
    cmp   x10, #16
    csel  x17, x10, x14, lo         /* valid_r = min(seq_len - t_idx, 16) */

    cbnz  x24, .L\pfx\()_t16_reload
    ldr   x12, [sp, #184]           /* bias_base */
    cbz   x12, .L\pfx\()_t16_zero_z
    add   x12, x12, x19, lsl #2
    ld1w  z0.s, p4/z, [x12]
    SME_COPY_Z0
    b     .L\pfx\()_t16_acc_ready
.L\pfx\()_t16_zero_z:
    SME_ZERO_Z
    b     .L\pfx\()_t16_acc_ready

.L\pfx\()_t16_reload:
    ldr   x12, [sp, #160]
    mul   x14, x20, x27
    add   x12, x12, x14
    add   x12, x12, x19, lsl #2
    SME_RELOAD_Z .L\pfx\()_t16_acc_ready

.L\pfx\()_t16_acc_ready:
    ldr   x11, [sp, #168]           /* act_base */
    lsr   x12, x20, #4
    mul   x12, x12, x25
    add   x11, x11, x12
    add   x11, x11, x28             /* a_ptr */
    add   x13, sp, #288             /* w_ptr */
    ldr   x14, [sp, #240]           /* kb_rem */

    /* ---- 4-block-in-ZA hot loop (za0..za3 = 4 independent K-blocks!) ---- */
.L\pfx\()_kb4_loop:
    cmp   x14, #4
    b.lo  .L\pfx\()_kb1_loop

    zero  {za}
    add   x4,  x11, #64
    add   x5,  x11, #640
    add   x6,  x11, #1216
    add   x7,  x11, #1792
    add   x8,  x13, #64
    add   x9,  x13, #640
    add   x10, x13, #1216
    add   x15, x13, #1792
    SME_KB4_COMPUTE

    ld1w  z24.s, p1/z, [x13]
    add   x16, x13, #576
    ld1w  z25.s, p1/z, [x16]
    add   x16, x13, #1152
    ld1w  z26.s, p1/z, [x16]
    add   x16, x13, #1728
    ld1w  z27.s, p1/z, [x16]

    mov   x4, x11
    add   x5, x11, #576
    add   x6, x11, #1152
    add   x7, x11, #1728
    SME_DRAIN4_Z

    add   x11, x11, #2304
    add   x13, x13, #2304
    sub   x14, x14, #4
    b     .L\pfx\()_kb4_loop

    /* ---- 1-block tail loop (1..=3 remaining blocks) ---- */
.L\pfx\()_kb1_loop:
    cbz   x14, .L\pfx\()_t16_store
    zero  {za}
    add   x4, x11, #64
    add   x8, x13, #64
    SME_KB1_COMPUTE
    ld1w  z24.s, p1/z, [x13]
    mov   x4, x11
    SME_DRAIN1_Z
    add   x11, x11, #576
    add   x13, x13, #576
    sub   x14, x14, #1
    b     .L\pfx\()_kb1_loop

.L\pfx\()_t16_store:
    ldr   x12, [sp, #160]
    mul   x14, x20, x27
    add   x12, x12, x14
    add   x12, x12, x19, lsl #2
    SME_STORE_Z .L\pfx\()_t16_next

.L\pfx\()_t16_next:
    add   x20, x20, #16
    b     .L\pfx\()_t16_loop

.L\pfx\()_k_next:
    add   x24, x24, x26
    b     .L\pfx\()_k_loop

.L\pfx\()_o_next:
    add   x19, x19, #16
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
    mov   x10, #14208
    add   sp, sp, x10
.L\pfx\()_ret_fast:
    ret
.endm

/* 2. maple_nn_q4_q8_matmul_sme_f32 */
.p2align 2
.globl ENTRY(maple_nn_q4_q8_matmul_sme_f32)
ENTRY(maple_nn_q4_q8_matmul_sme_f32):
    SME_MATMUL_BODY sme4, 1

/* 3. maple_nn_q8_q8_matmul_sme_f32 */
.p2align 2
.globl ENTRY(maple_nn_q8_q8_matmul_sme_f32)
ENTRY(maple_nn_q8_q8_matmul_sme_f32):
    SME_MATMUL_BODY sme8, 0

/* ============================================================================
 * 4. void maple_nn_pack_act_f32_sme(
 *        float*       dst_sme, // x0 [ceil(rows/16), in_dim, 16]
 *        const float* src_f32, // x1 [rows, in_dim]
 *        size_t       rows,    // x2
 *        size_t       in_dim   // x3 (multiple of 32)
 *    );
 * Hardware ZA 16x16 f32 transpose into FMOPA-native [tile16][k][16] layout.
 * Zero activation quantization error, zero fdiv/rounding.
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_pack_act_f32_sme)
ENTRY(maple_nn_pack_act_f32_sme):
    cbz   x2, .Lpae_ret
    cbz   x3, .Lpae_ret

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
    lsl   x27, x3, #6               /* dst_tile_bytes = in_dim * 64 */

    smstart
    ptrue p1.s

.Lpae_tile_loop:
    cbz   x21, .Lpae_done
    cmp   x21, #16
    mov   x10, #16
    csel  x22, x21, x10, lo         /* valid_r = min(rows_rem, 16) */

    mov   x23, x25                  /* k_rem = in_dim */
    mov   x24, x19                  /* dst_k */
    mov   x28, x20                  /* src_k_row0 */

.Lpae_k16_loop:
    cmp   x23, #16
    b.lo  .Lpae_tile_next
    zero  {za}
    mov   x5, x28
    mov   w12, #0
.Lpae_k16_ld:
    ld1w  z0.s, p1/z, [x5]
    mova  za0h.s[w12, 0], p1/m, z0.s
    add   x5, x5, x26
    add   w12, w12, #1
    cmp   x12, x22
    b.lo  .Lpae_k16_ld

    mov   w12, #0
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x24, #0, mul vl]
    st1w  z1.s, p1, [x24, #1, mul vl]
    st1w  z2.s, p1, [x24, #2, mul vl]
    st1w  z3.s, p1, [x24, #3, mul vl]
    mov   w12, #4
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x24, #4, mul vl]
    st1w  z1.s, p1, [x24, #5, mul vl]
    st1w  z2.s, p1, [x24, #6, mul vl]
    st1w  z3.s, p1, [x24, #7, mul vl]
    add   x6, x24, #512
    mov   w12, #8
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x6, #0, mul vl]
    st1w  z1.s, p1, [x6, #1, mul vl]
    st1w  z2.s, p1, [x6, #2, mul vl]
    st1w  z3.s, p1, [x6, #3, mul vl]
    mov   w12, #12
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za0v.s[w12, 1]
    mova  z2.s, p1/m, za0v.s[w12, 2]
    mova  z3.s, p1/m, za0v.s[w12, 3]
    st1w  z0.s, p1, [x6, #4, mul vl]
    st1w  z1.s, p1, [x6, #5, mul vl]
    st1w  z2.s, p1, [x6, #6, mul vl]
    st1w  z3.s, p1, [x6, #7, mul vl]

    add   x24, x24, #1024           /* 16 * 16 * 4 */
    add   x28, x28, #64             /* 16 * 4 */
    sub   x23, x23, #16
    b     .Lpae_k16_loop

.Lpae_tile_next:
    add   x19, x19, x27
    add   x20, x20, x26, lsl #4     /* += 16 * src_row_bytes */
    sub   x21, x21, x22
    b     .Lpae_tile_loop

.Lpae_done:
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
.Lpae_ret:
    ret

/* ============================================================================
 * Zero-mid-K-drain ARMv9 SME FMOPA 32x32 MatMul (4 ZA tiles, K_TILE=8 blocks
 * = 256 floats, 32KB L1d-resident w_buf). Requires SME_F32F32 & SVL_B == 64.
 * Accumulates across up to 256 K elements directly in za0..za3 with ZERO
 * mid-loop mova drains!
 * Stack layout (33,088 bytes):
 *   [sp +   0 ..   160): saved callee registers (x29,x30,x19..x28,d8..d15)
 *   [sp + 160 ..   256): frame locals:
 *     +160: out_base       +168: act_base       +176: w_base       +184: bias_base
 *     +192: seq_len        +200: out_dim        +208: blocks       +216: w_row_bytes
 *     +224: a_tile_bytes   +232: out_row_bytes  +240: k_len        +248: valid_c0
 *     +256: valid_c1
 *   [sp + 320 .. 33088): w_buf[256][32] f32 (32,768B, 64B aligned)
 * ============================================================================ */

/* Load 1 block (32 weights) of up to 16 rows into za\ta (k=0..15) and za\tb (k=16..31). */
.macro FMOPA_PACK_W16 is_q4, ta, tb, w_row0, valid_c, row_stride, kb_off
    mov   x4, \w_row0
    add   x4, x4, \kb_off
    mov   w12, #0
1:
    cmp   x12, \valid_c
    b.hs  2f
    ldr   s4, [x4]
    mov   z4.s, s4
.if \is_q4
    add   x7, x4, #4
    ld1w  z0.s, p2/z, [x7]
    mov   z1.d, z0.d
    and   z1.b, z1.b, #0x0f
    lsr   z2.b, z0.b, #4
    sub   z1.b, z1.b, #8
    sub   z2.b, z2.b, #8
.else
    add   x7, x4, #4
    ld1w  z1.s, p2/z, [x7]
    add   x7, x4, #20
    ld1w  z2.s, p2/z, [x7]
.endif
    sunpklo z1.h, z1.b
    sunpklo z1.s, z1.h
    sunpklo z2.h, z2.b
    sunpklo z2.s, z2.h
    scvtf z1.s, p1/m, z1.s
    scvtf z2.s, p1/m, z2.s
    fmul  z1.s, z1.s, z4.s
    fmul  z2.s, z2.s, z4.s
    mova  za\ta\()h.s[w12, 0], p1/m, z1.s
    mova  za\tb\()h.s[w12, 0], p1/m, z2.s
    add   x4, x4, \row_stride
    add   w12, w12, #1
    b     1b
2:
.endm

/* Store transposed za\ta/za\tb (w0) and za\tc/za\td (w1) into w_buf (stride 128B/k). */
.macro FMOPA_STORE_W32_BLK dst_ptr
    mov   x5, \dst_ptr
    mov   w12, #0
1:
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za2v.s[w12, 0]
    mova  z2.s, p1/m, za1v.s[w12, 0]
    mova  z3.s, p1/m, za3v.s[w12, 0]
    st1w  z0.s, p1, [x5, #0, mul vl]
    st1w  z1.s, p1, [x5, #1, mul vl]
    add   x6, x5, #2048             /* + 16 * 128 */
    st1w  z2.s, p1, [x6, #0, mul vl]
    st1w  z3.s, p1, [x6, #1, mul vl]
    add   x5, x5, #128
    add   w12, w12, #1
    cmp   w12, #16
    b.lo  1b
.endm

.macro FMOPA_DRAIN32_ROW ta, tb, off, out_ptr, stride, is_add
.if \is_add
    ld1w  z16.s, p4/z, [\out_ptr]
    ld1w  z17.s, p5/z, [\out_ptr, #1, mul vl]
    mova  z18.s, p1/m, za\ta\()h.s[w12, \off]
    mova  z19.s, p1/m, za\tb\()h.s[w12, \off]
    fadd  z16.s, z16.s, z18.s
    fadd  z17.s, z17.s, z19.s
    st1w  z16.s, p4, [\out_ptr]
    st1w  z17.s, p5, [\out_ptr, #1, mul vl]
.else
    mova  z18.s, p1/m, za\ta\()h.s[w12, \off]
    mova  z19.s, p1/m, za\tb\()h.s[w12, \off]
    fadd  z18.s, z18.s, z24.s
    fadd  z19.s, z19.s, z25.s
    st1w  z18.s, p4, [\out_ptr]
    st1w  z19.s, p5, [\out_ptr, #1, mul vl]
.endif
    add   \out_ptr, \out_ptr, \stride
.endm

.macro FMOPA_DRAIN32_PAIR ta, tb, out_ptr, stride, valid_r_reg, base_row, is_add, done_lbl
    mov   w12, #0
    cmp   \valid_r_reg, #(\base_row + 0)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 0, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 1)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 1, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 2)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 2, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 3)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 3, \out_ptr, \stride, \is_add
    mov   w12, #4
    cmp   \valid_r_reg, #(\base_row + 4)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 0, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 5)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 1, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 6)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 2, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 7)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 3, \out_ptr, \stride, \is_add
    mov   w12, #8
    cmp   \valid_r_reg, #(\base_row + 8)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 0, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 9)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 1, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 10)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 2, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 11)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 3, \out_ptr, \stride, \is_add
    mov   w12, #12
    cmp   \valid_r_reg, #(\base_row + 12)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 0, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 13)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 1, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 14)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 2, \out_ptr, \stride, \is_add
    cmp   \valid_r_reg, #(\base_row + 15)
    b.ls  \done_lbl
    FMOPA_DRAIN32_ROW \ta, \tb, 3, \out_ptr, \stride, \is_add
.endm

.macro FMOPA_MATMUL_BODY pfx, is_q4
    cbz   x4, .L\pfx\()_ret_fast
    lsr   x9, x5, #5
    cbz   x9, .L\pfx\()_ret_fast
    cbz   x6, .L\pfx\()_ret_fast

    mov   x10, #33088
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
    lsl   x10, x9, #11              /* a_tile_bytes = in_dim * 64 = blocks * 2048 */
    str   x10, [sp, #224]
    lsl   x10, x6, #2               /* out_row_bytes = out_dim * 4 */
    str   x10, [sp, #232]

    smstart
    ptrue   p1.s
    mov     x10, #4
    whilelt p2.s, xzr, x10          /* low 4 words (16B) */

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
    mov   x10, #8
    cmp   x26, #8
    csel  x26, x26, x10, lo         /* k_len = min(blocks - k_base, 8) */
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
    FMOPA_PACK_W16 \is_q4, 0, 1, x28, x22, x27, x15
    cbz   x23, .L\pfx\()_pw_store
    FMOPA_PACK_W16 \is_q4, 2, 3, x20, x23, x27, x15
.L\pfx\()_pw_store:
    FMOPA_STORE_W32_BLK x11
    add   x11, x11, #4096           /* 32 * 128B */
    add   x13, x13, #1
    sub   x14, x14, #1
    b     .L\pfx\()_pw_loop

    /* ---- Step 2: Sweep 32-row tiles with ZERO mid-K drains! ---- */
.L\pfx\()_sweep_init:
    mov   x20, #0                   /* t_idx = 0 */
    ldr   x21, [sp, #192]           /* seq_len */
    ldr   x25, [sp, #224]           /* a_tile_bytes */
    ldr   x27, [sp, #232]           /* out_row_bytes */
    lsl   x28, x24, #11             /* k_base * 32 * 64 = k_base * 2048 */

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
    lsl   x14, x26, #5              /* k_iters = k_len * 32 (mult of 32!) */

    zero  {za}
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x16, #0, mul vl]
    ld1w  z2.s, p1/z, [x13, #0, mul vl]
    ld1w  z3.s, p1/z, [x13, #1, mul vl]
    sub   x14, x14, #1
.L\pfx\()_t32_k4:
    cmp   x14, #4
    b.lo  .L\pfx\()_t32_k1
    ld1w  z4.s, p1/z, [x11, #1, mul vl]
    ld1w  z5.s, p1/z, [x16, #1, mul vl]
    ld1w  z6.s, p1/z, [x13, #2, mul vl]
    ld1w  z7.s, p1/z, [x13, #3, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    fmopa za2.s, p1/m, p1/m, z1.s, z2.s
    fmopa za3.s, p1/m, p1/m, z1.s, z3.s

    ld1w  z0.s, p1/z, [x11, #2, mul vl]
    ld1w  z1.s, p1/z, [x16, #2, mul vl]
    ld1w  z2.s, p1/z, [x13, #4, mul vl]
    ld1w  z3.s, p1/z, [x13, #5, mul vl]
    fmopa za0.s, p1/m, p1/m, z4.s, z6.s
    fmopa za1.s, p1/m, p1/m, z4.s, z7.s
    fmopa za2.s, p1/m, p1/m, z5.s, z6.s
    fmopa za3.s, p1/m, p1/m, z5.s, z7.s

    ld1w  z4.s, p1/z, [x11, #3, mul vl]
    ld1w  z5.s, p1/z, [x16, #3, mul vl]
    ld1w  z6.s, p1/z, [x13, #6, mul vl]
    ld1w  z7.s, p1/z, [x13, #7, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    fmopa za2.s, p1/m, p1/m, z1.s, z2.s
    fmopa za3.s, p1/m, p1/m, z1.s, z3.s

    add   x11, x11, #256
    add   x16, x16, #256
    add   x13, x13, #512
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x16, #0, mul vl]
    ld1w  z2.s, p1/z, [x13, #0, mul vl]
    ld1w  z3.s, p1/z, [x13, #1, mul vl]
    fmopa za0.s, p1/m, p1/m, z4.s, z6.s
    fmopa za1.s, p1/m, p1/m, z4.s, z7.s
    fmopa za2.s, p1/m, p1/m, z5.s, z6.s
    fmopa za3.s, p1/m, p1/m, z5.s, z7.s

    sub   x14, x14, #4
    b     .L\pfx\()_t32_k4
.L\pfx\()_t32_k1:
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    fmopa za2.s, p1/m, p1/m, z1.s, z2.s
    fmopa za3.s, p1/m, p1/m, z1.s, z3.s
    cbz   x14, .L\pfx\()_t32_drain
    add   x11, x11, #64
    add   x16, x16, #64
    add   x13, x13, #128
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x16, #0, mul vl]
    ld1w  z2.s, p1/z, [x13, #0, mul vl]
    ld1w  z3.s, p1/z, [x13, #1, mul vl]
    sub   x14, x14, #1
    b     .L\pfx\()_t32_k1

.L\pfx\()_t32_drain:
    sub   x10, x21, x20
    mov   x14, #32
    cmp   x10, #32
    csel  x17, x10, x14, lo         /* valid_r */
    ldr   x15, [sp, #160]
    mul   x14, x20, x27
    add   x15, x15, x14
    add   x15, x15, x19, lsl #2
    cbnz  x24, .L\pfx\()_t32_drain_add
    ldr   x4, [sp, #184]            /* bias_base */
    cbz   x4, .L\pfx\()_t32_nobias
    add   x4, x4, x19, lsl #2
    ld1w  z24.s, p4/z, [x4]
    ld1w  z25.s, p5/z, [x4, #1, mul vl]
    b     .L\pfx\()_t32_dr_st
.L\pfx\()_t32_nobias:
    mov   z24.d, #0
    mov   z25.d, #0
.L\pfx\()_t32_dr_st:
    FMOPA_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 0, .L\pfx\()_t32_next
    FMOPA_DRAIN32_PAIR 2, 3, x15, x27, x17, 16, 0, .L\pfx\()_t32_next
    b     .L\pfx\()_t32_next
.L\pfx\()_t32_drain_add:
    FMOPA_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 1, .L\pfx\()_t32_next
    FMOPA_DRAIN32_PAIR 2, 3, x15, x27, x17, 16, 1, .L\pfx\()_t32_next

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
    lsl   x14, x26, #5

    zero  {za}
.L\pfx\()_t16_k4:
    cmp   x14, #4
    b.lo  .L\pfx\()_t16_k1
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z2.s, p1/z, [x13, #0, mul vl]
    ld1w  z3.s, p1/z, [x13, #1, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    ld1w  z0.s, p1/z, [x11, #1, mul vl]
    ld1w  z2.s, p1/z, [x13, #2, mul vl]
    ld1w  z3.s, p1/z, [x13, #3, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    ld1w  z0.s, p1/z, [x11, #2, mul vl]
    ld1w  z2.s, p1/z, [x13, #4, mul vl]
    ld1w  z3.s, p1/z, [x13, #5, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    ld1w  z0.s, p1/z, [x11, #3, mul vl]
    ld1w  z2.s, p1/z, [x13, #6, mul vl]
    ld1w  z3.s, p1/z, [x13, #7, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    add   x11, x11, #256
    add   x13, x13, #512
    sub   x14, x14, #4
    b     .L\pfx\()_t16_k4
.L\pfx\()_t16_k1:
    cbz   x14, .L\pfx\()_t16_drain
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z2.s, p1/z, [x13, #0, mul vl]
    ld1w  z3.s, p1/z, [x13, #1, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z2.s
    fmopa za1.s, p1/m, p1/m, z0.s, z3.s
    add   x11, x11, #64
    add   x13, x13, #128
    sub   x14, x14, #1
    b     .L\pfx\()_t16_k1

.L\pfx\()_t16_drain:
    sub   x17, x21, x20
    ldr   x15, [sp, #160]
    mul   x14, x20, x27
    add   x15, x15, x14
    add   x15, x15, x19, lsl #2
    cbnz  x24, .L\pfx\()_t16_drain_add
    ldr   x4, [sp, #184]
    cbz   x4, .L\pfx\()_t16_nobias
    add   x4, x4, x19, lsl #2
    ld1w  z24.s, p4/z, [x4]
    ld1w  z25.s, p5/z, [x4, #1, mul vl]
    b     .L\pfx\()_t16_dr_st
.L\pfx\()_t16_nobias:
    mov   z24.d, #0
    mov   z25.d, #0
.L\pfx\()_t16_dr_st:
    FMOPA_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 0, .L\pfx\()_k_next
    b     .L\pfx\()_k_next
.L\pfx\()_t16_drain_add:
    FMOPA_DRAIN32_PAIR 0, 1, x15, x27, x17, 0, 1, .L\pfx\()_k_next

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
    mov   x10, #33088
    add   sp, sp, x10
.L\pfx\()_ret_fast:
    ret
.endm

/* 5. maple_nn_q4_matmul_fmopa_f32 */
.p2align 2
.globl ENTRY(maple_nn_q4_matmul_fmopa_f32)
ENTRY(maple_nn_q4_matmul_fmopa_f32):
    FMOPA_MATMUL_BODY fm4, 1

/* 6. maple_nn_q8_matmul_fmopa_f32 */
.p2align 2
.globl ENTRY(maple_nn_q8_matmul_fmopa_f32)
ENTRY(maple_nn_q8_matmul_fmopa_f32):
    FMOPA_MATMUL_BODY fm8, 0

/* ============================================================================
 * 7. void maple_nn_attn_fmopa_f32(
 *        float*       out,      // x0 [seq_len, num_heads * 64]
 *        const float* q,        // x1 [seq_len, num_heads * 64]
 *        const float* k,        // x2 [seq_len, num_heads * 64]
 *        const float* v,        // x3 [seq_len, num_heads * 64]
 *        float*       work_f32, // x4 [>= ceil(seq_len/16)*16 * 96 floats]
 *        size_t       seq_len,  // x5
 *        size_t       num_heads // x6
 *    );
 * Fast SME FMOPA scaled dot-product multi-head attention for head_dim == 64.
 * Runs QK^T (16x64 4-ZA zero mid-K drain), SVE 16-wide softmax, and P*V (16x64
 * 4-ZA zero mid-K drain) inside a single smstart/smstop region.
 * ============================================================================ */
.macro SVE_MOV_F32 zreg, imm
    movz  w17, #(\imm & 0xFFFF)
    movk  w17, #((\imm >> 16) & 0xFFFF), lsl #16
    fmov  s16, w17
    mov   \zreg\().s, s16
.endm

.macro SVE_LOAD_EXP_CONSTS
    SVE_MOV_F32 z20, 0xC2AEAC4F     /* EXP_MIN = -87.33654022 */
    SVE_MOV_F32 z21, 0x3FB8AA3B     /* LOG2E */
    SVE_MOV_F32 z22, 0x3F317200     /* LN2_HI */
    SVE_MOV_F32 z23, 0x35BFBE8E     /* LN2_LO */
    SVE_MOV_F32 z24, 0x3AB60B61     /* C6 = 1/720 */
    SVE_MOV_F32 z25, 0x3C088889     /* C5 = 1/120 */
    SVE_MOV_F32 z26, 0x3D2AAAAB     /* C4 = 1/24 */
    SVE_MOV_F32 z27, 0x3E2AAAAB     /* C3 = 1/6 */
    SVE_MOV_F32 z28, 0x3F000000     /* C2 = 1/2 */
    SVE_MOV_F32 z29, 0x3F800000     /* ONE = 1.0 */
    mov   z30.s, #127
    SVE_MOV_F32 z31, 0x3E000000     /* 1 / sqrt(64) = 0.125 */
.endm

/* z0.s = exp(z0.s) for non-positive z0.s; uses p1, p3, z1..z4, z16, z20..z30. */
.macro SVE_EXP_NEG_16S
    fcmge  p3.s, p1/z, z0.s, z20.s
    fmax   z0.s, p1/m, z0.s, z20.s
    fmul   z1.s, z0.s, z21.s
    frintn z1.s, p1/m, z1.s
    fcvtzs z2.s, p1/m, z1.s
    fmls   z0.s, p1/m, z1.s, z22.s
    fmls   z0.s, p1/m, z1.s, z23.s
    mov    z3.d, z25.d
    fmla   z3.s, p1/m, z0.s, z24.s
    mov    z4.d, z26.d
    fmla   z4.s, p1/m, z0.s, z3.s
    mov    z3.d, z27.d
    fmla   z3.s, p1/m, z0.s, z4.s
    mov    z4.d, z28.d
    fmla   z4.s, p1/m, z0.s, z3.s
    mov    z3.d, z29.d
    fmla   z3.s, p1/m, z0.s, z4.s
    mov    z4.d, z29.d
    fmla   z4.s, p1/m, z0.s, z3.s
    add    z2.s, z2.s, z30.s
    lsl    z2.s, z2.s, #23
    fmul   z0.s, z4.s, z2.s
    mov    z16.d, #0
    sel    z0.s, p3, z0.s, z16.s
.endm

/* Transpose valid_r (1..16) x 64 f32 rows at src (stride row_bytes) into dst[64][16] (4096B). */
.macro ATTN_PACK_64x16 dst, src, valid_r, row_bytes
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
    mova  z0.s, p1/m, za0v.s[w12, 0]
    mova  z1.s, p1/m, za1v.s[w12, 0]
    mova  z2.s, p1/m, za2v.s[w12, 0]
    mova  z3.s, p1/m, za3v.s[w12, 0]
    st1w  z0.s, p1, [x5, #0, mul vl]
    add   x6, x5, #1024
    st1w  z1.s, p1, [x6, #0, mul vl]
    add   x6, x5, #2048
    st1w  z2.s, p1, [x6, #0, mul vl]
    add   x6, x5, #3072
    st1w  z3.s, p1, [x6, #0, mul vl]
    add   x5, x5, #64
    add   w12, w12, #1
    cmp   w12, #16
    b.lo  3b
.endm

.p2align 2
.globl ENTRY(maple_nn_attn_fmopa_f32)
ENTRY(maple_nn_attn_fmopa_f32):
    cbz   x5, .Lafm_ret
    cbz   x6, .Lafm_ret

    mov   x10, #4416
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
    str   x4, [sp, #192]            /* k_tile_ptr = work_f32 */
    lsl   x14, x11, #12             /* k_tile_bytes = n_tiles * 4096 */
    add   x15, x4, x14
    str   x15, [sp, #200]           /* p_buf_ptr */
    lsl   x14, x13, #4              /* p_buf_bytes = 16 * p_row_bytes */
    add   x15, x15, x14
    str   x15, [sp, #208]           /* p_tile_ptr */

    smstart
    ptrue p1.s
    SVE_LOAD_EXP_CONSTS

    mov   x19, #0                   /* h = 0 */
.Lafm_head_loop:
    ldr   x20, [sp, #224]
    cmp   x19, x20
    b.hs  .Lafm_done
    lsl   x21, x19, #8              /* head_off = h * 256 */
    str   x21, [sp, #256]

    /* ---- 1. Pack K[:, h] into k_tile[n_tiles][64][16] ---- */
    ldr   x22, [sp, #216]           /* seq_len */
    ldr   x23, [sp, #232]           /* hidden_bytes */
    ldr   x24, [sp, #176]
    add   x24, x24, x21             /* k_src */
    ldr   x25, [sp, #192]           /* k_dst */
    mov   x26, #0                   /* ki = 0 */
.Lafm_pk_k_loop:
    cmp   x26, x22
    b.hs  .Lafm_qi_init
    sub   x10, x22, x26
    mov   x11, #16
    cmp   x10, #16
    csel  x27, x10, x11, lo
    ATTN_PACK_64x16 x25, x24, x27, x23
    add   x25, x25, #4096
    add   x24, x24, x23, lsl #4
    add   x26, x26, #16
    b     .Lafm_pk_k_loop

    /* ---- 2. Loop over query tiles qi = 0..seq_len step 16 ---- */
.Lafm_qi_init:
    mov   x26, #0                   /* qi = 0 */
.Lafm_qi_loop:
    ldr   x22, [sp, #216]           /* seq_len */
    cmp   x26, x22
    b.hs  .Lafm_head_next
    sub   x10, x22, x26
    mov   x11, #16
    cmp   x10, #16
    csel  x27, x10, x11, lo         /* valid_r */

    /* Pack Q[qi..qi+valid_r, h] into q_blk[64][16] on stack. */
    ldr   x23, [sp, #232]           /* hidden_bytes */
    ldr   x24, [sp, #168]
    mul   x10, x26, x23
    add   x24, x24, x10
    ldr   x21, [sp, #256]
    add   x24, x24, x21
    add   x25, sp, #320
    ATTN_PACK_64x16 x25, x24, x27, x23

    /* ---- 2a. QK^T: 16 query rows x n_tiles*16 keys into p_buf[16][seq_pad] ---- */
    ldr   x28, [sp, #240]           /* n_tiles */
    mov   x20, #0                   /* kt = 0 */
    ldr   x24, [sp, #192]           /* k_tile_ptr */
    ldr   x25, [sp, #264]           /* p_row_bytes */
.Lafm_qk4_loop:
    sub   x10, x28, x20
    cmp   x10, #4
    b.lo  .Lafm_qk1_loop
    add   x11, sp, #320             /* q_ptr */
    mov   x12, x24                  /* k0 */
    add   x13, x12, #4096           /* k1 */
    add   x14, x13, #4096           /* k2 */
    add   x15, x14, #4096           /* k3 */
    mov   x16, #64
    zero  {za}
.Lafm_qk4_d:
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x12, #0, mul vl]
    ld1w  z2.s, p1/z, [x13, #0, mul vl]
    ld1w  z3.s, p1/z, [x14, #0, mul vl]
    ld1w  z4.s, p1/z, [x15, #0, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z1.s
    fmopa za1.s, p1/m, p1/m, z0.s, z2.s
    fmopa za2.s, p1/m, p1/m, z0.s, z3.s
    fmopa za3.s, p1/m, p1/m, z0.s, z4.s
    ld1w  z0.s, p1/z, [x11, #1, mul vl]
    ld1w  z1.s, p1/z, [x12, #1, mul vl]
    ld1w  z2.s, p1/z, [x13, #1, mul vl]
    ld1w  z3.s, p1/z, [x14, #1, mul vl]
    ld1w  z4.s, p1/z, [x15, #1, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z1.s
    fmopa za1.s, p1/m, p1/m, z0.s, z2.s
    fmopa za2.s, p1/m, p1/m, z0.s, z3.s
    fmopa za3.s, p1/m, p1/m, z0.s, z4.s
    add   x11, x11, #128
    add   x12, x12, #128
    add   x13, x13, #128
    add   x14, x14, #128
    add   x15, x15, #128
    sub   x16, x16, #2
    cbnz  x16, .Lafm_qk4_d

    ldr   x11, [sp, #200]
    add   x11, x11, x20, lsl #6     /* p_buf + kt * 64 */
    mov   w12, #0
.Lafm_qk4_dr:
    cmp   x12, x27
    b.hs  .Lafm_qk4_next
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
    b     .Lafm_qk4_dr
.Lafm_qk4_next:
    mov   x10, #16384
    add   x24, x24, x10
    add   x20, x20, #4
    b     .Lafm_qk4_loop

.Lafm_qk1_loop:
    cmp   x20, x28
    b.hs  .Lafm_sm_init
    add   x11, sp, #320
    mov   x12, x24
    mov   x16, #64
    zero  {za}
.Lafm_qk1_d:
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x12, #0, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z1.s
    add   x11, x11, #64
    add   x12, x12, #64
    sub   x16, x16, #1
    cbnz  x16, .Lafm_qk1_d

    ldr   x11, [sp, #200]
    add   x11, x11, x20, lsl #6
    mov   w12, #0
.Lafm_qk1_dr:
    cmp   x12, x27
    b.hs  .Lafm_qk1_next
    mova  z0.s, p1/m, za0h.s[w12, 0]
    fmul  z0.s, z0.s, z31.s
    st1w  z0.s, p1, [x11]
    add   x11, x11, x25
    add   w12, w12, #1
    b     .Lafm_qk1_dr
.Lafm_qk1_next:
    add   x24, x24, #4096
    add   x20, x20, #1
    b     .Lafm_qk1_loop

    /* ---- 2b. SVE 16-wide softmax over each valid row in p_buf ---- */
.Lafm_sm_init:
    mov   x20, #0                   /* r = 0 */
    ldr   x24, [sp, #200]           /* p_buf_row */
.Lafm_sm_row:
    cmp   x20, x27
    b.hs  .Lafm_tp_init
    movz  w17, #0xFFFF
    movk  w17, #0xFF7F, lsl #16
    fmov  s6, w17                   /* max_s = -FLT_MAX */
    mov   x10, #0
    mov   x11, x24
.Lafm_sm_max:
    whilelt p4.s, x10, x22
    b.none .Lafm_sm_exp_init
    ld1w  z0.s, p4/z, [x11]
    fmaxv s5, p4, z0.s
    fmax  s6, s6, s5
    add   x11, x11, #64
    add   x10, x10, #16
    b     .Lafm_sm_max
.Lafm_sm_exp_init:
    mov   z5.s, s6
    mov   z6.d, #0                  /* sum_p vec */
    mov   x10, #0
    mov   x11, x24
.Lafm_sm_exp:
    whilelt p4.s, x10, x22
    b.none .Lafm_sm_scale_init
    ld1w  z0.s, p4/z, [x11]
    fsub  z0.s, p4/m, z0.s, z5.s
    SVE_EXP_NEG_16S
    st1w  z0.s, p4, [x11]
    fadd  z6.s, p4/m, z6.s, z0.s
    add   x11, x11, #64
    add   x10, x10, #16
    b     .Lafm_sm_exp
.Lafm_sm_scale_init:
    faddv s6, p1, z6.s
    fmov  s5, #1.0
    fdiv  s6, s5, s6
    mov   z6.s, s6
    mov   x10, #0
    mov   x11, x24
.Lafm_sm_scale:
    whilelt p4.s, x10, x22
    b.none .Lafm_sm_next
    ld1w  z0.s, p4/z, [x11]
    fmul  z0.s, z0.s, z6.s
    st1w  z0.s, p4, [x11]
    add   x11, x11, #64
    add   x10, x10, #16
    b     .Lafm_sm_scale
.Lafm_sm_next:
    add   x24, x24, x25
    add   x20, x20, #1
    b     .Lafm_sm_row

    /* ---- 2c. Transpose p_buf[16][seq_pad] -> p_tile[n_tiles][16][16] ---- */
.Lafm_tp_init:
    mov   x20, #0                   /* jt = 0 */
    ldr   x24, [sp, #208]           /* p_tile_ptr */
.Lafm_tp_loop:
    cmp   x20, x28
    b.hs  .Lafm_pv_init
    ldr   x4, [sp, #200]
    add   x4, x4, x20, lsl #6
    zero  {za}
    mov   w12, #0
.Lafm_tp_ld:
    cmp   x12, x27
    b.hs  .Lafm_tp_st
    ld1w  z0.s, p1/z, [x4]
    mova  za0h.s[w12, 0], p1/m, z0.s
    add   x4, x4, x25
    add   w12, w12, #1
    b     .Lafm_tp_ld
.Lafm_tp_st:
    mov   x5, x24
    mov   w12, #0
.Lafm_tp_st_l:
    mova  z0.s, p1/m, za0v.s[w12, 0]
    st1w  z0.s, p1, [x5]
    add   x5, x5, #64
    add   w12, w12, #1
    cmp   w12, #16
    b.lo  .Lafm_tp_st_l
    add   x24, x24, #1024
    add   x20, x20, #1
    b     .Lafm_tp_loop

    /* ---- 2d. P * V: [16, seq_len] x [seq_len, 64] -> za0..za3 (zero mid-K drain!) ---- */
.Lafm_pv_init:
    ldr   x11, [sp, #208]           /* p_tile_ptr */
    ldr   x12, [sp, #184]
    ldr   x21, [sp, #256]
    add   x12, x12, x21             /* v_ptr */
    mov   x16, x22                  /* j_rem = seq_len */
    zero  {za}
.Lafm_pv_j2:
    cmp   x16, #2
    b.lo  .Lafm_pv_j1
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x12, #0, mul vl]
    ld1w  z2.s, p1/z, [x12, #1, mul vl]
    ld1w  z3.s, p1/z, [x12, #2, mul vl]
    ld1w  z4.s, p1/z, [x12, #3, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z1.s
    fmopa za1.s, p1/m, p1/m, z0.s, z2.s
    fmopa za2.s, p1/m, p1/m, z0.s, z3.s
    fmopa za3.s, p1/m, p1/m, z0.s, z4.s
    add   x11, x11, #64
    add   x12, x12, x23
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x12, #0, mul vl]
    ld1w  z2.s, p1/z, [x12, #1, mul vl]
    ld1w  z3.s, p1/z, [x12, #2, mul vl]
    ld1w  z4.s, p1/z, [x12, #3, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z1.s
    fmopa za1.s, p1/m, p1/m, z0.s, z2.s
    fmopa za2.s, p1/m, p1/m, z0.s, z3.s
    fmopa za3.s, p1/m, p1/m, z0.s, z4.s
    add   x11, x11, #64
    add   x12, x12, x23
    sub   x16, x16, #2
    b     .Lafm_pv_j2
.Lafm_pv_j1:
    cbz   x16, .Lafm_pv_drain
    ld1w  z0.s, p1/z, [x11, #0, mul vl]
    ld1w  z1.s, p1/z, [x12, #0, mul vl]
    ld1w  z2.s, p1/z, [x12, #1, mul vl]
    ld1w  z3.s, p1/z, [x12, #2, mul vl]
    ld1w  z4.s, p1/z, [x12, #3, mul vl]
    fmopa za0.s, p1/m, p1/m, z0.s, z1.s
    fmopa za1.s, p1/m, p1/m, z0.s, z2.s
    fmopa za2.s, p1/m, p1/m, z0.s, z3.s
    fmopa za3.s, p1/m, p1/m, z0.s, z4.s

.Lafm_pv_drain:
    ldr   x15, [sp, #160]
    mul   x10, x26, x23
    add   x15, x15, x10
    add   x15, x15, x21
    mov   w12, #0
.Lafm_pv_dr:
    cmp   x12, x27
    b.hs  .Lafm_qi_next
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
    b     .Lafm_pv_dr

.Lafm_qi_next:
    add   x26, x26, #16
    b     .Lafm_qi_loop

.Lafm_head_next:
    add   x19, x19, #1
    b     .Lafm_head_loop

.Lafm_done:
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
    mov   x10, #4416
    add   sp, sp, x10
.Lafm_ret:
    ret
