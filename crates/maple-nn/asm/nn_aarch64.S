/* Maple hand-written AArch64 NEON assembly inference runtime (macOS Mach-O & Linux ELF).
 * Baseline ARMv8.0-A + NEON core, with optional ARMv8.2-A SDOT and ARMv8.6-A I8MM SMMLA
 * fast paths (runtime-dispatched on Apple Silicon via hw.optional.arm.FEAT_I8MM).
 * Zero heap allocations, zero libc calls, exact IEEE-754 parity with nn_x86_64.S. */

#ifdef __APPLE__
#define ENTRY(name) _##name
#else
#define ENTRY(name) name
#endif

/* Helper: load an f32 immediate bit pattern into a scalar s-register and optionally
 * duplicate it across a 4s NEON vector register. Clobbers w17. */
.macro MOV_F32 sreg, imm
    movz w17, #(\imm & 0xFFFF)
    movk w17, #((\imm >> 16) & 0xFFFF), lsl #16
    fmov \sreg, w17
.endm

.macro DUP_F32 vreg, imm
    movz w17, #(\imm & 0xFFFF)
    movk w17, #((\imm >> 16) & 0xFFFF), lsl #16
    dup \vreg\().4s, w17
.endm

/* Helper: vectorized exp(t) for t <= 0 in v0.4s -> result in v0.4s.
 * Clobbers v1..v4, v16. Expects constants in:
 *   v20 = EXP_MIN (-87.33654)
 *   v21 = LOG2E   (1.44269502)
 *   v22 = LN2_HI  (0.69314575)
 *   v23 = LN2_LO  (1.4286068e-6)
 *   v24 = C6 (1/720), v25 = C5 (1/120), v26 = C4 (1/24), v27 = C3 (1/6)
 *   v28 = C2 (1/2),   v29 = ONE (1.0)
 *   v30 = 127 (i32)
 * For t < EXP_MIN, returns 0.0 exact. */
.macro EXP_NEG_4S
    /* mask = (t >= EXP_MIN) */
    fcmge v16.4s, v0.4s, v20.4s
    /* clamp t = max(t, EXP_MIN) */
    fmax  v0.4s, v0.4s, v20.4s
    /* k = round_nearest_even(t * LOG2E) */
    fmul  v1.4s, v0.4s, v21.4s
    fcvtns v2.4s, v1.4s             /* int32 k in [-126, 0] */
    scvtf v1.4s, v2.4s              /* float k */
    /* r = (t - k * LN2_HI) - k * LN2_LO */
    fmls  v0.4s, v1.4s, v22.4s
    fmls  v0.4s, v1.4s, v23.4s
    /* Horner: p = 1 + r*(1 + r*(c2 + r*(c3 + r*(c4 + r*(c5 + r*c6))))) */
    mov   v3.16b, v25.16b
    fmla  v3.4s, v0.4s, v24.4s      /* c5 + r*c6 */
    mov   v4.16b, v26.16b
    fmla  v4.4s, v0.4s, v3.4s       /* c4 + r*(...) */
    mov   v3.16b, v27.16b
    fmla  v3.4s, v0.4s, v4.4s       /* c3 + r*(...) */
    mov   v4.16b, v28.16b
    fmla  v4.4s, v0.4s, v3.4s       /* c2 + r*(...) */
    mov   v3.16b, v29.16b
    fmla  v3.4s, v0.4s, v4.4s       /* 1 + r*(...) */
    mov   v4.16b, v29.16b
    fmla  v4.4s, v0.4s, v3.4s       /* 1 + r*(...) */
    /* scale = reinterpret_f32((k + 127) << 23) */
    add   v2.4s, v2.4s, v30.4s
    shl   v2.4s, v2.4s, #23
    fmul  v0.4s, v4.4s, v2.4s
    /* zero lanes where original t < EXP_MIN */
    and   v0.16b, v0.16b, v16.16b
.endm

/* Load shared expf constants into v20..v30 (clobbers w17). */
.macro LOAD_EXP_CONSTS
    DUP_F32 v20, 0xC2AEAC4F         /* EXP_MIN = -87.33654022 */
    DUP_F32 v21, 0x3FB8AA3B         /* LOG2E */
    DUP_F32 v22, 0x3F317200         /* LN2_HI */
    DUP_F32 v23, 0x35BFBE8E         /* LN2_LO */
    DUP_F32 v24, 0x3AB60B61         /* C6 = 1/720 */
    DUP_F32 v25, 0x3C088889         /* C5 = 1/120 */
    DUP_F32 v26, 0x3D2AAAAB         /* C4 = 1/24 */
    DUP_F32 v27, 0x3E2AAAAB         /* C3 = 1/6 */
    DUP_F32 v28, 0x3F000000         /* C2 = 1/2 */
    DUP_F32 v29, 0x3F800000         /* ONE = 1.0 */
    movi    v30.4s, #127
.endm

.text

/* ============================================================================
 * 1. void maple_nn_embed_lookup_q8(
 *        float*          out_f32,    // x0
 *        const uint8_t*  word_q8,    // x1
 *        const float*    pos_f32,    // x2
 *        const float*    type0_f32,  // x3
 *        const uint32_t* token_ids,  // x4
 *        size_t          seq_len,    // x5
 *        size_t          hidden,     // x6 (multiple of 32)
 *        uint32_t        pad_idx     // w7
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_embed_lookup_q8)
ENTRY(maple_nn_embed_lookup_q8):
    cbz  x5, .Lemb_done
    cbz  x6, .Lemb_done
    lsr  x9, x6, #5                 /* blocks_per_row = hidden / 32 */
    lsl  x10, x9, #5                /* blocks * 32 */
    add  x10, x10, x9, lsl #2       /* row_bytes = blocks * 36 */
    lsl  x11, x6, #2                /* hidden_bytes = hidden * 4 */
    add  w12, w7, #1                /* pos_id = pad_idx + 1 */
    uxtw x12, w12
    mul  x12, x12, x11              /* pos_byte_off */
    add  x12, x2, x12               /* pos_row = pos_f32 + pos_id * hidden */

.Lemb_tok_loop:
    ldr  w13, [x4], #4              /* tid = token_ids[t] */
    uxtw x13, w13
    mul  x13, x13, x10              /* tid * row_bytes */
    add  x13, x1, x13               /* w_ptr */
    mov  x14, x3                    /* type_ptr = type0_f32 */
    mov  x15, x12                   /* pos_ptr = pos_row */
    mov  x16, x9                    /* b_cnt = blocks_per_row */

.Lemb_blk_loop:
    ldr  s0, [x13], #4              /* scale */
    ld1  {v1.16b, v2.16b}, [x13], #32

    /* Chunk 0: bytes 0..7 */
    sshll  v3.8h, v1.8b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    /* Chunk 1: bytes 8..15 */
    sshll2 v3.8h, v1.16b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    /* Chunk 2: bytes 16..23 */
    sshll  v3.8h, v2.8b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    /* Chunk 3: bytes 24..31 */
    sshll2 v3.8h, v2.16b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    subs x16, x16, #1
    b.ne .Lemb_blk_loop

    add  x12, x12, x11              /* pos_row += hidden */
    subs x5, x5, #1
    b.ne .Lemb_tok_loop
.Lemb_done:
    ret

/* ============================================================================
 * 2. void maple_nn_layernorm_f32(
 *        float*       dst,    // x0 (may alias src)
 *        const float* src,    // x1
 *        const float* gamma,  // x2
 *        const float* beta,   // x3
 *        size_t       rows,   // x4
 *        size_t       dim,    // x5
 *        float        eps     // s0
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_layernorm_f32)
ENTRY(maple_nn_layernorm_f32):
    cbz  x4, .Lln_done
    cbz  x5, .Lln_done
    ucvtf s7, x5                    /* f32(dim) */
    fmov  s6, #1.0
    fdiv  s6, s6, s7                /* inv_dim = 1.0 / dim */
    mov   v16.s[0], v0.s[0]         /* save eps in s16 */

.Lln_row_loop:
    /* Pass 1: mean = sum(src[0..dim]) / dim */
    movi v1.4s, #0
    mov  x9, x1
    mov  x10, x5
.Lln_sum_vec:
    cmp  x10, #4
    b.lo .Lln_sum_tail
    ld1  {v2.4s}, [x9], #16
    fadd v1.4s, v1.4s, v2.4s
    sub  x10, x10, #4
    b    .Lln_sum_vec
.Lln_sum_tail:
    faddp v1.4s, v1.4s, v1.4s
    faddp s1, v1.2s
.Lln_sum_scalar:
    cbz  x10, .Lln_mean_ready
    ldr  s2, [x9], #4
    fadd s1, s1, s2
    sub  x10, x10, #1
    b    .Lln_sum_scalar
.Lln_mean_ready:
    fmul s1, s1, s6                 /* mean */
    dup  v3.4s, v1.s[0]             /* vec mean */

    /* Pass 2: var = sum((src[i] - mean)^2) / dim */
    movi v4.4s, #0
    mov  x9, x1
    mov  x10, x5
.Lln_var_vec:
    cmp  x10, #4
    b.lo .Lln_var_tail
    ld1  {v2.4s}, [x9], #16
    fsub v2.4s, v2.4s, v3.4s
    fmla v4.4s, v2.4s, v2.4s
    sub  x10, x10, #4
    b    .Lln_var_vec
.Lln_var_tail:
    faddp v4.4s, v4.4s, v4.4s
    faddp s4, v4.2s
.Lln_var_scalar:
    cbz  x10, .Lln_invstd_ready
    ldr  s2, [x9], #4
    fsub s2, s2, s1
    fmadd s4, s2, s2, s4
    sub  x10, x10, #1
    b    .Lln_var_scalar
.Lln_invstd_ready:
    fmul  s4, s4, s6                /* var */
    fadd  s4, s4, s16               /* var + eps */
    fsqrt s4, s4
    fmov  s5, #1.0
    fdiv  s4, s5, s4                /* inv_std */
    dup   v5.4s, v4.s[0]            /* vec inv_std */

    /* Pass 3: dst[i] = (src[i] - mean) * inv_std * gamma[i] + beta[i] */
    mov  x9, x1
    mov  x11, x0
    mov  x12, x2
    mov  x13, x3
    mov  x10, x5
.Lln_out_vec:
    cmp  x10, #4
    b.lo .Lln_out_tail
    ld1  {v2.4s}, [x9], #16
    ld1  {v17.4s}, [x12], #16
    ld1  {v18.4s}, [x13], #16
    fsub v2.4s, v2.4s, v3.4s
    fmul v2.4s, v2.4s, v5.4s
    fmla v18.4s, v2.4s, v17.4s
    st1  {v18.4s}, [x11], #16
    sub  x10, x10, #4
    b    .Lln_out_vec
.Lln_out_tail:
    cbz  x10, .Lln_next_row
    ldr  s2, [x9], #4
    ldr  s17, [x12], #4
    ldr  s18, [x13], #4
    fsub s2, s2, s1
    fmul s2, s2, s4
    fmadd s18, s2, s17, s18
    str  s18, [x11], #4
    sub  x10, x10, #1
    b    .Lln_out_tail

.Lln_next_row:
    mov  x1, x9
    mov  x0, x11
    subs x4, x4, #1
    b.ne .Lln_row_loop
.Lln_done:
    ret

/* ============================================================================
 * 2b. void maple_nn_add_layernorm_f32(
 *         float*       dst,      // x0 (x, updated in place: LN(x + residual))
 *         const float* residual, // x1 (proj, read-only)
 *         const float* gamma,    // x2
 *         const float* beta,     // x3
 *         size_t       rows,     // x4
 *         size_t       dim,      // x5
 *         float        eps       // s0
 *     );
 * Fuses residual add into LayerNorm pass 1 (16-float unrolled loops,
 * 2-pass mean/variance for exact numerical stability, caller-saved regs only).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_add_layernorm_f32)
ENTRY(maple_nn_add_layernorm_f32):
    cbz  x4, .Laln_done
    cbz  x5, .Laln_done
    ucvtf s7, x5                    /* f32(dim) */
    fmov  s6, #1.0
    fdiv  s6, s6, s7                /* inv_dim = 1.0 / dim */
    mov   v16.s[0], v0.s[0]         /* save eps in s16 */

.Laln_row_loop:
    /* Pass 1: dst[i] += residual[i]; sum += dst[i] */
    movi v1.4s,  #0
    movi v19.4s, #0
    movi v20.4s, #0
    movi v21.4s, #0
    mov  x9,  x0
    mov  x11, x1
    mov  x10, x5
.Laln_sum_vec16:
    cmp  x10, #16
    b.lo .Laln_sum_vec4
    ldp  q2,  q3,  [x9]
    ldp  q4,  q5,  [x9, #32]
    ldp  q17, q18, [x11], #32
    ldp  q22, q23, [x11], #32
    fadd v2.4s, v2.4s, v17.4s
    fadd v3.4s, v3.4s, v18.4s
    fadd v4.4s, v4.4s, v22.4s
    fadd v5.4s, v5.4s, v23.4s
    stp  q2, q3, [x9], #32
    stp  q4, q5, [x9], #32
    fadd v1.4s,  v1.4s,  v2.4s
    fadd v19.4s, v19.4s, v3.4s
    fadd v20.4s, v20.4s, v4.4s
    fadd v21.4s, v21.4s, v5.4s
    sub  x10, x10, #16
    b    .Laln_sum_vec16
.Laln_sum_vec4:
    fadd v1.4s,  v1.4s,  v19.4s
    fadd v20.4s, v20.4s, v21.4s
    fadd v1.4s,  v1.4s,  v20.4s
.Laln_sum_v4_loop:
    cmp  x10, #4
    b.lo .Laln_sum_tail
    ld1  {v2.4s}, [x9]
    ld1  {v3.4s}, [x11], #16
    fadd v2.4s, v2.4s, v3.4s
    st1  {v2.4s}, [x9], #16
    fadd v1.4s, v1.4s, v2.4s
    sub  x10, x10, #4
    b    .Laln_sum_v4_loop
.Laln_sum_tail:
    faddp v1.4s, v1.4s, v1.4s
    faddp s1, v1.2s
.Laln_sum_scalar:
    cbz  x10, .Laln_mean_ready
    ldr  s2, [x9]
    ldr  s3, [x11], #4
    fadd s2, s2, s3
    str  s2, [x9], #4
    fadd s1, s1, s2
    sub  x10, x10, #1
    b    .Laln_sum_scalar
.Laln_mean_ready:
    fmul s1, s1, s6                 /* mean */
    dup  v3.4s, v1.s[0]             /* vec mean */

    /* Pass 2: var = sum((dst[i] - mean)^2) / dim (L1d-hot!) */
    movi v4.4s,  #0
    movi v19.4s, #0
    movi v20.4s, #0
    movi v21.4s, #0
    mov  x9,  x0
    mov  x10, x5
.Laln_var_vec16:
    cmp  x10, #16
    b.lo .Laln_var_vec4
    ldp  q2,  q5,  [x9], #32
    ldp  q17, q18, [x9], #32
    fsub v2.4s,  v2.4s,  v3.4s
    fsub v5.4s,  v5.4s,  v3.4s
    fsub v17.4s, v17.4s, v3.4s
    fsub v18.4s, v18.4s, v3.4s
    fmla v4.4s,  v2.4s,  v2.4s
    fmla v19.4s, v5.4s,  v5.4s
    fmla v20.4s, v17.4s, v17.4s
    fmla v21.4s, v18.4s, v18.4s
    sub  x10, x10, #16
    b    .Laln_var_vec16
.Laln_var_vec4:
    fadd v4.4s,  v4.4s,  v19.4s
    fadd v20.4s, v20.4s, v21.4s
    fadd v4.4s,  v4.4s,  v20.4s
.Laln_var_v4_loop:
    cmp  x10, #4
    b.lo .Laln_var_tail
    ld1  {v2.4s}, [x9], #16
    fsub v2.4s, v2.4s, v3.4s
    fmla v4.4s, v2.4s, v2.4s
    sub  x10, x10, #4
    b    .Laln_var_v4_loop
.Laln_var_tail:
    faddp v4.4s, v4.4s, v4.4s
    faddp s4, v4.2s
.Laln_var_scalar:
    cbz  x10, .Laln_invstd_ready
    ldr  s2, [x9], #4
    fsub s2, s2, s1
    fmadd s4, s2, s2, s4
    sub  x10, x10, #1
    b    .Laln_var_scalar
.Laln_invstd_ready:
    fmul  s4, s4, s6                /* var */
    fadd  s4, s4, s16               /* var + eps */
    fsqrt s4, s4
    fmov  s5, #1.0
    fdiv  s4, s5, s4                /* inv_std */
    dup   v5.4s, v4.s[0]            /* vec inv_std */

    /* Pass 3: dst[i] = (dst[i] - mean) * inv_std * gamma[i] + beta[i] */
    mov  x9,  x0
    mov  x12, x2
    mov  x13, x3
    mov  x10, x5
.Laln_out_vec8:
    cmp  x10, #8
    b.lo .Laln_out_vec4
    ldp  q2,  q19, [x9]
    ldp  q17, q20, [x12], #32
    ldp  q18, q21, [x13], #32
    fsub v2.4s,  v2.4s,  v3.4s
    fsub v19.4s, v19.4s, v3.4s
    fmul v2.4s,  v2.4s,  v5.4s
    fmul v19.4s, v19.4s, v5.4s
    fmla v18.4s, v2.4s,  v17.4s
    fmla v21.4s, v19.4s, v20.4s
    stp  q18, q21, [x9], #32
    sub  x10, x10, #8
    b    .Laln_out_vec8
.Laln_out_vec4:
    cmp  x10, #4
    b.lo .Laln_out_tail
    ld1  {v2.4s},  [x9]
    ld1  {v17.4s}, [x12], #16
    ld1  {v18.4s}, [x13], #16
    fsub v2.4s, v2.4s, v3.4s
    fmul v2.4s, v2.4s, v5.4s
    fmla v18.4s, v2.4s, v17.4s
    st1  {v18.4s}, [x9], #16
    sub  x10, x10, #4
    b    .Laln_out_vec4
.Laln_out_tail:
    cbz  x10, .Laln_next_row
    ldr  s2,  [x9]
    ldr  s17, [x12], #4
    ldr  s18, [x13], #4
    fsub s2, s2, s1
    fmul s2, s2, s4
    fmadd s18, s2, s17, s18
    str  s18, [x9], #4
    sub  x10, x10, #1
    b    .Laln_out_tail

.Laln_next_row:
    mov  x0, x9
    mov  x1, x11
    subs x4, x4, #1
    b.ne .Laln_row_loop
.Laln_done:
    ret

/* ============================================================================
 * 3. void maple_nn_q8_matmul_f32(
 *        float*         out,       // x0  [seq_len, out_dim]
 *        const float*   act_f32,   // x1  [seq_len, in_dim]
 *        const uint8_t* weight_q8, // x2  [out_dim, in_dim/32 * 36]
 *        const float*   bias_f32,  // x3  [out_dim] (nullable)
 *        size_t         seq_len,   // x4
 *        size_t         in_dim,    // x5  (multiple of 32)
 *        size_t         out_dim    // x6
 *    );
 * Tiled 4 tokens x 2 output rows in the hot loop (L1-resident act rows,
 * 4x Q8 weight dequantization reuse, 2x act load reuse).
 * ============================================================================ */

/* Process 8 signed weight bytes (low or high half of v16/v18) for 4 tokens x 2 outputs. */
.macro MM4X2_BYTE8 q0reg, q1reg, op
    \op    v22.8h, \q0reg, #0
    \op    v24.8h, \q1reg, #0

    /* First 4 weights */
    sshll  v23.4s, v22.4h, #0
    scvtf  v23.4s, v23.4s
    sshll  v25.4s, v24.4h, #0
    scvtf  v25.4s, v25.4s
    ld1    {v26.4s}, [x9], #16
    ld1    {v27.4s}, [x10], #16
    ld1    {v28.4s}, [x11], #16
    ld1    {v29.4s}, [x12], #16
    fmla   v8.4s,  v26.4s, v23.4s
    fmla   v9.4s,  v27.4s, v23.4s
    fmla   v10.4s, v28.4s, v23.4s
    fmla   v11.4s, v29.4s, v23.4s
    fmla   v12.4s, v26.4s, v25.4s
    fmla   v13.4s, v27.4s, v25.4s
    fmla   v14.4s, v28.4s, v25.4s
    fmla   v15.4s, v29.4s, v25.4s

    /* Next 4 weights */
    sshll2 v23.4s, v22.8h, #0
    scvtf  v23.4s, v23.4s
    sshll2 v25.4s, v24.8h, #0
    scvtf  v25.4s, v25.4s
    ld1    {v26.4s}, [x9], #16
    ld1    {v27.4s}, [x10], #16
    ld1    {v28.4s}, [x11], #16
    ld1    {v29.4s}, [x12], #16
    fmla   v8.4s,  v26.4s, v23.4s
    fmla   v9.4s,  v27.4s, v23.4s
    fmla   v10.4s, v28.4s, v23.4s
    fmla   v11.4s, v29.4s, v23.4s
    fmla   v12.4s, v26.4s, v25.4s
    fmla   v13.4s, v27.4s, v25.4s
    fmla   v14.4s, v28.4s, v25.4s
    fmla   v15.4s, v29.4s, v25.4s
.endm

/* Process 8 signed weight bytes for 4 tokens x 1 output row. */
.macro MM4X1_BYTE8 q0reg, op
    \op    v22.8h, \q0reg, #0

    sshll  v23.4s, v22.4h, #0
    scvtf  v23.4s, v23.4s
    ld1    {v26.4s}, [x9], #16
    ld1    {v27.4s}, [x10], #16
    ld1    {v28.4s}, [x11], #16
    ld1    {v29.4s}, [x12], #16
    fmla   v8.4s,  v26.4s, v23.4s
    fmla   v9.4s,  v27.4s, v23.4s
    fmla   v10.4s, v28.4s, v23.4s
    fmla   v11.4s, v29.4s, v23.4s

    sshll2 v23.4s, v22.8h, #0
    scvtf  v23.4s, v23.4s
    ld1    {v26.4s}, [x9], #16
    ld1    {v27.4s}, [x10], #16
    ld1    {v28.4s}, [x11], #16
    ld1    {v29.4s}, [x12], #16
    fmla   v8.4s,  v26.4s, v23.4s
    fmla   v9.4s,  v27.4s, v23.4s
    fmla   v10.4s, v28.4s, v23.4s
    fmla   v11.4s, v29.4s, v23.4s
.endm

/* Process 8 signed weight bytes for 1 token x 1 output row. */
.macro MM1X1_BYTE8 q0reg, op
    \op    v22.8h, \q0reg, #0
    sshll  v23.4s, v22.4h, #0
    scvtf  v23.4s, v23.4s
    ld1    {v26.4s}, [x9], #16
    fmla   v8.4s, v26.4s, v23.4s

    sshll2 v23.4s, v22.8h, #0
    scvtf  v23.4s, v23.4s
    ld1    {v26.4s}, [x9], #16
    fmla   v8.4s, v26.4s, v23.4s
.endm

.p2align 2
.globl ENTRY(maple_nn_q8_matmul_f32)
ENTRY(maple_nn_q8_matmul_f32):
    cbz  x4, .Lmm_ret_fast
    cbz  x5, .Lmm_ret_fast
    cbz  x6, .Lmm_ret_fast

    sub  sp, sp, #160
    stp  x29, x30, [sp]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    mov  x29, sp

    mov  x19, x0                    /* out */
    mov  x20, x1                    /* act */
    mov  x21, x2                    /* weight */
    mov  x22, x3                    /* bias (nullable) */
    mov  x23, x4                    /* seq_len remaining */
    mov  x24, x5                    /* in_dim */
    mov  x25, x6                    /* out_dim */
    lsr  x26, x24, #5               /* blocks_per_row = in_dim / 32 */
    lsl  x27, x26, #5
    add  x27, x27, x26, lsl #2      /* row_bytes = blocks_per_row * 36 */
    lsl  x28, x24, #2               /* act_row_bytes = in_dim * 4 */
    lsl  x14, x25, #2               /* out_row_bytes = out_dim * 4 */

.Lmm_t4_loop:
    cmp  x23, #4
    b.lo .Lmm_t1_loop

    mov  x13, x21                   /* w_ptr0 = weight */
    mov  x17, x25                   /* o_rem = out_dim */
    mov  x0,  x19                   /* out_ptr0 = out + t*out_dim */
    mov  x1,  x22                   /* bias_ptr = bias */

.Lmm_t4_o2_loop:
    cmp  x17, #2
    b.lo .Lmm_t4_o1_check

    add  x15, x13, x27              /* w_ptr1 = w_ptr0 + row_bytes */
    mov  x9,  x20                   /* act0 */
    add  x10, x9,  x28              /* act1 */
    add  x11, x10, x28              /* act2 */
    add  x12, x11, x28              /* act3 */

    movi v0.4s, #0
    movi v1.4s, #0
    movi v2.4s, #0
    movi v3.4s, #0
    movi v4.4s, #0
    movi v5.4s, #0
    movi v6.4s, #0
    movi v7.4s, #0

    mov  x16, x26                   /* b_cnt */
.Lmm_t4_o2_blk:
    ldr  s20, [x13], #4             /* scale0 */
    ld1  {v16.16b, v17.16b}, [x13], #32
    ldr  s21, [x15], #4             /* scale1 */
    ld1  {v18.16b, v19.16b}, [x15], #32

    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0
    movi v12.4s, #0
    movi v13.4s, #0
    movi v14.4s, #0
    movi v15.4s, #0

    MM4X2_BYTE8 v16.8b,  v18.8b,  sshll
    MM4X2_BYTE8 v16.16b, v18.16b, sshll2
    MM4X2_BYTE8 v17.8b,  v19.8b,  sshll
    MM4X2_BYTE8 v17.16b, v19.16b, sshll2

    fmla v0.4s, v8.4s,  v20.s[0]
    fmla v1.4s, v9.4s,  v20.s[0]
    fmla v2.4s, v10.4s, v20.s[0]
    fmla v3.4s, v11.4s, v20.s[0]
    fmla v4.4s, v12.4s, v21.s[0]
    fmla v5.4s, v13.4s, v21.s[0]
    fmla v6.4s, v14.4s, v21.s[0]
    fmla v7.4s, v15.4s, v21.s[0]

    subs x16, x16, #1
    b.ne .Lmm_t4_o2_blk

    /* Horizontal reductions */
    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    faddp v1.4s, v1.4s, v1.4s
    faddp s1, v1.2s
    faddp v2.4s, v2.4s, v2.4s
    faddp s2, v2.2s
    faddp v3.4s, v3.4s, v3.4s
    faddp s3, v3.2s
    faddp v4.4s, v4.4s, v4.4s
    faddp s4, v4.2s
    faddp v5.4s, v5.4s, v5.4s
    faddp s5, v5.2s
    faddp v6.4s, v6.4s, v6.4s
    faddp s6, v6.2s
    faddp v7.4s, v7.4s, v7.4s
    faddp s7, v7.2s

    cbz  x1, .Lmm_t4_o2_store
    ldp  s20, s21, [x1], #8
    fadd s0, s0, s20
    fadd s1, s1, s20
    fadd s2, s2, s20
    fadd s3, s3, s20
    fadd s4, s4, s21
    fadd s5, s5, s21
    fadd s6, s6, s21
    fadd s7, s7, s21

.Lmm_t4_o2_store:
    mov  x2, x0
    stp  s0, s4, [x2]
    add  x2, x2, x14
    stp  s1, s5, [x2]
    add  x2, x2, x14
    stp  s2, s6, [x2]
    add  x2, x2, x14
    stp  s3, s7, [x2]

    add  x0,  x0,  #8
    mov  x13, x15                   /* w_ptr0 advances by 2 * row_bytes */
    sub  x17, x17, #2
    b    .Lmm_t4_o2_loop

.Lmm_t4_o1_check:
    cbz  x17, .Lmm_t4_next
    mov  x9,  x20
    add  x10, x9,  x28
    add  x11, x10, x28
    add  x12, x11, x28
    movi v0.4s, #0
    movi v1.4s, #0
    movi v2.4s, #0
    movi v3.4s, #0
    mov  x16, x26
.Lmm_t4_o1_blk:
    ldr  s20, [x13], #4
    ld1  {v16.16b, v17.16b}, [x13], #32
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0
    MM4X1_BYTE8 v16.8b,  sshll
    MM4X1_BYTE8 v16.16b, sshll2
    MM4X1_BYTE8 v17.8b,  sshll
    MM4X1_BYTE8 v17.16b, sshll2
    fmla v0.4s, v8.4s,  v20.s[0]
    fmla v1.4s, v9.4s,  v20.s[0]
    fmla v2.4s, v10.4s, v20.s[0]
    fmla v3.4s, v11.4s, v20.s[0]
    subs x16, x16, #1
    b.ne .Lmm_t4_o1_blk

    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    faddp v1.4s, v1.4s, v1.4s
    faddp s1, v1.2s
    faddp v2.4s, v2.4s, v2.4s
    faddp s2, v2.2s
    faddp v3.4s, v3.4s, v3.4s
    faddp s3, v3.2s
    cbz  x1, .Lmm_t4_o1_store
    ldr  s20, [x1]
    fadd s0, s0, s20
    fadd s1, s1, s20
    fadd s2, s2, s20
    fadd s3, s3, s20
.Lmm_t4_o1_store:
    mov  x2, x0
    str  s0, [x2]
    add  x2, x2, x14
    str  s1, [x2]
    add  x2, x2, x14
    str  s2, [x2]
    add  x2, x2, x14
    str  s3, [x2]

.Lmm_t4_next:
    add  x20, x20, x28, lsl #2      /* act += 4 * act_row_bytes */
    add  x19, x19, x14, lsl #2      /* out += 4 * out_row_bytes */
    sub  x23, x23, #4
    b    .Lmm_t4_loop

.Lmm_t1_loop:
    cbz  x23, .Lmm_done
    mov  x13, x21
    mov  x17, x25
    mov  x0,  x19
    mov  x1,  x22
.Lmm_t1_o_loop:
    mov  x9, x20
    movi v0.4s, #0
    mov  x16, x26
.Lmm_t1_blk:
    ldr  s20, [x13], #4
    ld1  {v16.16b, v17.16b}, [x13], #32
    movi v8.4s, #0
    MM1X1_BYTE8 v16.8b,  sshll
    MM1X1_BYTE8 v16.16b, sshll2
    MM1X1_BYTE8 v17.8b,  sshll
    MM1X1_BYTE8 v17.16b, sshll2
    fmla v0.4s, v8.4s, v20.s[0]
    subs x16, x16, #1
    b.ne .Lmm_t1_blk

    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    cbz  x1, .Lmm_t1_store
    ldr  s20, [x1], #4
    fadd s0, s0, s20
.Lmm_t1_store:
    str  s0, [x0], #4
    subs x17, x17, #1
    b.ne .Lmm_t1_o_loop

    add  x20, x20, x28
    add  x19, x19, x14
    sub  x23, x23, #1
    b    .Lmm_t1_loop

.Lmm_done:
    ldp  d14, d15, [sp, #144]
    ldp  d12, d13, [sp, #128]
    ldp  d10, d11, [sp, #112]
    ldp  d8,  d9,  [sp, #96]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp]
    add  sp, sp, #160
.Lmm_ret_fast:
    ret

/* ============================================================================
 * 4. void maple_nn_add_residual_f32(float* dst, const float* residual, size_t len);
 *    x0 = dst, x1 = residual, x2 = len
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_add_residual_f32)
ENTRY(maple_nn_add_residual_f32):
.Lres_vec:
    cmp  x2, #4
    b.lo .Lres_tail
    ld1  {v0.4s}, [x0]
    ld1  {v1.4s}, [x1], #16
    fadd v0.4s, v0.4s, v1.4s
    st1  {v0.4s}, [x0], #16
    sub  x2, x2, #4
    b    .Lres_vec
.Lres_tail:
    cbz  x2, .Lres_done
    ldr  s0, [x0]
    ldr  s1, [x1], #4
    fadd s0, s0, s1
    str  s0, [x0], #4
    sub  x2, x2, #1
    b    .Lres_tail
.Lres_done:
    ret

/* ============================================================================
 * 5. void maple_nn_tanh_f32(float* buf, size_t len);
 *    x0 = buf, x1 = len
 *    tanh(x) = copysign((1 - exp(-2*|x|)) / (1 + exp(-2*|x|)), x)
 *    Uses only caller-saved registers (v0..v7, v16..v31).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_tanh_f32)
ENTRY(maple_nn_tanh_f32):
    cbz  x1, .Ltanh_done
    LOAD_EXP_CONSTS
    DUP_F32 v19, 0xC0000000         /* -2.0 */
    DUP_F32 v18, 0x80000000         /* sign mask */
    DUP_F32 v17, 0x7FFFFFFF         /* abs mask */

.Ltanh_vec:
    cmp  x1, #4
    b.lo .Ltanh_tail
    ld1  {v5.4s}, [x0]              /* orig x */
    and  v6.16b, v5.16b, v18.16b    /* sign(x) */
    and  v0.16b, v5.16b, v17.16b    /* |x| */
    fmul v0.4s, v0.4s, v19.4s       /* t = -2 * |x| */
    EXP_NEG_4S                      /* v0 = e = exp(-2*|x|) */
    fsub v1.4s, v29.4s, v0.4s       /* 1 - e */
    fadd v2.4s, v29.4s, v0.4s       /* 1 + e */
    fdiv v0.4s, v1.4s, v2.4s        /* |tanh(x)| */
    orr  v0.16b, v0.16b, v6.16b     /* restore sign */
    st1  {v0.4s}, [x0], #16
    sub  x1, x1, #4
    b    .Ltanh_vec

.Ltanh_tail:
    cbz  x1, .Ltanh_done
    ldr  s5, [x0]
    dup  v5.4s, v5.s[0]
    and  v6.16b, v5.16b, v18.16b
    and  v0.16b, v5.16b, v17.16b
    fmul v0.4s, v0.4s, v19.4s
    EXP_NEG_4S
    fsub v1.4s, v29.4s, v0.4s
    fadd v2.4s, v29.4s, v0.4s
    fdiv v0.4s, v1.4s, v2.4s
    orr  v0.16b, v0.16b, v6.16b
    str  s0, [x0], #4
    sub  x1, x1, #1
    b    .Ltanh_tail
.Ltanh_done:
    ret

/* ============================================================================
 * 6. void maple_nn_gelu_f32(float* buf, size_t len);
 *    x0 = buf, x1 = len
 *    gelu(x) = 0.5 * x * (1 + tanh(0.7978845608 * (x + 0.044715 * x^3)))
 *    Uses only caller-saved registers (v0..v7, v16..v31).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_gelu_f32)
ENTRY(maple_nn_gelu_f32):
    cbz  x1, .Lgelu_done
    LOAD_EXP_CONSTS
    DUP_F32 v19, 0xC0000000         /* -2.0 */
    DUP_F32 v18, 0x80000000         /* sign mask */
    DUP_F32 v17, 0x7FFFFFFF         /* abs mask */
    /* Store gelu-specific constants in v31 and via MOV_F32? Use stack? Wait: we only
     * need 3 constants: SQRT_2_OVER_PI, GELU_C, HALF. Use v31 = SQRT_2_OVER_PI,
     * and note GELU_C = 0.044715, HALF = C2 (already in v28 = 0.5!).
     * Put GELU_C in x10.. no, load into v7 (not touched by EXP_NEG_4S!). */
    DUP_F32 v31, 0x3F4C422A         /* SQRT_2_OVER_PI = 0.7978845835 */
    DUP_F32 v7,  0x3D372713         /* GELU_C = 0.04471499845 */

.Lgelu_vec:
    cmp  x1, #4
    b.lo .Lgelu_tail
    ld1  {v5.4s}, [x0]              /* x */
    fmul v0.4s, v5.4s, v5.4s        /* x^2 */
    fmul v0.4s, v0.4s, v7.4s        /* 0.044715 * x^2 */
    fadd v0.4s, v0.4s, v29.4s       /* 1 + 0.044715 * x^2 */
    fmul v0.4s, v0.4s, v5.4s        /* x + 0.044715 * x^3 */
    fmul v0.4s, v0.4s, v31.4s       /* u = sqrt(2/pi) * (...) */
    and  v6.16b, v0.16b, v18.16b    /* sign(u) */
    and  v0.16b, v0.16b, v17.16b    /* |u| */
    fmul v0.4s, v0.4s, v19.4s       /* t = -2 * |u| */
    EXP_NEG_4S                      /* v0 = e = exp(-2*|u|) */
    fsub v1.4s, v29.4s, v0.4s
    fadd v2.4s, v29.4s, v0.4s
    fdiv v0.4s, v1.4s, v2.4s        /* |tanh(u)| */
    orr  v0.16b, v0.16b, v6.16b     /* tanh(u) */
    fadd v0.4s, v0.4s, v29.4s       /* 1 + tanh(u) */
    fmul v0.4s, v0.4s, v5.4s        /* x * (1 + tanh(u)) */
    fmul v0.4s, v0.4s, v28.4s       /* 0.5 * x * (1 + tanh(u)) */
    st1  {v0.4s}, [x0], #16
    sub  x1, x1, #4
    b    .Lgelu_vec

.Lgelu_tail:
    cbz  x1, .Lgelu_done
    ldr  s5, [x0]
    dup  v5.4s, v5.s[0]
    fmul v0.4s, v5.4s, v5.4s
    fmul v0.4s, v0.4s, v7.4s
    fadd v0.4s, v0.4s, v29.4s
    fmul v0.4s, v0.4s, v5.4s
    fmul v0.4s, v0.4s, v31.4s
    and  v6.16b, v0.16b, v18.16b
    and  v0.16b, v0.16b, v17.16b
    fmul v0.4s, v0.4s, v19.4s
    EXP_NEG_4S
    fsub v1.4s, v29.4s, v0.4s
    fadd v2.4s, v29.4s, v0.4s
    fdiv v0.4s, v1.4s, v2.4s
    orr  v0.16b, v0.16b, v6.16b
    fadd v0.4s, v0.4s, v29.4s
    fmul v0.4s, v0.4s, v5.4s
    fmul v0.4s, v0.4s, v28.4s
    str  s0, [x0], #4
    sub  x1, x1, #1
    b    .Lgelu_tail
.Lgelu_done:
    ret

/* ============================================================================
 * 7. void maple_nn_attn_f32(
 *        float*       out,            // x0 [seq_len, num_heads * head_dim]
 *        const float* q,              // x1
 *        const float* k,              // x2
 *        const float* v,              // x3
 *        float*       scores_scratch, // x4 [>= seq_len]
 *        size_t       seq_len,        // x5
 *        size_t       num_heads,      // x6
 *        size_t       head_dim        // x7
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_attn_cls_f32)
ENTRY(maple_nn_attn_cls_f32):
    cbz  x5, .Latt_ret_fast
    cbz  x6, .Latt_ret_fast
    cbz  x7, .Latt_ret_fast
    mov  x17, #1                    /* q_rows = 1 ([CLS] row 0 only) */
    b    .Latt_common

.p2align 2
.globl ENTRY(maple_nn_attn_f32)
ENTRY(maple_nn_attn_f32):
    cbz  x5, .Latt_ret_fast
    cbz  x6, .Latt_ret_fast
    cbz  x7, .Latt_ret_fast
    mov  x17, x5                    /* q_rows = seq_len */

.Latt_common:
    sub  sp, sp, #176
    stp  x29, x30, [sp]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    str  x17, [sp, #160]            /* save q_rows */
    mov  x29, sp

    mov  x19, x0                    /* out */
    mov  x20, x1                    /* q */
    mov  x21, x2                    /* k */
    mov  x22, x3                    /* v */
    mov  x23, x4                    /* scores */
    mov  x24, x5                    /* seq_len */
    mov  x25, x6                    /* num_heads */
    mov  x26, x7                    /* head_dim */
    mul  x27, x25, x26              /* hidden = num_heads * head_dim */
    lsl  x27, x27, #2               /* hidden_bytes = hidden * 4 */

    /* inv_sqrt_d = 1.0 / sqrt(head_dim) -> v31.4s */
    ucvtf s31, x26
    fsqrt s31, s31
    fmov  s0, #1.0
    fdiv  s31, s0, s31
    dup   v31.4s, v31.s[0]

    LOAD_EXP_CONSTS                 /* v20..v30 hold exp constants (preserved across loops!) */

    mov  x28, #0                    /* h = 0 */
.Latt_head_loop:
    cmp  x28, x25
    b.hs .Latt_done
    mul  x15, x28, x26
    lsl  x15, x15, #2               /* head_byte_off = h * head_dim * 4 */

    mov  x14, #0                    /* i = 0 */
.Latt_i_loop:
    ldr  x17, [sp, #160]            /* q_rows (seq_len or 1 for [CLS]) */
    cmp  x14, x17
    b.hs .Latt_next_head

    mul  x13, x14, x27
    add  x13, x13, x15              /* row_head_off = i * hidden_bytes + head_byte_off */
    add  x12, x20, x13              /* q_i_ptr = q + row_head_off */

    /* Compute scores[j] = dot(q[i, h], k[j, h]) * inv_sqrt_d and track max_s (w16).
     * Unroll j by 4 to reuse q loads across 4 key rows with 4 independent accumulators. */
    add  x11, x21, x15              /* k_j_ptr = k + head_byte_off */
    mov  x10, x23                   /* s_ptr = scores */
    mov  x9,  x24                   /* j_rem = seq_len */
    movz w16, #0xFFFF               /* max_s = -FLT_MAX (0xFF7FFFFF) */
    movk w16, #0xFF7F, lsl #16

.Latt_qk_j4_loop:
    cmp  x9, #4
    b.lo .Latt_qk_j_loop
    mov  x0, x12                    /* q_cur */
    mov  x1, x11                    /* k0 */
    add  x2, x1, x27                /* k1 */
    add  x3, x2, x27                /* k2 */
    add  x4, x3, x27                /* k3 */
    mov  x5, x26                    /* d_rem = head_dim */
    movi v0.4s, #0
    movi v1.4s, #0
    movi v2.4s, #0
    movi v3.4s, #0
.Latt_qk4_vec8:
    cmp  x5, #8
    b.lo .Latt_qk4_vec4
    ldp  q4, q5, [x0], #32
    ldp  q6, q7, [x1], #32
    fmla v0.4s, v4.4s, v6.4s
    fmla v0.4s, v5.4s, v7.4s
    ldp  q16, q17, [x2], #32
    fmla v1.4s, v4.4s, v16.4s
    fmla v1.4s, v5.4s, v17.4s
    ldp  q18, q19, [x3], #32
    fmla v2.4s, v4.4s, v18.4s
    fmla v2.4s, v5.4s, v19.4s
    ldp  q6, q7, [x4], #32
    fmla v3.4s, v4.4s, v6.4s
    fmla v3.4s, v5.4s, v7.4s
    sub  x5, x5, #8
    b    .Latt_qk4_vec8
.Latt_qk4_vec4:
    cmp  x5, #4
    b.lo .Latt_qk4_reduce
    ld1  {v4.4s}, [x0], #16
    ld1  {v6.4s}, [x1], #16
    ld1  {v16.4s}, [x2], #16
    ld1  {v18.4s}, [x3], #16
    ld1  {v7.4s}, [x4], #16
    fmla v0.4s, v4.4s, v6.4s
    fmla v1.4s, v4.4s, v16.4s
    fmla v2.4s, v4.4s, v18.4s
    fmla v3.4s, v4.4s, v7.4s
    sub  x5, x5, #4
.Latt_qk4_reduce:
    faddp v0.4s, v0.4s, v1.4s
    faddp v2.4s, v2.4s, v3.4s
    faddp v0.4s, v0.4s, v2.4s
.Latt_qk4_scalar:
    cbz  x5, .Latt_qk4_store
    ldr  s4, [x0], #4
    ldr  s6, [x1], #4
    ldr  s16, [x2], #4
    ldr  s18, [x3], #4
    ldr  s7, [x4], #4
    dup  v4.4s, v4.s[0]
    mov  v6.s[1], v16.s[0]
    mov  v6.s[2], v18.s[0]
    mov  v6.s[3], v7.s[0]
    fmla v0.4s, v4.4s, v6.4s
    sub  x5, x5, #1
    b    .Latt_qk4_scalar
.Latt_qk4_store:
    fmul  v0.4s, v0.4s, v31.4s
    st1   {v0.4s}, [x10], #16
    fmaxv s0, v0.4s
    fmov  s7, w16
    fmax  s7, s7, s0
    fmov  w16, s7
    add   x11, x11, x27, lsl #2     /* k_j_ptr += 4 * hidden_bytes */
    sub   x9, x9, #4
    b     .Latt_qk_j4_loop

.Latt_qk_j_loop:
    cbz  x9, .Latt_sm_init
    mov  x0, x12                    /* q_cur */
    mov  x1, x11                    /* k_cur */
    mov  x2, x26                    /* d_rem = head_dim */
    movi v0.4s, #0
.Latt_qk_vec:
    cmp  x2, #4
    b.lo .Latt_qk_tail
    ld1  {v1.4s}, [x0], #16
    ld1  {v2.4s}, [x1], #16
    fmla v0.4s, v1.4s, v2.4s
    sub  x2, x2, #4
    b    .Latt_qk_vec
.Latt_qk_tail:
    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
.Latt_qk_scalar:
    cbz  x2, .Latt_qk_store
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmadd s0, s1, s2, s0
    sub  x2, x2, #1
    b    .Latt_qk_scalar
.Latt_qk_store:
    fmul s0, s0, s31
    str  s0, [x10], #4
    fmov s7, w16
    fmax s7, s7, s0
    fmov w16, s7
    add  x11, x11, x27              /* k_j_ptr += hidden_bytes */
    sub  x9, x9, #1
    b    .Latt_qk_j_loop

    /* Softmax: p[j] = exp(scores[j] - max_s), sum_p = sum(p) */
.Latt_sm_init:
    fmov s7, w16
    dup  v6.4s, v7.s[0]             /* vec max_s */
    movi v7.4s, #0                  /* vec sum_p */
    mov  x10, x23
    mov  x9, x24
.Latt_sm_vec:
    cmp  x9, #4
    b.lo .Latt_sm_tail
    ld1  {v0.4s}, [x10]
    fsub v0.4s, v0.4s, v6.4s
    EXP_NEG_4S
    st1  {v0.4s}, [x10], #16
    fadd v7.4s, v7.4s, v0.4s
    sub  x9, x9, #4
    b    .Latt_sm_vec
.Latt_sm_tail:
    faddp v7.4s, v7.4s, v7.4s
    faddp s7, v7.2s
.Latt_sm_scalar:
    cbz  x9, .Latt_sm_done
    ldr  s0, [x10]
    fsub s0, s0, s6
    dup  v0.4s, v0.s[0]
    EXP_NEG_4S
    str  s0, [x10], #4
    fadd s7, s7, s0
    sub  x9, x9, #1
    b    .Latt_sm_scalar
.Latt_sm_done:
    fdiv s7, s29, s7                /* inv_sum = 1.0 / sum_p */
    dup  v7.4s, v7.s[0]

.macro PV64_ROW lane, ptr
    ldp  q17, q18, [\ptr]
    fmla v0.4s,  v17.4s, v16.s[\lane]
    fmla v1.4s,  v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #32]
    fmla v2.4s,  v17.4s, v16.s[\lane]
    fmla v3.4s,  v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #64]
    fmla v4.4s,  v17.4s, v16.s[\lane]
    fmla v5.4s,  v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #96]
    fmla v6.4s,  v17.4s, v16.s[\lane]
    fmla v7.4s,  v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #128]
    fmla v8.4s,  v17.4s, v16.s[\lane]
    fmla v9.4s,  v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #160]
    fmla v10.4s, v17.4s, v16.s[\lane]
    fmla v11.4s, v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #192]
    fmla v12.4s, v17.4s, v16.s[\lane]
    fmla v13.4s, v18.4s, v16.s[\lane]
    ldp  q17, q18, [\ptr, #224]
    fmla v14.4s, v17.4s, v16.s[\lane]
    fmla v15.4s, v18.4s, v16.s[\lane]
.endm

    /* Register-tiled P*V + fused normalize.
     * Fast path for head_dim == 64: keep all 64 outputs in v0..v15 for a single pass over v. */
    add  x0, x19, x13               /* out_i_ptr = out + row_head_off */
    add  x1, x22, x15               /* v_col_base = v + head_byte_off */
    cmp  x26, #64
    b.ne .Latt_pv_generic

    fmov w16, s7                    /* save inv_sum across v0..v15 accumulation */
    movi v0.4s,  #0
    movi v1.4s,  #0
    movi v2.4s,  #0
    movi v3.4s,  #0
    movi v4.4s,  #0
    movi v5.4s,  #0
    movi v6.4s,  #0
    movi v7.4s,  #0
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0
    movi v12.4s, #0
    movi v13.4s, #0
    movi v14.4s, #0
    movi v15.4s, #0
    mov  x11, x1
    mov  x10, x23
    mov  x9, x24
.Latt_pv64_j4:
    cmp  x9, #4
    b.lo .Latt_pv64_j1
    ld1  {v16.4s}, [x10], #16
    mov  x2, x11
    add  x3, x2, x27
    add  x4, x3, x27
    add  x5, x4, x27
    add  x11, x5, x27
    PV64_ROW 0, x2
    PV64_ROW 1, x3
    PV64_ROW 2, x4
    PV64_ROW 3, x5
    sub  x9, x9, #4
    b    .Latt_pv64_j4
.Latt_pv64_j1:
    cbz  x9, .Latt_pv64_store
    ldr  s16, [x10], #4
    PV64_ROW 0, x11
    add  x11, x11, x27
    sub  x9, x9, #1
    b    .Latt_pv64_j1
.Latt_pv64_store:
    fmov s19, w16
    dup  v19.4s, v19.s[0]
    fmul v0.4s,  v0.4s,  v19.4s
    fmul v1.4s,  v1.4s,  v19.4s
    fmul v2.4s,  v2.4s,  v19.4s
    fmul v3.4s,  v3.4s,  v19.4s
    fmul v4.4s,  v4.4s,  v19.4s
    fmul v5.4s,  v5.4s,  v19.4s
    fmul v6.4s,  v6.4s,  v19.4s
    fmul v7.4s,  v7.4s,  v19.4s
    fmul v8.4s,  v8.4s,  v19.4s
    fmul v9.4s,  v9.4s,  v19.4s
    fmul v10.4s, v10.4s, v19.4s
    fmul v11.4s, v11.4s, v19.4s
    fmul v12.4s, v12.4s, v19.4s
    fmul v13.4s, v13.4s, v19.4s
    fmul v14.4s, v14.4s, v19.4s
    fmul v15.4s, v15.4s, v19.4s
    stp  q0,  q1,  [x0]
    stp  q2,  q3,  [x0, #32]
    stp  q4,  q5,  [x0, #64]
    stp  q6,  q7,  [x0, #96]
    stp  q8,  q9,  [x0, #128]
    stp  q10, q11, [x0, #160]
    stp  q12, q13, [x0, #192]
    stp  q14, q15, [x0, #224]
    b    .Latt_next_i

.Latt_pv_generic:
    mov  x5, x26                    /* d_rem = head_dim */

.Latt_pv_d16_loop:
    cmp  x5, #16
    b.lo .Latt_pv_d4_loop
    movi v0.4s, #0
    movi v1.4s, #0
    movi v2.4s, #0
    movi v3.4s, #0
    mov  x11, x1
    mov  x10, x23
    mov  x9, x24
.Latt_pv_d16_j4:
    cmp  x9, #4
    b.lo .Latt_pv_d16_j1
    ld1  {v4.4s}, [x10], #16
    ldp  q5, q6, [x11]
    ldp  q16, q17, [x11, #32]
    add  x11, x11, x27
    fmla v0.4s, v5.4s, v4.s[0]
    fmla v1.4s, v6.4s, v4.s[0]
    fmla v2.4s, v16.4s, v4.s[0]
    fmla v3.4s, v17.4s, v4.s[0]

    ldp  q5, q6, [x11]
    ldp  q16, q17, [x11, #32]
    add  x11, x11, x27
    fmla v0.4s, v5.4s, v4.s[1]
    fmla v1.4s, v6.4s, v4.s[1]
    fmla v2.4s, v16.4s, v4.s[1]
    fmla v3.4s, v17.4s, v4.s[1]

    ldp  q5, q6, [x11]
    ldp  q16, q17, [x11, #32]
    add  x11, x11, x27
    fmla v0.4s, v5.4s, v4.s[2]
    fmla v1.4s, v6.4s, v4.s[2]
    fmla v2.4s, v16.4s, v4.s[2]
    fmla v3.4s, v17.4s, v4.s[2]

    ldp  q5, q6, [x11]
    ldp  q16, q17, [x11, #32]
    add  x11, x11, x27
    fmla v0.4s, v5.4s, v4.s[3]
    fmla v1.4s, v6.4s, v4.s[3]
    fmla v2.4s, v16.4s, v4.s[3]
    fmla v3.4s, v17.4s, v4.s[3]

    sub  x9, x9, #4
    b    .Latt_pv_d16_j4
.Latt_pv_d16_j1:
    cbz  x9, .Latt_pv_d16_store
    ldr  s4, [x10], #4
    ldp  q5, q6, [x11]
    ldp  q16, q17, [x11, #32]
    add  x11, x11, x27
    fmla v0.4s, v5.4s, v4.s[0]
    fmla v1.4s, v6.4s, v4.s[0]
    fmla v2.4s, v16.4s, v4.s[0]
    fmla v3.4s, v17.4s, v4.s[0]
    sub  x9, x9, #1
    b    .Latt_pv_d16_j1
.Latt_pv_d16_store:
    fmul v0.4s, v0.4s, v7.4s
    fmul v1.4s, v1.4s, v7.4s
    fmul v2.4s, v2.4s, v7.4s
    fmul v3.4s, v3.4s, v7.4s
    stp  q0, q1, [x0], #32
    stp  q2, q3, [x0], #32
    add  x1, x1, #64
    sub  x5, x5, #16
    b    .Latt_pv_d16_loop

.Latt_pv_d4_loop:
    cmp  x5, #4
    b.lo .Latt_pv_d1_loop
    movi v0.4s, #0
    mov  x11, x1
    mov  x10, x23
    mov  x9, x24
.Latt_pv_d4_j1:
    ldr  s4, [x10], #4
    ld1  {v5.4s}, [x11]
    add  x11, x11, x27
    fmla v0.4s, v5.4s, v4.s[0]
    subs x9, x9, #1
    b.ne .Latt_pv_d4_j1
    fmul v0.4s, v0.4s, v7.4s
    st1  {v0.4s}, [x0], #16
    add  x1, x1, #16
    sub  x5, x5, #4
    b    .Latt_pv_d4_loop

.Latt_pv_d1_loop:
    cbz  x5, .Latt_next_i
    fmov s0, wzr
    mov  x11, x1
    mov  x10, x23
    mov  x9, x24
.Latt_pv_d1_j1:
    ldr   s4, [x10], #4
    ldr   s5, [x11]
    add   x11, x11, x27
    fmadd s0, s5, s4, s0
    subs  x9, x9, #1
    b.ne  .Latt_pv_d1_j1
    fmul s0, s0, s7
    str  s0, [x0], #4
    add  x1, x1, #4
    sub  x5, x5, #1
    b    .Latt_pv_d1_loop

.Latt_next_i:
    add  x14, x14, #1
    b    .Latt_i_loop
.Latt_next_head:
    add  x28, x28, #1
    b    .Latt_head_loop

.Latt_done:
    ldp  d14, d15, [sp, #144]
    ldp  d12, d13, [sp, #128]
    ldp  d10, d11, [sp, #112]
    ldp  d8,  d9,  [sp, #96]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp]
    add  sp, sp, #176
.Latt_ret_fast:
    ret

/* ============================================================================
 * 8. void maple_nn_matvec_f32(
 *        float*       out,     // x0 [out_dim]
 *        const float* x,       // x1 [in_dim]
 *        const float* w,       // x2 [out_dim, in_dim]
 *        const float* b,       // x3 [out_dim] (nullable)
 *        size_t       in_dim,  // x4
 *        size_t       out_dim  // x5
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_matvec_f32)
ENTRY(maple_nn_matvec_f32):
    cbz  x5, .Lmv_done
.Lmv_row_loop:
    mov  x9, x1
    mov  x10, x4
    movi v0.4s, #0
.Lmv_vec:
    cmp  x10, #4
    b.lo .Lmv_tail
    ld1  {v1.4s}, [x9], #16
    ld1  {v2.4s}, [x2], #16
    fmla v0.4s, v1.4s, v2.4s
    sub  x10, x10, #4
    b    .Lmv_vec
.Lmv_tail:
    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
.Lmv_scalar:
    cbz  x10, .Lmv_store
    ldr  s1, [x9], #4
    ldr  s2, [x2], #4
    fmadd s0, s1, s2, s0
    sub  x10, x10, #1
    b    .Lmv_scalar
.Lmv_store:
    cbz  x3, .Lmv_no_bias
    ldr  s1, [x3], #4
    fadd s0, s0, s1
.Lmv_no_bias:
    str  s0, [x0], #4
    subs x5, x5, #1
    b.ne .Lmv_row_loop
.Lmv_done:
    ret

/* ============================================================================
 * 8b. void maple_nn_embed_lookup_q4(
 *         float*          out_f32,    // x0
 *         const uint8_t*  word_q4,    // x1  [vocab, hidden/32 * 20]
 *         const float*    pos_f32,    // x2
 *         const float*    type0_f32,  // x3
 *         const uint32_t* token_ids,  // x4
 *         size_t          seq_len,    // x5
 *         size_t          hidden,     // x6 (multiple of 32)
 *         uint32_t        pad_idx     // w7
 *     );
 * Baseline ARMv8.0-A NEON unpacks 16 packed bytes -> 32 signed i8 in [-8..7]
 * with low nibble = elem 0..15, high nibble = elem 16..31 (zero shuffles).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_embed_lookup_q4)
ENTRY(maple_nn_embed_lookup_q4):
    cbz  x5, .Lemb4_done
    cbz  x6, .Lemb4_done
    lsr  x9, x6, #5                 /* blocks_per_row = hidden / 32 */
    lsl  x10, x9, #4                /* blocks * 16 */
    add  x10, x10, x9, lsl #2       /* row_bytes = blocks * 20 */
    lsl  x11, x6, #2                /* hidden_bytes = hidden * 4 */
    add  w12, w7, #1                /* pos_id = pad_idx + 1 */
    uxtw x12, w12
    mul  x12, x12, x11              /* pos_byte_off */
    add  x12, x2, x12               /* pos_row = pos_f32 + pos_id * hidden */
    movi v20.16b, #0x0f
    movi v21.16b, #0x08

.Lemb4_tok_loop:
    ldr  w13, [x4], #4              /* tid = token_ids[t] */
    uxtw x13, w13
    mul  x13, x13, x10              /* tid * row_bytes */
    add  x13, x1, x13               /* w_ptr */
    mov  x14, x3                    /* type_ptr = type0_f32 */
    mov  x15, x12                   /* pos_ptr = pos_row */
    mov  x16, x9                    /* b_cnt = blocks_per_row */

.Lemb4_blk_loop:
    ldr  s0, [x13]
    ldr  q7, [x13, #4]
    add  x13, x13, #20
    and  v1.16b, v7.16b, v20.16b    /* elems 0..15  in [0..15] */
    ushr v2.16b, v7.16b, #4         /* elems 16..31 in [0..15] */
    sub  v1.16b, v1.16b, v21.16b    /* elems 0..15  in [-8..7] */
    sub  v2.16b, v2.16b, v21.16b    /* elems 16..31 in [-8..7] */

    /* Chunk 0: bytes 0..7 */
    sshll  v3.8h, v1.8b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    /* Chunk 1: bytes 8..15 */
    sshll2 v3.8h, v1.16b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    /* Chunk 2: bytes 16..23 */
    sshll  v3.8h, v2.8b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    /* Chunk 3: bytes 24..31 */
    sshll2 v3.8h, v2.16b, #0
    sshll  v4.4s, v3.4h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    sshll2 v4.4s, v3.8h, #0
    scvtf  v4.4s, v4.4s
    ld1    {v5.4s}, [x15], #16
    ld1    {v6.4s}, [x14], #16
    fadd   v5.4s, v5.4s, v6.4s
    fmla   v5.4s, v4.4s, v0.s[0]
    st1    {v5.4s}, [x0], #16

    subs x16, x16, #1
    b.ne .Lemb4_blk_loop

    add  x12, x12, x11
    subs x5, x5, #1
    b.ne .Lemb4_tok_loop
.Lemb4_done:
    ret

/* ============================================================================
 * 8c. void maple_nn_q4_matmul_f32(
 *         float*         out,       // x0  [seq_len, out_dim]
 *         const float*   act_f32,   // x1  [seq_len, in_dim]
 *         const uint8_t* weight_q4, // x2  [out_dim, in_dim/32 * 20]
 *         const float*   bias_f32,  // x3  [out_dim] (nullable)
 *         size_t         seq_len,   // x4
 *         size_t         in_dim,    // x5  (multiple of 32)
 *         size_t         out_dim    // x6
 *     );
 * Baseline ARMv8.0-A NEON fallback (4 tokens x 2 outputs, 4x1 and 1x1 tails).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_q4_matmul_f32)
ENTRY(maple_nn_q4_matmul_f32):
    cbz  x4, .Lmm4_ret_fast
    cbz  x5, .Lmm4_ret_fast
    cbz  x6, .Lmm4_ret_fast

    sub  sp, sp, #160
    stp  x29, x30, [sp]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    mov  x29, sp

    mov  x19, x0                    /* out */
    mov  x20, x1                    /* act */
    mov  x21, x2                    /* weight_q4 */
    mov  x22, x3                    /* bias (nullable) */
    mov  x23, x4                    /* seq_len remaining */
    mov  x24, x5                    /* in_dim */
    mov  x25, x6                    /* out_dim */
    lsr  x26, x24, #5               /* blocks_per_row = in_dim / 32 */
    lsl  x27, x26, #4
    add  x27, x27, x26, lsl #2      /* row_bytes = blocks_per_row * 20 */
    lsl  x28, x24, #2               /* act_row_bytes = in_dim * 4 */
    lsl  x14, x25, #2               /* out_row_bytes = out_dim * 4 */
    movi v30.16b, #0x0f
    movi v31.16b, #0x08

.Lmm4_t4_loop:
    cmp  x23, #4
    b.lo .Lmm4_t1_loop

    mov  x13, x21
    mov  x17, x25
    mov  x0,  x19
    mov  x1,  x22

.Lmm4_t4_o2_loop:
    cmp  x17, #2
    b.lo .Lmm4_t4_o1_check

    add  x15, x13, x27
    mov  x9,  x20
    add  x10, x9,  x28
    add  x11, x10, x28
    add  x12, x11, x28

    movi v0.4s, #0
    movi v1.4s, #0
    movi v2.4s, #0
    movi v3.4s, #0
    movi v4.4s, #0
    movi v5.4s, #0
    movi v6.4s, #0
    movi v7.4s, #0

    mov  x16, x26
.Lmm4_t4_o2_blk:
    ldr  s20, [x13]
    ldr  q22, [x13, #4]
    add  x13, x13, #20
    and  v16.16b, v22.16b, v30.16b
    ushr v17.16b, v22.16b, #4
    sub  v16.16b, v16.16b, v31.16b
    sub  v17.16b, v17.16b, v31.16b

    ldr  s21, [x15]
    ldr  q22, [x15, #4]
    add  x15, x15, #20
    and  v18.16b, v22.16b, v30.16b
    ushr v19.16b, v22.16b, #4
    sub  v18.16b, v18.16b, v31.16b
    sub  v19.16b, v19.16b, v31.16b

    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0
    movi v12.4s, #0
    movi v13.4s, #0
    movi v14.4s, #0
    movi v15.4s, #0

    MM4X2_BYTE8 v16.8b,  v18.8b,  sshll
    MM4X2_BYTE8 v16.16b, v18.16b, sshll2
    MM4X2_BYTE8 v17.8b,  v19.8b,  sshll
    MM4X2_BYTE8 v17.16b, v19.16b, sshll2

    fmla v0.4s, v8.4s,  v20.s[0]
    fmla v1.4s, v9.4s,  v20.s[0]
    fmla v2.4s, v10.4s, v20.s[0]
    fmla v3.4s, v11.4s, v20.s[0]
    fmla v4.4s, v12.4s, v21.s[0]
    fmla v5.4s, v13.4s, v21.s[0]
    fmla v6.4s, v14.4s, v21.s[0]
    fmla v7.4s, v15.4s, v21.s[0]

    subs x16, x16, #1
    b.ne .Lmm4_t4_o2_blk

    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    faddp v1.4s, v1.4s, v1.4s
    faddp s1, v1.2s
    faddp v2.4s, v2.4s, v2.4s
    faddp s2, v2.2s
    faddp v3.4s, v3.4s, v3.4s
    faddp s3, v3.2s
    faddp v4.4s, v4.4s, v4.4s
    faddp s4, v4.2s
    faddp v5.4s, v5.4s, v5.4s
    faddp s5, v5.2s
    faddp v6.4s, v6.4s, v6.4s
    faddp s6, v6.2s
    faddp v7.4s, v7.4s, v7.4s
    faddp s7, v7.2s

    cbz  x1, .Lmm4_t4_o2_store
    ldp  s20, s21, [x1], #8
    fadd s0, s0, s20
    fadd s1, s1, s20
    fadd s2, s2, s20
    fadd s3, s3, s20
    fadd s4, s4, s21
    fadd s5, s5, s21
    fadd s6, s6, s21
    fadd s7, s7, s21

.Lmm4_t4_o2_store:
    mov  x2, x0
    stp  s0, s4, [x2]
    add  x2, x2, x14
    stp  s1, s5, [x2]
    add  x2, x2, x14
    stp  s2, s6, [x2]
    add  x2, x2, x14
    stp  s3, s7, [x2]

    add  x0,  x0,  #8
    mov  x13, x15
    sub  x17, x17, #2
    b    .Lmm4_t4_o2_loop

.Lmm4_t4_o1_check:
    cbz  x17, .Lmm4_t4_next
    mov  x9,  x20
    add  x10, x9,  x28
    add  x11, x10, x28
    add  x12, x11, x28
    movi v0.4s, #0
    movi v1.4s, #0
    movi v2.4s, #0
    movi v3.4s, #0
    mov  x16, x26
.Lmm4_t4_o1_blk:
    ldr  s20, [x13]
    ldr  q22, [x13, #4]
    add  x13, x13, #20
    and  v16.16b, v22.16b, v30.16b
    ushr v17.16b, v22.16b, #4
    sub  v16.16b, v16.16b, v31.16b
    sub  v17.16b, v17.16b, v31.16b
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0
    MM4X1_BYTE8 v16.8b,  sshll
    MM4X1_BYTE8 v16.16b, sshll2
    MM4X1_BYTE8 v17.8b,  sshll
    MM4X1_BYTE8 v17.16b, sshll2
    fmla v0.4s, v8.4s,  v20.s[0]
    fmla v1.4s, v9.4s,  v20.s[0]
    fmla v2.4s, v10.4s, v20.s[0]
    fmla v3.4s, v11.4s, v20.s[0]
    subs x16, x16, #1
    b.ne .Lmm4_t4_o1_blk

    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    faddp v1.4s, v1.4s, v1.4s
    faddp s1, v1.2s
    faddp v2.4s, v2.4s, v2.4s
    faddp s2, v2.2s
    faddp v3.4s, v3.4s, v3.4s
    faddp s3, v3.2s
    cbz  x1, .Lmm4_t4_o1_store
    ldr  s20, [x1]
    fadd s0, s0, s20
    fadd s1, s1, s20
    fadd s2, s2, s20
    fadd s3, s3, s20
.Lmm4_t4_o1_store:
    mov  x2, x0
    str  s0, [x2]
    add  x2, x2, x14
    str  s1, [x2]
    add  x2, x2, x14
    str  s2, [x2]
    add  x2, x2, x14
    str  s3, [x2]

.Lmm4_t4_next:
    add  x20, x20, x28, lsl #2
    add  x19, x19, x14, lsl #2
    sub  x23, x23, #4
    b    .Lmm4_t4_loop

.Lmm4_t1_loop:
    cbz  x23, .Lmm4_done
    mov  x13, x21
    mov  x17, x25
    mov  x0,  x19
    mov  x1,  x22
.Lmm4_t1_o_loop:
    mov  x9, x20
    movi v0.4s, #0
    mov  x16, x26
.Lmm4_t1_blk:
    ldr  s20, [x13]
    ldr  q22, [x13, #4]
    add  x13, x13, #20
    and  v16.16b, v22.16b, v30.16b
    ushr v17.16b, v22.16b, #4
    sub  v16.16b, v16.16b, v31.16b
    sub  v17.16b, v17.16b, v31.16b
    movi v8.4s, #0
    MM1X1_BYTE8 v16.8b,  sshll
    MM1X1_BYTE8 v16.16b, sshll2
    MM1X1_BYTE8 v17.8b,  sshll
    MM1X1_BYTE8 v17.16b, sshll2
    fmla v0.4s, v8.4s, v20.s[0]
    subs x16, x16, #1
    b.ne .Lmm4_t1_blk

    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    cbz  x1, .Lmm4_t1_store
    ldr  s20, [x1], #4
    fadd s0, s0, s20
.Lmm4_t1_store:
    str  s0, [x0], #4
    subs x17, x17, #1
    b.ne .Lmm4_t1_o_loop

    add  x20, x20, x28
    add  x19, x19, x14
    sub  x23, x23, #1
    b    .Lmm4_t1_loop

.Lmm4_done:
    ldp  d14, d15, [sp, #144]
    ldp  d12, d13, [sp, #128]
    ldp  d10, d11, [sp, #112]
    ldp  d8,  d9,  [sp, #96]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp]
    add  sp, sp, #160
.Lmm4_ret_fast:
    ret

#if defined(__APPLE__) || defined(__ARM_FEATURE_DOTPROD)
.arch armv8.2-a+dotprod

/* ============================================================================
 * 9. void maple_nn_quantize_act_q8(
 *        uint8_t*     dst_q8,  // x0 [rows, in_dim/32 * 36]
 *        const float* src_f32, // x1 [rows, in_dim]
 *        size_t       rows,    // x2
 *        size_t       in_dim   // x3 (multiple of 32)
 *    );
 * Quantizes contiguous f32 activations into Q8_0_F32 blocks (f32 scale + 32 i8).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_nn_quantize_act_q8)
ENTRY(maple_nn_quantize_act_q8):
    cbz  x2, .Lqa_done
    lsr  x9, x3, #5                 /* blocks_per_row = in_dim / 32 */
    cbz  x9, .Lqa_done
    mul  x9, x9, x2                 /* total_blocks */
    MOV_F32 s20, 0x42FE0000         /* 127.0f */
    movi v21.4s, #0                 /* 0.0f */
    mvni v22.4s, #126               /* -127 (i32) */
    movi v23.4s, #127               /* +127 (i32) */

.Lqa_blk_loop:
    ldp  q0, q1, [x1], #32
    ldp  q2, q3, [x1], #32
    ldp  q4, q5, [x1], #32
    ldp  q6, q7, [x1], #32

    fabs v16.4s, v0.4s
    fabs v17.4s, v1.4s
    fabs v18.4s, v2.4s
    fabs v19.4s, v3.4s
    fmax v16.4s, v16.4s, v17.4s
    fmax v18.4s, v18.4s, v19.4s
    fmax v16.4s, v16.4s, v18.4s

    fabs v17.4s, v4.4s
    fabs v18.4s, v5.4s
    fabs v19.4s, v6.4s
    fabs v24.4s, v7.4s
    fmax v17.4s, v17.4s, v18.4s
    fmax v19.4s, v19.4s, v24.4s
    fmax v17.4s, v17.4s, v19.4s

    fmax  v16.4s, v16.4s, v17.4s
    fmaxv s16, v16.4s               /* max_abs */

    fcmp  s16, #0.0
    fdiv  s17, s16, s20             /* scale = max_abs / 127.0 */
    fdiv  s18, s20, s16             /* inv_scale = 127.0 / max_abs */
    fcsel s17, s17, s21, gt
    fcsel s18, s18, s21, gt
    str   s17, [x0], #4

    fmul   v0.4s, v0.4s, v18.s[0]
    fmul   v1.4s, v1.4s, v18.s[0]
    fmul   v2.4s, v2.4s, v18.s[0]
    fmul   v3.4s, v3.4s, v18.s[0]
    fcvtas v0.4s, v0.4s
    fcvtas v1.4s, v1.4s
    fcvtas v2.4s, v2.4s
    fcvtas v3.4s, v3.4s
    smax   v0.4s, v0.4s, v22.4s
    smin   v0.4s, v0.4s, v23.4s
    smax   v1.4s, v1.4s, v22.4s
    smin   v1.4s, v1.4s, v23.4s
    smax   v2.4s, v2.4s, v22.4s
    smin   v2.4s, v2.4s, v23.4s
    smax   v3.4s, v3.4s, v22.4s
    smin   v3.4s, v3.4s, v23.4s
    xtn    v0.4h, v0.4s
    xtn2   v0.8h, v1.4s
    xtn    v2.4h, v2.4s
    xtn2   v2.8h, v3.4s
    xtn    v0.8b, v0.8h
    xtn2   v0.16b, v2.8h

    fmul   v4.4s, v4.4s, v18.s[0]
    fmul   v5.4s, v5.4s, v18.s[0]
    fmul   v6.4s, v6.4s, v18.s[0]
    fmul   v7.4s, v7.4s, v18.s[0]
    fcvtas v4.4s, v4.4s
    fcvtas v5.4s, v5.4s
    fcvtas v6.4s, v6.4s
    fcvtas v7.4s, v7.4s
    smax   v4.4s, v4.4s, v22.4s
    smin   v4.4s, v4.4s, v23.4s
    smax   v5.4s, v5.4s, v22.4s
    smin   v5.4s, v5.4s, v23.4s
    smax   v6.4s, v6.4s, v22.4s
    smin   v6.4s, v6.4s, v23.4s
    smax   v7.4s, v7.4s, v22.4s
    smin   v7.4s, v7.4s, v23.4s
    xtn    v4.4h, v4.4s
    xtn2   v4.8h, v5.4s
    xtn    v6.4h, v6.4s
    xtn2   v6.8h, v7.4s
    xtn    v4.8b, v4.8h
    xtn2   v4.16b, v6.8h

    stp    q0, q4, [x0], #32
    subs   x9, x9, #1
    b.ne   .Lqa_blk_loop
.Lqa_done:
    ret

/* ============================================================================
 * 10. void maple_nn_q8_q8_matmul_f32(
 *         float*         out_f32,   // x0 [seq_len, out_dim]
 *         const uint8_t* act_q8,    // x1 [seq_len, in_dim/32 * 36]
 *         const uint8_t* weight_q8, // x2 [out_dim, in_dim/32 * 36]
 *         const float*   bias_f32,  // x3 [out_dim] (nullable)
 *         size_t         seq_len,   // x4
 *         size_t         in_dim,    // x5 (multiple of 32)
 *         size_t         out_dim    // x6
 *     );
 * ARMv8.2-A+DotProd SDOT kernel, tiled 4 output rows (outer) x 4 tokens (inner)
 * (with 4x1 and 1x1 tails). Keeps 4 weight rows resident in L1d across all token
 * tiles, uses offset loads + tree-merged weight scales to avoid serial chains,
 * and reduces 4 output rows together via ADDP -> SCVTF -> FMUL -> FMLA.
 * ============================================================================ */
.macro QQ_LOAD_W4
    ldur s24, [x4, #-4]
    ldp  q16, q17, [x4]
    add  x4, x4, #36
    ldur s14, [x5, #-4]
    ldp  q18, q19, [x5]
    add  x5, x5, #36
    ldur s15, [x6, #-4]
    ldp  q20, q21, [x6]
    add  x6, x6, #36
    ldur s27, [x7, #-4]
    ldp  q22, q23, [x7]
    add  x7, x7, #36
    ins  v24.s[1], v14.s[0]
    ins  v15.s[1], v27.s[0]
    ins  v24.d[1], v15.d[0]
.endm

.p2align 2
.globl ENTRY(maple_nn_q8_q8_matmul_f32)
ENTRY(maple_nn_q8_q8_matmul_f32):
    cbz  x4, .Lqq_ret_fast
    lsr  x9, x5, #5                 /* blocks_per_row = in_dim / 32 */
    cbz  x9, .Lqq_ret_fast
    cbz  x6, .Lqq_ret_fast

    sub  sp, sp, #160
    stp  x29, x30, [sp]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    mov  x29, sp

    mov  x19, x0                    /* out_col_ptr */
    mov  x20, x1                    /* act_q8 base */
    mov  x21, x2                    /* w_ptr0 */
    mov  x22, x3                    /* bias_ptr (nullable) */
    mov  x23, x4                    /* seq_len */
    mov  x24, x6                    /* o_rem = out_dim */
    mov  x25, x9                    /* blocks_per_row */
    lsl  x26, x9, #5
    add  x26, x26, x9, lsl #2       /* row_bytes = blocks_per_row * 36 */
    lsl  x27, x6, #2                /* out_row_bytes = out_dim * 4 */

.Lqq_o4_loop:
    cmp  x24, #4
    b.lo .Lqq_o1_loop

    mov  x0, x21                    /* w0 base */
    mov  x1, x20                    /* a_base */
    mov  x2, x19                    /* out_cur */
    mov  x3, x23                    /* t_rem */

.Lqq_t4_loop:
    cmp  x3, #4
    b.lo .Lqq_t1_o4_loop

    cbz  x22, .Lqq_t4_nobias
    ld1  {v0.4s}, [x22]
    b    .Lqq_t4_bias_ok
.Lqq_t4_nobias:
    movi v0.4s, #0
.Lqq_t4_bias_ok:
    mov  v1.16b, v0.16b
    mov  v2.16b, v0.16b
    mov  v3.16b, v0.16b

    add  x4, x0, #4
    add  x5, x4, x26
    add  x6, x5, x26
    add  x7, x6, x26
    add  x9, x1, #4
    add  x10, x9,  x26
    add  x11, x10, x26
    add  x12, x11, x26
    mov  x28, x25

.Lqq_t4_o4_blk:
    /* Load 4 weight scales into 4 independent regs & 4x32B weights (zero pointer chaining). */
    ldur s24, [x4, #-4]
    ldp  q16, q17, [x4]
    add  x4, x4, #36
    ldur s14, [x5, #-4]
    ldp  q18, q19, [x5]
    add  x5, x5, #36
    ldur s15, [x6, #-4]
    ldp  q20, q21, [x6]
    add  x6, x6, #36
    ldur s27, [x7, #-4]
    ldp  q22, q23, [x7]
    add  x7, x7, #36

    /* Load token 0 & token 1 activations + scales */
    ldur s12, [x9, #-4]
    ldp  q25, q26, [x9]
    add  x9, x9, #36
    ldur s13, [x10, #-4]
    ldp  q4,  q5,  [x10]
    add  x10, x10, #36

    /* Tree-merge 4 weight scales into v24.4s in parallel with sdot zeroing */
    ins  v24.s[1], v14.s[0]
    ins  v15.s[1], v27.s[0]
    movi v28.4s, #0
    movi v29.4s, #0
    movi v30.4s, #0
    movi v31.4s, #0
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0
    ins  v24.d[1], v15.d[0]

    /* Interleaved token 0 & token 1 SDOTs */
    sdot v28.4s, v25.16b, v16.16b
    sdot v8.4s,  v4.16b,  v16.16b
    sdot v29.4s, v25.16b, v18.16b
    sdot v9.4s,  v4.16b,  v18.16b
    sdot v30.4s, v25.16b, v20.16b
    sdot v10.4s, v4.16b,  v20.16b
    sdot v31.4s, v25.16b, v22.16b
    sdot v11.4s, v4.16b,  v22.16b

    fmul v27.4s, v24.4s, v12.s[0]
    fmul v6.4s,  v24.4s, v13.s[0]

    sdot v28.4s, v26.16b, v17.16b
    sdot v8.4s,  v5.16b,  v17.16b
    sdot v29.4s, v26.16b, v19.16b
    sdot v9.4s,  v5.16b,  v19.16b
    sdot v30.4s, v26.16b, v21.16b
    sdot v10.4s, v5.16b,  v21.16b
    sdot v31.4s, v26.16b, v23.16b
    sdot v11.4s, v5.16b,  v23.16b

    /* Preload token 2 & token 3 while reducing token 0 & token 1 */
    addp  v28.4s, v28.4s, v29.4s
    addp  v30.4s, v30.4s, v31.4s
    addp  v8.4s,  v8.4s,  v9.4s
    addp  v10.4s, v10.4s, v11.4s
    ldur  s12, [x11, #-4]
    ldp   q25, q26, [x11]
    add   x11, x11, #36
    ldur  s13, [x12, #-4]
    ldp   q4,  q5,  [x12]
    add   x12, x12, #36
    addp  v28.4s, v28.4s, v30.4s
    addp  v8.4s,  v8.4s,  v10.4s
    scvtf v28.4s, v28.4s
    scvtf v8.4s,  v8.4s
    fmla  v0.4s, v28.4s, v27.4s
    fmla  v1.4s, v8.4s,  v6.4s

    movi v28.4s, #0
    movi v29.4s, #0
    movi v30.4s, #0
    movi v31.4s, #0
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0

    fmul v27.4s, v24.4s, v12.s[0]
    fmul v6.4s,  v24.4s, v13.s[0]

    sdot v28.4s, v25.16b, v16.16b
    sdot v8.4s,  v4.16b,  v16.16b
    sdot v29.4s, v25.16b, v18.16b
    sdot v9.4s,  v4.16b,  v18.16b
    sdot v30.4s, v25.16b, v20.16b
    sdot v10.4s, v4.16b,  v20.16b
    sdot v31.4s, v25.16b, v22.16b
    sdot v11.4s, v4.16b,  v22.16b

    sdot v28.4s, v26.16b, v17.16b
    sdot v8.4s,  v5.16b,  v17.16b
    sdot v29.4s, v26.16b, v19.16b
    sdot v9.4s,  v5.16b,  v19.16b
    sdot v30.4s, v26.16b, v21.16b
    sdot v10.4s, v5.16b,  v21.16b
    sdot v31.4s, v26.16b, v23.16b
    sdot v11.4s, v5.16b,  v23.16b

    addp  v28.4s, v28.4s, v29.4s
    addp  v30.4s, v30.4s, v31.4s
    addp  v8.4s,  v8.4s,  v9.4s
    addp  v10.4s, v10.4s, v11.4s
    addp  v28.4s, v28.4s, v30.4s
    addp  v8.4s,  v8.4s,  v10.4s
    scvtf v28.4s, v28.4s
    scvtf v8.4s,  v8.4s
    fmla  v2.4s, v28.4s, v27.4s
    fmla  v3.4s, v8.4s,  v6.4s

    subs x28, x28, #1
    b.ne .Lqq_t4_o4_blk

    mov  x16, x2
    st1  {v0.4s}, [x16]
    add  x16, x16, x27
    st1  {v1.4s}, [x16]
    add  x16, x16, x27
    st1  {v2.4s}, [x16]
    add  x16, x16, x27
    st1  {v3.4s}, [x16]

    add  x1, x1, x26, lsl #2        /* a_base += 4 * row_bytes */
    add  x2, x2, x27, lsl #2        /* out_cur += 4 * out_row_bytes */
    sub  x3, x3, #4
    b    .Lqq_t4_loop

.Lqq_t1_o4_loop:
    cbz  x3, .Lqq_o4_next

    cbz  x22, .Lqq_t1_o4_nobias
    ld1  {v0.4s}, [x22]
    b    .Lqq_t1_o4_bias_ok
.Lqq_t1_o4_nobias:
    movi v0.4s, #0
.Lqq_t1_o4_bias_ok:
    add  x4, x0, #4
    add  x5, x4, x26
    add  x6, x5, x26
    add  x7, x6, x26
    add  x9, x1, #4
    mov  x28, x25

.Lqq_t1_o4_blk:
    QQ_LOAD_W4
    ldur s27, [x9, #-4]
    ldp  q25, q26, [x9]
    add  x9, x9, #36
    movi v28.4s, #0
    movi v29.4s, #0
    movi v30.4s, #0
    movi v31.4s, #0
    fmul v27.4s, v24.4s, v27.s[0]

    sdot v28.4s, v25.16b, v16.16b
    sdot v29.4s, v25.16b, v18.16b
    sdot v30.4s, v25.16b, v20.16b
    sdot v31.4s, v25.16b, v22.16b
    sdot v28.4s, v26.16b, v17.16b
    sdot v29.4s, v26.16b, v19.16b
    sdot v30.4s, v26.16b, v21.16b
    sdot v31.4s, v26.16b, v23.16b

    addp  v28.4s, v28.4s, v29.4s
    addp  v30.4s, v30.4s, v31.4s
    addp  v28.4s, v28.4s, v30.4s
    scvtf v28.4s, v28.4s
    fmla  v0.4s, v28.4s, v27.4s

    subs x28, x28, #1
    b.ne .Lqq_t1_o4_blk

    st1  {v0.4s}, [x2]
    add  x1, x1, x26
    add  x2, x2, x27
    sub  x3, x3, #1
    b    .Lqq_t1_o4_loop

.Lqq_o4_next:
    cbz  x22, .Lqq_o4_adv_ptr
    add  x22, x22, #16
.Lqq_o4_adv_ptr:
    add  x21, x21, x26, lsl #2      /* w_ptr0 += 4 * row_bytes */
    add  x19, x19, #16              /* out_col_ptr += 4 floats */
    sub  x24, x24, #4
    b    .Lqq_o4_loop

.Lqq_o1_loop:
    cbz  x24, .Lqq_done
    cbz  x22, .Lqq_o1_nobias
    ldr  s15, [x22], #4
    b    .Lqq_o1_bias_ready
.Lqq_o1_nobias:
    fmov s15, wzr
.Lqq_o1_bias_ready:

    mov  x15, x20
    mov  x14, x19
    mov  x28, x23
.Lqq_t1_o1_loop:
    mov  x4, x21
    mov  x9, x15
    fmov s0, s15
    mov  x16, x25
.Lqq_t1_o1_blk:
    ldr   s24, [x4], #4
    ldp   q16, q17, [x4], #32
    ldr   s27, [x9], #4
    ldp   q25, q26, [x9], #32
    movi  v28.4s, #0
    sdot  v28.4s, v25.16b, v16.16b
    sdot  v28.4s, v26.16b, v17.16b
    addv  s28, v28.4s
    scvtf s28, s28
    fmul  s27, s24, s27
    fmadd s0, s28, s27, s0
    subs  x16, x16, #1
    b.ne  .Lqq_t1_o1_blk

    str  s0, [x14]
    add  x15, x15, x26
    add  x14, x14, x27
    subs x28, x28, #1
    b.ne .Lqq_t1_o1_loop

    add  x21, x21, x26
    add  x19, x19, #4
    sub  x24, x24, #1
    b    .Lqq_o1_loop

.Lqq_done:
    ldp  d14, d15, [sp, #144]
    ldp  d12, d13, [sp, #128]
    ldp  d10, d11, [sp, #112]
    ldp  d8,  d9,  [sp, #96]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp]
    add  sp, sp, #160
.Lqq_ret_fast:
    ret

/* ============================================================================
 * 11. void maple_nn_q4_q8_matmul_f32(
 *         float*         out_f32,   // x0 [seq_len, out_dim]
 *         const uint8_t* act_q8,    // x1 [seq_len, in_dim/32 * 36]
 *         const uint8_t* weight_q4, // x2 [out_dim, in_dim/32 * 20]
 *         const float*   bias_f32,  // x3 [out_dim] (nullable)
 *         size_t         seq_len,   // x4
 *         size_t         in_dim,    // x5 (multiple of 32)
 *         size_t         out_dim    // x6
 *     );
 * ARMv8.2-A+DotProd SDOT kernel for Q4_0 weights x Q8_0 activations.
 * Keeps v14 = 0x0F, v15 = 0x08 across the function; 4x4 tiled hot loop.
 * ============================================================================ */
.macro QQ4_LOAD_W4
    ldur s24, [x4, #-4]
    ldr  q16, [x4]
    add  x4, x4, #20
    ldur s25, [x5, #-4]
    ldr  q18, [x5]
    add  x5, x5, #20
    ldur s26, [x6, #-4]
    ldr  q20, [x6]
    add  x6, x6, #20
    ldur s27, [x7, #-4]
    ldr  q22, [x7]
    add  x7, x7, #20
    ins  v24.s[1], v25.s[0]
    ins  v26.s[1], v27.s[0]
    ins  v24.d[1], v26.d[0]
    ushr v17.16b, v16.16b, #4
    and  v16.16b, v16.16b, v14.16b
    sub  v17.16b, v17.16b, v15.16b
    sub  v16.16b, v16.16b, v15.16b
    ushr v19.16b, v18.16b, #4
    and  v18.16b, v18.16b, v14.16b
    sub  v19.16b, v19.16b, v15.16b
    sub  v18.16b, v18.16b, v15.16b
    ushr v21.16b, v20.16b, #4
    and  v20.16b, v20.16b, v14.16b
    sub  v21.16b, v21.16b, v15.16b
    sub  v20.16b, v20.16b, v15.16b
    ushr v23.16b, v22.16b, #4
    and  v22.16b, v22.16b, v14.16b
    sub  v23.16b, v23.16b, v15.16b
    sub  v22.16b, v22.16b, v15.16b
.endm

.p2align 2
.globl ENTRY(maple_nn_q4_q8_matmul_f32)
ENTRY(maple_nn_q4_q8_matmul_f32):
    cbz  x4, .Lqq4_ret_fast
    lsr  x9, x5, #5                 /* blocks_per_row = in_dim / 32 */
    cbz  x9, .Lqq4_ret_fast
    cbz  x6, .Lqq4_ret_fast

    sub  sp, sp, #160
    stp  x29, x30, [sp]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    mov  x29, sp

    mov  x19, x0                    /* out_col_ptr */
    mov  x20, x1                    /* act_q8 base */
    mov  x21, x2                    /* w_ptr0 */
    mov  x22, x3                    /* bias_ptr (nullable) */
    mov  x23, x4                    /* seq_len */
    mov  x24, x6                    /* o_rem = out_dim */
    mov  x25, x9                    /* blocks_per_row */
    lsl  x26, x9, #4
    add  x26, x26, x9, lsl #2       /* w_row_bytes = blocks_per_row * 20 */
    lsl  x28, x9, #5
    add  x28, x28, x9, lsl #2       /* a_row_bytes = blocks_per_row * 36 */
    lsl  x27, x6, #2                /* out_row_bytes = out_dim * 4 */
    movi v14.16b, #0x0f
    movi v15.16b, #0x08

.Lqq4_o4_loop:
    cmp  x24, #4
    b.lo .Lqq4_o1_loop

    mov  x0, x21                    /* w0 base */
    mov  x1, x20                    /* a_base */
    mov  x2, x19                    /* out_cur */
    mov  x3, x23                    /* t_rem */

.Lqq4_t4_loop:
    cmp  x3, #4
    b.lo .Lqq4_t1_o4_loop

    cbz  x22, .Lqq4_t4_nobias
    ld1  {v0.4s}, [x22]
    b    .Lqq4_t4_bias_ok
.Lqq4_t4_nobias:
    movi v0.4s, #0
.Lqq4_t4_bias_ok:
    mov  v1.16b, v0.16b
    mov  v2.16b, v0.16b
    mov  v3.16b, v0.16b

    add  x4, x0, #4
    add  x5, x4, x26
    add  x6, x5, x26
    add  x7, x6, x26
    add  x9, x1, #4
    add  x10, x9,  x28
    add  x11, x10, x28
    add  x12, x11, x28
    mov  x16, x25

.Lqq4_t4_o4_blk:
    QQ4_LOAD_W4

    ldur s12, [x9, #-4]
    ldp  q25, q26, [x9]
    add  x9, x9, #36
    ldur s13, [x10, #-4]
    ldp  q4,  q5,  [x10]
    add  x10, x10, #36

    movi v28.4s, #0
    movi v29.4s, #0
    movi v30.4s, #0
    movi v31.4s, #0
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0

    sdot v28.4s, v25.16b, v16.16b
    sdot v8.4s,  v4.16b,  v16.16b
    sdot v29.4s, v25.16b, v18.16b
    sdot v9.4s,  v4.16b,  v18.16b
    sdot v30.4s, v25.16b, v20.16b
    sdot v10.4s, v4.16b,  v20.16b
    sdot v31.4s, v25.16b, v22.16b
    sdot v11.4s, v4.16b,  v22.16b

    fmul v27.4s, v24.4s, v12.s[0]
    fmul v6.4s,  v24.4s, v13.s[0]

    sdot v28.4s, v26.16b, v17.16b
    sdot v8.4s,  v5.16b,  v17.16b
    sdot v29.4s, v26.16b, v19.16b
    sdot v9.4s,  v5.16b,  v19.16b
    sdot v30.4s, v26.16b, v21.16b
    sdot v10.4s, v5.16b,  v21.16b
    sdot v31.4s, v26.16b, v23.16b
    sdot v11.4s, v5.16b,  v23.16b

    addp  v28.4s, v28.4s, v29.4s
    addp  v30.4s, v30.4s, v31.4s
    addp  v8.4s,  v8.4s,  v9.4s
    addp  v10.4s, v10.4s, v11.4s
    ldur  s12, [x11, #-4]
    ldp   q25, q26, [x11]
    add   x11, x11, #36
    ldur  s13, [x12, #-4]
    ldp   q4,  q5,  [x12]
    add   x12, x12, #36
    addp  v28.4s, v28.4s, v30.4s
    addp  v8.4s,  v8.4s,  v10.4s
    scvtf v28.4s, v28.4s
    scvtf v8.4s,  v8.4s
    fmla  v0.4s, v28.4s, v27.4s
    fmla  v1.4s, v8.4s,  v6.4s

    movi v28.4s, #0
    movi v29.4s, #0
    movi v30.4s, #0
    movi v31.4s, #0
    movi v8.4s,  #0
    movi v9.4s,  #0
    movi v10.4s, #0
    movi v11.4s, #0

    fmul v27.4s, v24.4s, v12.s[0]
    fmul v6.4s,  v24.4s, v13.s[0]

    sdot v28.4s, v25.16b, v16.16b
    sdot v8.4s,  v4.16b,  v16.16b
    sdot v29.4s, v25.16b, v18.16b
    sdot v9.4s,  v4.16b,  v18.16b
    sdot v30.4s, v25.16b, v20.16b
    sdot v10.4s, v4.16b,  v20.16b
    sdot v31.4s, v25.16b, v22.16b
    sdot v11.4s, v4.16b,  v22.16b

    sdot v28.4s, v26.16b, v17.16b
    sdot v8.4s,  v5.16b,  v17.16b
    sdot v29.4s, v26.16b, v19.16b
    sdot v9.4s,  v5.16b,  v19.16b
    sdot v30.4s, v26.16b, v21.16b
    sdot v10.4s, v5.16b,  v21.16b
    sdot v31.4s, v26.16b, v23.16b
    sdot v11.4s, v5.16b,  v23.16b

    addp  v28.4s, v28.4s, v29.4s
    addp  v30.4s, v30.4s, v31.4s
    addp  v8.4s,  v8.4s,  v9.4s
    addp  v10.4s, v10.4s, v11.4s
    addp  v28.4s, v28.4s, v30.4s
    addp  v8.4s,  v8.4s,  v10.4s
    scvtf v28.4s, v28.4s
    scvtf v8.4s,  v8.4s
    fmla  v2.4s, v28.4s, v27.4s
    fmla  v3.4s, v8.4s,  v6.4s

    subs x16, x16, #1
    b.ne .Lqq4_t4_o4_blk

    mov  x16, x2
    st1  {v0.4s}, [x16]
    add  x16, x16, x27
    st1  {v1.4s}, [x16]
    add  x16, x16, x27
    st1  {v2.4s}, [x16]
    add  x16, x16, x27
    st1  {v3.4s}, [x16]

    add  x1, x1, x28, lsl #2        /* a_base += 4 * a_row_bytes */
    add  x2, x2, x27, lsl #2        /* out_cur += 4 * out_row_bytes */
    sub  x3, x3, #4
    b    .Lqq4_t4_loop

.Lqq4_t1_o4_loop:
    cbz  x3, .Lqq4_o4_next

    cbz  x22, .Lqq4_t1_o4_nobias
    ld1  {v0.4s}, [x22]
    b    .Lqq4_t1_o4_bias_ok
.Lqq4_t1_o4_nobias:
    movi v0.4s, #0
.Lqq4_t1_o4_bias_ok:
    add  x4, x0, #4
    add  x5, x4, x26
    add  x6, x5, x26
    add  x7, x6, x26
    add  x9, x1, #4
    mov  x16, x25

.Lqq4_t1_o4_blk:
    QQ4_LOAD_W4
    ldur s27, [x9, #-4]
    ldp  q25, q26, [x9]
    add  x9, x9, #36
    movi v28.4s, #0
    movi v29.4s, #0
    movi v30.4s, #0
    movi v31.4s, #0
    fmul v27.4s, v24.4s, v27.s[0]

    sdot v28.4s, v25.16b, v16.16b
    sdot v29.4s, v25.16b, v18.16b
    sdot v30.4s, v25.16b, v20.16b
    sdot v31.4s, v25.16b, v22.16b
    sdot v28.4s, v26.16b, v17.16b
    sdot v29.4s, v26.16b, v19.16b
    sdot v30.4s, v26.16b, v21.16b
    sdot v31.4s, v26.16b, v23.16b

    addp  v28.4s, v28.4s, v29.4s
    addp  v30.4s, v30.4s, v31.4s
    addp  v28.4s, v28.4s, v30.4s
    scvtf v28.4s, v28.4s
    fmla  v0.4s, v28.4s, v27.4s

    subs x16, x16, #1
    b.ne .Lqq4_t1_o4_blk

    st1  {v0.4s}, [x2]
    add  x1, x1, x28
    add  x2, x2, x27
    sub  x3, x3, #1
    b    .Lqq4_t1_o4_loop

.Lqq4_o4_next:
    cbz  x22, .Lqq4_o4_adv_ptr
    add  x22, x22, #16
.Lqq4_o4_adv_ptr:
    add  x21, x21, x26, lsl #2      /* w_ptr0 += 4 * w_row_bytes */
    add  x19, x19, #16              /* out_col_ptr += 4 floats */
    sub  x24, x24, #4
    b    .Lqq4_o4_loop

.Lqq4_o1_loop:
    cbz  x24, .Lqq4_done
    cbz  x22, .Lqq4_o1_nobias
    ldr  s6, [x22], #4
    b    .Lqq4_o1_bias_ready
.Lqq4_o1_nobias:
    fmov s6, wzr
.Lqq4_o1_bias_ready:

    mov  x15, x20
    mov  x14, x19
    mov  x17, x23
.Lqq4_t1_o1_loop:
    mov  x4, x21
    mov  x9, x15
    fmov s0, s6
    mov  x16, x25
.Lqq4_t1_o1_blk:
    ldr   s24, [x4]
    ldr   q18, [x4, #4]
    add   x4, x4, #20
    and   v16.16b, v18.16b, v14.16b
    ushr  v17.16b, v18.16b, #4
    sub   v16.16b, v16.16b, v15.16b
    sub   v17.16b, v17.16b, v15.16b
    ldr   s27, [x9], #4
    ldp   q25, q26, [x9], #32
    movi  v28.4s, #0
    sdot  v28.4s, v25.16b, v16.16b
    sdot  v28.4s, v26.16b, v17.16b
    addv  s28, v28.4s
    scvtf s28, s28
    fmul  s27, s24, s27
    fmadd s0, s28, s27, s0
    subs  x16, x16, #1
    b.ne  .Lqq4_t1_o1_blk

    str  s0, [x14]
    add  x15, x15, x28
    add  x14, x14, x27
    subs x17, x17, #1
    b.ne .Lqq4_t1_o1_loop

    add  x21, x21, x26
    add  x19, x19, #4
    sub  x24, x24, #1
    b    .Lqq4_o1_loop

.Lqq4_done:
    ldp  d14, d15, [sp, #144]
    ldp  d12, d13, [sp, #128]
    ldp  d10, d11, [sp, #112]
    ldp  d8,  d9,  [sp, #96]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp]
    add  sp, sp, #160
.Lqq4_ret_fast:
    ret
#endif

#if defined(__APPLE__) || defined(__ARM_FEATURE_MATMUL_INT8)
.arch armv8.6-a+i8mm

/* ============================================================================
 * 12. void maple_nn_quantize_act_q8_i8mm(
 *         uint8_t*     dst_pair, // x0 [ceil(rows/2), in_dim/32 * 72]
 *         const float* src_f32,  // x1 [rows, in_dim]
 *         size_t       rows,     // x2
 *         size_t       in_dim    // x3 (multiple of 32)
 *     );
 * Quantizes pairs of f32 activation rows directly into SMMLA-native 2x8 layout:
 *   { scale0: f32, scale1: f32, [t0[0..7], t1[0..7]], [t0[8..15], t1[8..15]],
 *     [t0[16..23], t1[16..23]], [t0[24..31], t1[24..31]] }  (72 bytes/pair/block).
 * Odd trailing row pairs with zeroed partner and scale1 = 0.0f.
 * Uses only caller-saved registers (v8..v15 untouched).
 * ============================================================================ */
.macro I8MM_QUANT_ROW ptr, sc_reg, out_lo, out_hi
    ldp    q0, q1, [\ptr], #32
    ldp    q2, q3, [\ptr], #32
    ldp    q4, q5, [\ptr], #32
    ldp    q6, q7, [\ptr], #32

    fabs   v16.4s, v0.4s
    fabs   v17.4s, v1.4s
    fabs   v18.4s, v2.4s
    fabs   v19.4s, v3.4s
    fmax   v16.4s, v16.4s, v17.4s
    fmax   v18.4s, v18.4s, v19.4s
    fmax   v16.4s, v16.4s, v18.4s

    fabs   v17.4s, v4.4s
    fabs   v18.4s, v5.4s
    fabs   v19.4s, v6.4s
    fabs   v24.4s, v7.4s
    fmax   v17.4s, v17.4s, v18.4s
    fmax   v19.4s, v19.4s, v24.4s
    fmax   v17.4s, v17.4s, v19.4s

    fmax   v16.4s, v16.4s, v17.4s
    fmaxv  s16, v16.4s

    fcmp   s16, #0.0
    fdiv   \sc_reg, s16, s20
    fdiv   s18, s20, s16
    fcsel  \sc_reg, \sc_reg, s21, gt
    fcsel  s18, s18, s21, gt

    fmul   v0.4s, v0.4s, v18.s[0]
    fmul   v1.4s, v1.4s, v18.s[0]
    fmul   v2.4s, v2.4s, v18.s[0]
    fmul   v3.4s, v3.4s, v18.s[0]
    fcvtas v0.4s, v0.4s
    fcvtas v1.4s, v1.4s
    fcvtas v2.4s, v2.4s
    fcvtas v3.4s, v3.4s
    smax   v0.4s, v0.4s, v22.4s
    smin   v0.4s, v0.4s, v23.4s
    smax   v1.4s, v1.4s, v22.4s
    smin   v1.4s, v1.4s, v23.4s
    smax   v2.4s, v2.4s, v22.4s
    smin   v2.4s, v2.4s, v23.4s
    smax   v3.4s, v3.4s, v22.4s
    smin   v3.4s, v3.4s, v23.4s
    xtn    v0.4h, v0.4s
    xtn2   v0.8h, v1.4s
    xtn    v2.4h, v2.4s
    xtn2   v2.8h, v3.4s
    xtn    \out_lo\().8b, v0.8h
    xtn2   \out_lo\().16b, v2.8h

    fmul   v4.4s, v4.4s, v18.s[0]
    fmul   v5.4s, v5.4s, v18.s[0]
    fmul   v6.4s, v6.4s, v18.s[0]
    fmul   v7.4s, v7.4s, v18.s[0]
    fcvtas v4.4s, v4.4s
    fcvtas v5.4s, v5.4s
    fcvtas v6.4s, v6.4s
    fcvtas v7.4s, v7.4s
    smax   v4.4s, v4.4s, v22.4s
    smin   v4.4s, v4.4s, v23.4s
    smax   v5.4s, v5.4s, v22.4s
    smin   v5.4s, v5.4s, v23.4s
    smax   v6.4s, v6.4s, v22.4s
    smin   v6.4s, v6.4s, v23.4s
    smax   v7.4s, v7.4s, v22.4s
    smin   v7.4s, v7.4s, v23.4s
    xtn    v4.4h, v4.4s
    xtn2   v4.8h, v5.4s
    xtn    v6.4h, v6.4s
    xtn2   v6.8h, v7.4s
    xtn    \out_hi\().8b, v4.8h
    xtn2   \out_hi\().16b, v6.8h
.endm

.p2align 2
.globl ENTRY(maple_nn_quantize_act_q8_i8mm)
ENTRY(maple_nn_quantize_act_q8_i8mm):
    cbz  x2, .Lqi_done
    lsr  x9, x3, #5                 /* blocks_per_row = in_dim / 32 */
    cbz  x9, .Lqi_done
    lsl  x10, x3, #2                /* src_row_bytes = in_dim * 4 */
    MOV_F32 s20, 0x42FE0000         /* 127.0f */
    movi v21.4s, #0                 /* 0.0f */
    mvni v22.4s, #126               /* -127 (i32) */
    movi v23.4s, #127               /* +127 (i32) */

.Lqi_pair_loop:
    cmp  x2, #2
    b.lo .Lqi_odd_check
    add  x4, x1, x10                /* src row 1 */
    mov  x11, x9                    /* b_cnt */
.Lqi_pair_blk:
    I8MM_QUANT_ROW x1, s29, v25, v26
    I8MM_QUANT_ROW x4, s30, v27, v28
    stp  s29, s30, [x0], #8
    zip1 v0.2d, v25.2d, v27.2d
    zip2 v1.2d, v25.2d, v27.2d
    zip1 v2.2d, v26.2d, v28.2d
    zip2 v3.2d, v26.2d, v28.2d
    stp  q0, q1, [x0], #32
    stp  q2, q3, [x0], #32
    subs x11, x11, #1
    b.ne .Lqi_pair_blk

    mov  x1, x4                     /* advance src to row + 2 */
    sub  x2, x2, #2
    b    .Lqi_pair_loop

.Lqi_odd_check:
    cbz  x2, .Lqi_done
    movi v27.16b, #0
    movi v28.16b, #0
    fmov s30, wzr
    mov  x11, x9
.Lqi_odd_blk:
    I8MM_QUANT_ROW x1, s29, v25, v26
    stp  s29, s30, [x0], #8
    zip1 v0.2d, v25.2d, v27.2d
    zip2 v1.2d, v25.2d, v27.2d
    zip1 v2.2d, v26.2d, v28.2d
    zip2 v3.2d, v26.2d, v28.2d
    stp  q0, q1, [x0], #32
    stp  q2, q3, [x0], #32
    subs x11, x11, #1
    b.ne .Lqi_odd_blk
.Lqi_done:
    ret

/* ============================================================================
 * Shared ARMv8.6-A+I8MM SMMLA MatMul macro (4 output rows x 8 tokens inner tile,
 * 4x2 pair tail, and 1x2 pair tail). Parameter is_q4: 1 for Q4_0 (20B/blk), 0 for Q8_0 (36B/blk).
 * ============================================================================ */
.macro SMMLA_LOAD_W4 is_q4
.if \is_q4
    ldur s8,  [x4, #-4]
    ldur s28, [x5, #-4]
    ldur s9,  [x6, #-4]
    ldur s29, [x7, #-4]
    ldr  q24, [x4]
    add  x4, x4, #20
    ldr  q25, [x5]
    add  x5, x5, #20
    ldr  q26, [x6]
    add  x6, x6, #20
    ldr  q27, [x7]
    add  x7, x7, #20
    ins  v8.s[1], v28.s[0]
    ins  v9.s[1], v29.s[0]
    ins  v8.d[1], v8.d[0]
    ins  v9.d[1], v9.d[0]
    ushr v29.16b, v24.16b, #4
    and  v28.16b, v24.16b, v10.16b
    sub  v29.16b, v29.16b, v11.16b
    sub  v28.16b, v28.16b, v11.16b
    ushr v31.16b, v25.16b, #4
    and  v30.16b, v25.16b, v10.16b
    sub  v31.16b, v31.16b, v11.16b
    sub  v30.16b, v30.16b, v11.16b
    zip1 v16.2d, v28.2d, v30.2d
    zip2 v17.2d, v28.2d, v30.2d
    zip1 v18.2d, v29.2d, v31.2d
    zip2 v19.2d, v29.2d, v31.2d
    ushr v29.16b, v26.16b, #4
    and  v28.16b, v26.16b, v10.16b
    sub  v29.16b, v29.16b, v11.16b
    sub  v28.16b, v28.16b, v11.16b
    ushr v31.16b, v27.16b, #4
    and  v30.16b, v27.16b, v10.16b
    sub  v31.16b, v31.16b, v11.16b
    sub  v30.16b, v30.16b, v11.16b
    zip1 v20.2d, v28.2d, v30.2d
    zip2 v21.2d, v28.2d, v30.2d
    zip1 v22.2d, v29.2d, v31.2d
    zip2 v23.2d, v29.2d, v31.2d
.else
    ldur s8,  [x4, #-4]
    ldp  q28, q29, [x4]
    add  x4, x4, #36
    ldur s24, [x5, #-4]
    ldp  q30, q31, [x5]
    add  x5, x5, #36
    zip1 v16.2d, v28.2d, v30.2d
    zip2 v17.2d, v28.2d, v30.2d
    zip1 v18.2d, v29.2d, v31.2d
    zip2 v19.2d, v29.2d, v31.2d
    ins  v8.s[1], v24.s[0]
    ins  v8.d[1], v8.d[0]
    ldur s9,  [x6, #-4]
    ldp  q28, q29, [x6]
    add  x6, x6, #36
    ldur s24, [x7, #-4]
    ldp  q30, q31, [x7]
    add  x7, x7, #36
    zip1 v20.2d, v28.2d, v30.2d
    zip2 v21.2d, v28.2d, v30.2d
    zip1 v22.2d, v29.2d, v31.2d
    zip2 v23.2d, v29.2d, v31.2d
    ins  v9.s[1], v24.s[0]
    ins  v9.d[1], v9.d[0]
.endif
.endm

.macro SMMLA_PAIR_STEP aptr, out01, out23, acc01, acc23
    ldur  d28, [\aptr, #-8]
    ldp   q24, q25, [\aptr]
    ldp   q26, q27, [\aptr, #32]
    add   \aptr, \aptr, #72
    movi  \acc01\().4s, #0
    movi  \acc23\().4s, #0
    zip1  v28.4s, v28.4s, v28.4s
    smmla \acc01\().4s, v24.16b, v16.16b
    smmla \acc23\().4s, v24.16b, v20.16b
    smmla \acc01\().4s, v25.16b, v17.16b
    smmla \acc23\().4s, v25.16b, v21.16b
    fmul  v29.4s, v8.4s, v28.4s
    fmul  v30.4s, v9.4s, v28.4s
    smmla \acc01\().4s, v26.16b, v18.16b
    smmla \acc23\().4s, v26.16b, v22.16b
    smmla \acc01\().4s, v27.16b, v19.16b
    smmla \acc23\().4s, v27.16b, v23.16b
    scvtf \acc01\().4s, \acc01\().4s
    scvtf \acc23\().4s, \acc23\().4s
    fmla  \out01\().4s, \acc01\().4s, v29.4s
    fmla  \out23\().4s, \acc23\().4s, v30.4s
.endm

.macro SMMLA_PAIR2 ap0, ap1, out0, out1, out2, out3
    ldur  d28, [\ap0, #-8]
    ldp   q24, q25, [\ap0]
    ldp   q26, q27, [\ap0, #32]
    add   \ap0, \ap0, #72
    movi  v12.4s, #0
    movi  v13.4s, #0
    zip1  v28.4s, v28.4s, v28.4s
    smmla v12.4s, v24.16b, v16.16b
    smmla v13.4s, v24.16b, v20.16b
    fmul  v29.4s, v8.4s, v28.4s
    smmla v12.4s, v25.16b, v17.16b
    smmla v13.4s, v25.16b, v21.16b
    fmul  v30.4s, v9.4s, v28.4s
    smmla v12.4s, v26.16b, v18.16b
    smmla v13.4s, v26.16b, v22.16b
    smmla v12.4s, v27.16b, v19.16b
    smmla v13.4s, v27.16b, v23.16b

    ldur  d28, [\ap1, #-8]
    ldp   q24, q25, [\ap1]
    ldp   q26, q27, [\ap1, #32]
    add   \ap1, \ap1, #72
    movi  v14.4s, #0
    movi  v15.4s, #0
    zip1  v28.4s, v28.4s, v28.4s
    scvtf v12.4s, v12.4s
    scvtf v13.4s, v13.4s
    fmla  \out0\().4s, v12.4s, v29.4s
    fmla  \out1\().4s, v13.4s, v30.4s
    smmla v14.4s, v24.16b, v16.16b
    smmla v15.4s, v24.16b, v20.16b
    fmul  v29.4s, v8.4s, v28.4s
    smmla v14.4s, v25.16b, v17.16b
    smmla v15.4s, v25.16b, v21.16b
    fmul  v30.4s, v9.4s, v28.4s
    smmla v14.4s, v26.16b, v18.16b
    smmla v15.4s, v26.16b, v22.16b
    smmla v14.4s, v27.16b, v19.16b
    smmla v15.4s, v27.16b, v23.16b
    scvtf v14.4s, v14.4s
    scvtf v15.4s, v15.4s
    fmla  \out2\().4s, v14.4s, v29.4s
    fmla  \out3\().4s, v15.4s, v30.4s
.endm

/* K_TILE = 24 blocks (exact divisor of 768 and 3072): unpacks 4 weight rows once
 * into a 3,840-byte L1d stack buffer (160B/block: [sw01.4s, sw23.4s, w01[0..3], w23[0..3]])
 * and sweeps 8-token tiles (p4) with 8 independent int32 SMMLA accumulators (v8..v15)
 * while keeping all 8 f32 output accumulators (v0..v7) register-resident.
 * Frame size = 160 + 24*160 = 4000 bytes (fits in single 12-bit imm). */
.macro SMMLA_MATMUL_BODY pfx, is_q4
    cbz  x4, .L\pfx\()_ret_fast
    lsr  x9, x5, #5                 /* blocks_per_row = in_dim / 32 */
    cbz  x9, .L\pfx\()_ret_fast
    cbz  x6, .L\pfx\()_ret_fast

    sub  sp, sp, #4000
    stp  x29, x30, [sp]
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    mov  x29, sp

    mov  x19, x0                    /* out_col_ptr */
    mov  x20, x1                    /* act_pair base */
    mov  x21, x2                    /* w_ptr0 */
    mov  x22, x3                    /* bias_ptr (nullable) */
    mov  x23, x4                    /* seq_len */
    mov  x24, x6                    /* o_rem = out_dim */
    mov  x25, x9                    /* blocks_per_row */
.if \is_q4
    lsl  x26, x9, #4
    add  x26, x26, x9, lsl #2       /* w_row_bytes = blocks_per_row * 20 */
.else
    lsl  x26, x9, #5
    add  x26, x26, x9, lsl #2       /* w_row_bytes = blocks_per_row * 36 */
.endif
    lsl  x28, x9, #6
    add  x28, x28, x9, lsl #3       /* a_pair_bytes = blocks_per_row * 72 */
    lsl  x27, x6, #2                /* out_row_bytes = out_dim * 4 */

.L\pfx\()_o4_loop:
    cmp  x24, #4
    b.lo .L\pfx\()_o1_loop

    mov  x0, #0                     /* k_base = 0 */
    add  x13, x21, #4               /* w0_k = w_ptr0 + 4 */
.L\pfx\()_ktile_loop:
    sub  x1, x25, x0                /* k_rem = blocks_per_row - k_base */
    cbz  x1, .L\pfx\()_o4_next
    cmp  x1, #24
    mov  x2, #24
    csel x1, x1, x2, lo             /* k_len = min(k_rem, 24) */

    /* Step 1: Unpack & zip k_len blocks of w0..w3 once into w_buf [sp + 160]. */
.if \is_q4
    movi v10.16b, #0x0f
    movi v11.16b, #0x08
.endif
    mov  x4, x13
    add  x5, x4, x26
    add  x6, x5, x26
    add  x7, x6, x26
    add  x15, sp, #160
    mov  x16, x1
.L\pfx\()_pack_blk:
    SMMLA_LOAD_W4 \is_q4
    stp  q8,  q9,  [x15]
    stp  q16, q17, [x15, #32]
    stp  q18, q19, [x15, #64]
    stp  q20, q21, [x15, #96]
    stp  q22, q23, [x15, #128]
    add  x15, x15, #160
    subs x16, x16, #1
    b.ne .L\pfx\()_pack_blk
    mov  x13, x4                    /* save w0_k for next k_tile */

    /* Step 2: Sweep all tokens over L1d-resident w_buf. */
    lsl  x14, x0, #6
    add  x14, x14, x0, lsl #3       /* k_base * 72 */
    add  x14, x14, x20
    add  x14, x14, #8               /* a_k = act_pair + k_base*72 + 8 */
    mov  x15, x19                   /* out_cur = out_col_ptr */
    mov  x3,  x23                   /* t_rem = seq_len */

.L\pfx\()_p4_loop:
    cmp  x3, #8
    b.lo .L\pfx\()_p1_o4_loop

    cbnz x0, .L\pfx\()_p4_reload
    cbz  x22, .L\pfx\()_p4_nobias
    ld1  {v0.4s}, [x22]
    dup  v1.2d, v0.d[1]
    dup  v0.2d, v0.d[0]
    b    .L\pfx\()_p4_bias_ok
.L\pfx\()_p4_nobias:
    movi v0.4s, #0
    movi v1.4s, #0
.L\pfx\()_p4_bias_ok:
    mov  v2.16b, v0.16b
    mov  v3.16b, v1.16b
    mov  v4.16b, v0.16b
    mov  v5.16b, v1.16b
    mov  v6.16b, v0.16b
    mov  v7.16b, v1.16b
    b    .L\pfx\()_p4_acc_ready

.L\pfx\()_p4_reload:
    mov  x16, x15
    ld1  {v16.4s}, [x16]
    add  x16, x16, x27
    ld1  {v17.4s}, [x16]
    add  x16, x16, x27
    uzp1 v0.2d, v16.2d, v17.2d
    uzp2 v1.2d, v16.2d, v17.2d
    ld1  {v16.4s}, [x16]
    add  x16, x16, x27
    ld1  {v17.4s}, [x16]
    add  x16, x16, x27
    uzp1 v2.2d, v16.2d, v17.2d
    uzp2 v3.2d, v16.2d, v17.2d
    ld1  {v16.4s}, [x16]
    add  x16, x16, x27
    ld1  {v17.4s}, [x16]
    add  x16, x16, x27
    uzp1 v4.2d, v16.2d, v17.2d
    uzp2 v5.2d, v16.2d, v17.2d
    ld1  {v16.4s}, [x16]
    add  x16, x16, x27
    ld1  {v17.4s}, [x16]
    uzp1 v6.2d, v16.2d, v17.2d
    uzp2 v7.2d, v16.2d, v17.2d

.L\pfx\()_p4_acc_ready:
    mov  x9,  x14
    add  x10, x9,  x28
    add  x11, x10, x28
    add  x12, x11, x28
    add  x17, sp, #160
    mov  x16, x1

.L\pfx\()_p4_o4_blk:
    /* Load 4 packed weight chunks (w01 in v16..v19, w23 in v20..v23). */
    ldp   q16, q17, [x17, #32]
    ldp   q18, q19, [x17, #64]
    ldp   q20, q21, [x17, #96]
    ldp   q22, q23, [x17, #128]

    movi  v8.4s,  #0
    movi  v9.4s,  #0
    movi  v10.4s, #0
    movi  v11.4s, #0
    movi  v12.4s, #0
    movi  v13.4s, #0
    movi  v14.4s, #0
    movi  v15.4s, #0

    ldr   q24, [x9]
    ldr   q25, [x10]
    ldr   q26, [x11]
    ldr   q27, [x12]
    smmla v8.4s,  v24.16b, v16.16b
    smmla v9.4s,  v24.16b, v20.16b
    smmla v10.4s, v25.16b, v16.16b
    smmla v11.4s, v25.16b, v20.16b
    smmla v12.4s, v26.16b, v16.16b
    smmla v13.4s, v26.16b, v20.16b
    smmla v14.4s, v27.16b, v16.16b
    smmla v15.4s, v27.16b, v20.16b

    ldr   q24, [x9,  #16]
    ldr   q25, [x10, #16]
    ldr   q26, [x11, #16]
    ldr   q27, [x12, #16]
    smmla v8.4s,  v24.16b, v17.16b
    smmla v9.4s,  v24.16b, v21.16b
    smmla v10.4s, v25.16b, v17.16b
    smmla v11.4s, v25.16b, v21.16b
    smmla v12.4s, v26.16b, v17.16b
    smmla v13.4s, v26.16b, v21.16b
    smmla v14.4s, v27.16b, v17.16b
    smmla v15.4s, v27.16b, v21.16b

    ldr   q24, [x9,  #32]
    ldr   q25, [x10, #32]
    ldr   q26, [x11, #32]
    ldr   q27, [x12, #32]
    smmla v8.4s,  v24.16b, v18.16b
    smmla v9.4s,  v24.16b, v22.16b
    smmla v10.4s, v25.16b, v18.16b
    smmla v11.4s, v25.16b, v22.16b
    smmla v12.4s, v26.16b, v18.16b
    smmla v13.4s, v26.16b, v22.16b
    smmla v14.4s, v27.16b, v18.16b
    smmla v15.4s, v27.16b, v22.16b

    ldr   q24, [x9,  #48]
    ldr   q25, [x10, #48]
    ldr   q26, [x11, #48]
    ldr   q27, [x12, #48]
    smmla v8.4s,  v24.16b, v19.16b
    smmla v9.4s,  v24.16b, v23.16b
    smmla v10.4s, v25.16b, v19.16b
    smmla v11.4s, v25.16b, v23.16b
    smmla v12.4s, v26.16b, v19.16b
    smmla v13.4s, v26.16b, v23.16b
    smmla v14.4s, v27.16b, v19.16b
    smmla v15.4s, v27.16b, v23.16b

    ldp   q16, q17, [x17]
    add   x17, x17, #160
    ldur  d28, [x9,  #-8]
    ldur  d29, [x10, #-8]
    ldur  d30, [x11, #-8]
    ldur  d31, [x12, #-8]
    add   x9,  x9,  #72
    add   x10, x10, #72
    add   x11, x11, #72
    add   x12, x12, #72

    scvtf v8.4s,  v8.4s
    scvtf v9.4s,  v9.4s
    scvtf v10.4s, v10.4s
    scvtf v11.4s, v11.4s
    scvtf v12.4s, v12.4s
    scvtf v13.4s, v13.4s
    scvtf v14.4s, v14.4s
    scvtf v15.4s, v15.4s

    zip1  v28.4s, v28.4s, v28.4s
    zip1  v29.4s, v29.4s, v29.4s
    zip1  v30.4s, v30.4s, v30.4s
    zip1  v31.4s, v31.4s, v31.4s

    fmul  v24.4s, v16.4s, v28.4s
    fmul  v25.4s, v17.4s, v28.4s
    fmul  v26.4s, v16.4s, v29.4s
    fmul  v27.4s, v17.4s, v29.4s
    fmla  v0.4s,  v8.4s,  v24.4s
    fmla  v1.4s,  v9.4s,  v25.4s
    fmla  v2.4s,  v10.4s, v26.4s
    fmla  v3.4s,  v11.4s, v27.4s

    fmul  v24.4s, v16.4s, v30.4s
    fmul  v25.4s, v17.4s, v30.4s
    fmul  v26.4s, v16.4s, v31.4s
    fmul  v27.4s, v17.4s, v31.4s
    fmla  v4.4s,  v12.4s, v24.4s
    fmla  v5.4s,  v13.4s, v25.4s
    fmla  v6.4s,  v14.4s, v26.4s
    fmla  v7.4s,  v15.4s, v27.4s

    subs  x16, x16, #1
    b.ne  .L\pfx\()_p4_o4_blk

    mov  x16, x15
    zip1 v16.2d, v0.2d, v1.2d
    zip2 v17.2d, v0.2d, v1.2d
    st1  {v16.4s}, [x16]
    add  x16, x16, x27
    st1  {v17.4s}, [x16]
    add  x16, x16, x27
    zip1 v16.2d, v2.2d, v3.2d
    zip2 v17.2d, v2.2d, v3.2d
    st1  {v16.4s}, [x16]
    add  x16, x16, x27
    st1  {v17.4s}, [x16]
    add  x16, x16, x27
    zip1 v16.2d, v4.2d, v5.2d
    zip2 v17.2d, v4.2d, v5.2d
    st1  {v16.4s}, [x16]
    add  x16, x16, x27
    st1  {v17.4s}, [x16]
    add  x16, x16, x27
    zip1 v16.2d, v6.2d, v7.2d
    zip2 v17.2d, v6.2d, v7.2d
    st1  {v16.4s}, [x16]
    add  x16, x16, x27
    st1  {v17.4s}, [x16]

    add  x14, x14, x28, lsl #2      /* a_k += 4 pairs */
    add  x15, x15, x27, lsl #3      /* out_cur += 8 rows */
    sub  x3,  x3, #8
    b    .L\pfx\()_p4_loop

.L\pfx\()_p1_o4_loop:
    cbz  x3, .L\pfx\()_ktile_next
    cbnz x0, .L\pfx\()_p1_reload
    cbz  x22, .L\pfx\()_p1_o4_nobias
    ld1  {v0.4s}, [x22]
    dup  v1.2d, v0.d[1]
    dup  v0.2d, v0.d[0]
    b    .L\pfx\()_p1_o4_acc_ready
.L\pfx\()_p1_o4_nobias:
    movi v0.4s, #0
    movi v1.4s, #0
    b    .L\pfx\()_p1_o4_acc_ready

.L\pfx\()_p1_reload:
    ld1  {v16.4s}, [x15]
    cmp  x3, #2
    b.lo .L\pfx\()_p1_reload_one
    add  x16, x15, x27
    ld1  {v17.4s}, [x16]
    b    .L\pfx\()_p1_reload_uzp
.L\pfx\()_p1_reload_one:
    movi v17.4s, #0
.L\pfx\()_p1_reload_uzp:
    uzp1 v0.2d, v16.2d, v17.2d
    uzp2 v1.2d, v16.2d, v17.2d

.L\pfx\()_p1_o4_acc_ready:
    mov  x9, x14
    add  x17, sp, #160
    mov  x16, x1
.L\pfx\()_p1_o4_blk:
    ldp  q8,  q9,  [x17]
    ldp  q16, q17, [x17, #32]
    ldp  q18, q19, [x17, #64]
    ldp  q20, q21, [x17, #96]
    ldp  q22, q23, [x17, #128]
    add  x17, x17, #160
    SMMLA_PAIR_STEP x9, v0, v1, v12, v13
    subs x16, x16, #1
    b.ne .L\pfx\()_p1_o4_blk

    zip1 v16.2d, v0.2d, v1.2d
    st1  {v16.4s}, [x15]
    cmp  x3, #2
    b.lo .L\pfx\()_ktile_next
    zip2 v17.2d, v0.2d, v1.2d
    add  x16, x15, x27
    st1  {v17.4s}, [x16]

    add  x14, x14, x28
    add  x15, x15, x27, lsl #1
    sub  x3,  x3, #2
    b    .L\pfx\()_p1_o4_loop

.L\pfx\()_ktile_next:
    add  x0, x0, x1
    b    .L\pfx\()_ktile_loop

.L\pfx\()_o4_next:
    cbz  x22, .L\pfx\()_o4_adv_ptr
    add  x22, x22, #16
.L\pfx\()_o4_adv_ptr:
    add  x21, x21, x26, lsl #2
    add  x19, x19, #16
    sub  x24, x24, #4
    b    .L\pfx\()_o4_loop

.L\pfx\()_o1_loop:
    cbz  x24, .L\pfx\()_done
.if \is_q4
    movi v10.16b, #0x0f
    movi v11.16b, #0x08
.endif
    cbz  x22, .L\pfx\()_o1_nobias
    ldr  s15, [x22], #4
    dup  v15.4s, v15.s[0]
    b    .L\pfx\()_o1_bias_ok
.L\pfx\()_o1_nobias:
    movi v15.4s, #0
.L\pfx\()_o1_bias_ok:
    mov  x1, x20
    mov  x2, x19
    mov  x3, x23

.L\pfx\()_p1_o1_loop:
    cbz  x3, .L\pfx\()_o1_next
    add  x4, x21, #4
    add  x9, x1, #8
    mov  v0.16b, v15.16b
    mov  x16, x25
.L\pfx\()_p1_o1_blk:
.if \is_q4
    ldur s8, [x4, #-4]
    ldr  q24, [x4]
    add  x4, x4, #20
    ushr v29.16b, v24.16b, #4
    and  v28.16b, v24.16b, v10.16b
    sub  v29.16b, v29.16b, v11.16b
    sub  v28.16b, v28.16b, v11.16b
.else
    ldur s8, [x4, #-4]
    ldp  q28, q29, [x4]
    add  x4, x4, #36
.endif
    mov  v16.16b, v28.16b
    ext  v17.16b, v28.16b, v28.16b, #8
    mov  v18.16b, v29.16b
    ext  v19.16b, v29.16b, v29.16b, #8
    ldur d28, [x9, #-8]
    ldp  q24, q25, [x9]
    ldp  q26, q27, [x9, #32]
    add  x9, x9, #72
    movi v12.4s, #0
    zip1 v28.4s, v28.4s, v28.4s
    fmul v29.4s, v28.4s, v8.s[0]
    smmla v12.4s, v24.16b, v16.16b
    smmla v12.4s, v25.16b, v17.16b
    smmla v12.4s, v26.16b, v18.16b
    smmla v12.4s, v27.16b, v19.16b
    scvtf v12.4s, v12.4s
    fmla  v0.4s, v12.4s, v29.4s
    subs x16, x16, #1
    b.ne .L\pfx\()_p1_o1_blk

    str  s0, [x2]
    cmp  x3, #2
    b.lo .L\pfx\()_o1_next
    dup  s1, v0.s[2]
    str  s1, [x2, x27]

    add  x1, x1, x28
    add  x2, x2, x27, lsl #1
    sub  x3, x3, #2
    b    .L\pfx\()_p1_o1_loop

.L\pfx\()_o1_next:
    add  x21, x21, x26
    add  x19, x19, #4
    sub  x24, x24, #1
    b    .L\pfx\()_o1_loop

.L\pfx\()_done:
    ldp  d14, d15, [sp, #144]
    ldp  d12, d13, [sp, #128]
    ldp  d10, d11, [sp, #112]
    ldp  d8,  d9,  [sp, #96]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp]
    add  sp, sp, #4000
.L\pfx\()_ret_fast:
    ret
.endm

/* 13. maple_nn_q4_q8_matmul_smmla_f32 */
.p2align 2
.globl ENTRY(maple_nn_q4_q8_matmul_smmla_f32)
ENTRY(maple_nn_q4_q8_matmul_smmla_f32):
    SMMLA_MATMUL_BODY sm4, 1

/* 14. maple_nn_q8_q8_matmul_smmla_f32 */
.p2align 2
.globl ENTRY(maple_nn_q8_q8_matmul_smmla_f32)
ENTRY(maple_nn_q8_q8_matmul_smmla_f32):
    SMMLA_MATMUL_BODY sm8, 0
#endif
