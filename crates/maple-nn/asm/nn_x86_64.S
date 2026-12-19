/* Maple hand-written x86_64 SSE2 assembly inference runtime
 * (macOS Mach-O, Linux ELF, Windows COFF/Win64).
 * Baseline x86-64 SSE2 only (no SSE3/SSE4.1/AVX/FMA required).
 * Zero heap allocations, zero libc calls, zero data-section relocations. */

.intel_syntax noprefix

#ifdef __APPLE__
#define ENTRY(name) _##name
#else
#define ENTRY(name) name
#endif

/* Load an f32 bit pattern into all 4 lanes of xmmreg. Clobbers eax. */
.macro DUP_F32 xmmreg, imm
    mov    eax, \imm
    movd   \xmmreg, eax
    shufps \xmmreg, \xmmreg, 0
.endm

/* Load shared expf constants into xmm6..xmm15 (plus xmm5 = 127 i32).
 * Wait: on functions using xmm6..xmm15, Win64 wrapper saves/restores xmm6..xmm15. */
.macro LOAD_EXP_CONSTS
    DUP_F32 xmm6,  0xC2AEAC4F   /* EXP_MIN = -87.33654022 */
    DUP_F32 xmm7,  0x3FB8AA3B   /* LOG2E */
    DUP_F32 xmm8,  0x3F317200   /* LN2_HI */
    DUP_F32 xmm9,  0x35BFBE8E   /* LN2_LO */
    DUP_F32 xmm10, 0x3AB60B61   /* C6 = 1/720 */
    DUP_F32 xmm11, 0x3C088889   /* C5 = 1/120 */
    DUP_F32 xmm12, 0x3D2AAAAB   /* C4 = 1/24 */
    DUP_F32 xmm13, 0x3E2AAAAB   /* C3 = 1/6 */
    DUP_F32 xmm14, 0x3F000000   /* C2 = 1/2 */
    DUP_F32 xmm15, 0x3F800000   /* ONE = 1.0 */
    mov     eax, 127
    movd    xmm5, eax
    pshufd  xmm5, xmm5, 0       /* 127 (i32) */
.endm

/* Vectorized exp(t) for t <= 0 in xmm0 -> result in xmm0.
 * Clobbers xmm1..xmm4. Expects constants in xmm5..xmm15 from LOAD_EXP_CONSTS.
 * Returns 0.0 exact for t < EXP_MIN. */
.macro EXP_NEG_4S
    /* mask in xmm4 = (EXP_MIN <= t) = (t >= EXP_MIN), false for NaN */
    movaps   xmm4, xmm6
    cmpleps  xmm4, xmm0
    /* clamp t = max(t, EXP_MIN) */
    maxps    xmm0, xmm6
    /* k = round_nearest_even(t * LOG2E) */
    movaps   xmm1, xmm0
    mulps    xmm1, xmm7
    cvtps2dq xmm2, xmm1         /* int32 k in [-126, 0] */
    cvtdq2ps xmm1, xmm2         /* float k */
    /* r = (t - k * LN2_HI) - k * LN2_LO */
    movaps   xmm3, xmm1
    mulps    xmm3, xmm8
    subps    xmm0, xmm3
    mulps    xmm1, xmm9
    subps    xmm0, xmm1
    /* Horner: p = 1 + r*(1 + r*(c2 + r*(c3 + r*(c4 + r*(c5 + r*c6))))) */
    movaps   xmm3, xmm0
    mulps    xmm3, xmm10
    addps    xmm3, xmm11        /* c5 + r*c6 */
    mulps    xmm3, xmm0
    addps    xmm3, xmm12        /* c4 + r*(...) */
    mulps    xmm3, xmm0
    addps    xmm3, xmm13        /* c3 + r*(...) */
    mulps    xmm3, xmm0
    addps    xmm3, xmm14        /* c2 + r*(...) */
    mulps    xmm3, xmm0
    addps    xmm3, xmm15        /* 1 + r*(...) */
    mulps    xmm3, xmm0
    addps    xmm3, xmm15        /* 1 + r*(...) */
    /* scale = reinterpret_f32((k + 127) << 23) */
    paddd    xmm2, xmm5
    pslld    xmm2, 23
    mulps    xmm3, xmm2
    andps    xmm3, xmm4
    movaps   xmm0, xmm3
.endm

/* Horizontal sum of 4 floats in xmmreg -> lane 0 of xmmreg. Clobbers xmmtmp. */
.macro HSUM_PS xmmreg, xmmtmp
    movaps  \xmmtmp, \xmmreg
    shufps  \xmmtmp, \xmmtmp, 0xB1
    addps   \xmmreg, \xmmtmp
    movhlps \xmmtmp, \xmmreg
    addss   \xmmreg, \xmmtmp
.endm

#ifdef _WIN32
/* Saves rdi, rsi, and xmm6..xmm15; maintains 16-byte rsp alignment.
 * Original Win64 stack args relative to rsp after prologue:
 *   arg4 = [rsp + 224], arg5 = [rsp + 232], arg6 = [rsp + 240], arg7 = [rsp + 248]. */
.macro WIN64_PROLOGUE
    push   rdi
    push   rsi
    sub    rsp, 168
    movdqu [rsp +   0], xmm6
    movdqu [rsp +  16], xmm7
    movdqu [rsp +  32], xmm8
    movdqu [rsp +  48], xmm9
    movdqu [rsp +  64], xmm10
    movdqu [rsp +  80], xmm11
    movdqu [rsp +  96], xmm12
    movdqu [rsp + 112], xmm13
    movdqu [rsp + 128], xmm14
    movdqu [rsp + 144], xmm15
.endm

.macro WIN64_EPILOGUE
    movdqu xmm6,  [rsp +   0]
    movdqu xmm7,  [rsp +  16]
    movdqu xmm8,  [rsp +  32]
    movdqu xmm9,  [rsp +  48]
    movdqu xmm10, [rsp +  64]
    movdqu xmm11, [rsp +  80]
    movdqu xmm12, [rsp +  96]
    movdqu xmm13, [rsp + 112]
    movdqu xmm14, [rsp + 128]
    movdqu xmm15, [rsp + 144]
    add    rsp, 168
    pop    rsi
    pop    rdi
    ret
.endm
#endif

.text

/* ============================================================================
 * 1. void maple_nn_embed_lookup_q8(
 *        float*          out_f32,    // rdi
 *        const uint8_t*  word_q8,    // rsi
 *        const float*    pos_f32,    // rdx
 *        const float*    type0_f32,  // rcx
 *        const uint32_t* token_ids,  // r8
 *        size_t          seq_len,    // r9
 *        size_t          hidden,     // [rsp + 8]
 *        uint32_t        pad_idx     // [rsp + 16]
 *    );
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_embed_lookup_q8)
ENTRY(maple_nn_embed_lookup_q8):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]       /* hidden */
    mov  r11, [rsp + 248]       /* pad_idx */
    sub  rsp, 16
    mov  [rsp + 0], r10
    mov  [rsp + 8], r11
    call .Lsysv_embed_lookup_q8
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_embed_lookup_q8:
#endif
    push rbx
    push r12
    push r13
    push r14
    push r15

    mov  r10, [rsp + 48]        /* hidden (5 pushes = 40 + ret 8 = 48) */
    mov  eax, [rsp + 56]        /* pad_idx */
    test r9, r9
    jz   .Lemb_done
    test r10, r10
    jz   .Lemb_done

    mov  r11, r10
    shr  r11, 5                 /* blocks_per_row = hidden / 32 */
    mov  r12, r11
    shl  r12, 5
    lea  r12, [r12 + r11 * 4]   /* row_bytes = blocks * 36 */
    mov  r13, r10
    shl  r13, 2                 /* hidden_bytes = hidden * 4 */

    add  eax, 1                 /* pos_id = pad_idx + 1 */
    imul rax, r13               /* pos_byte_off */
    lea  r14, [rdx + rax]       /* pos_row */

    mov  rbx, r9                /* seq_len remaining */
.Lemb_tok_loop:
    mov  eax, [r8]              /* tid = token_ids[t] */
    add  r8, 4
    imul rax, r12               /* tid * row_bytes */
    lea  r15, [rsi + rax]       /* w_ptr */
    mov  rdx, r14               /* pos_ptr */
    mov  r9,  rcx               /* type_ptr */
    mov  r10, r11               /* b_cnt */

.Lemb_blk_loop:
    movss   xmm0, [r15]         /* scale */
    shufps  xmm0, xmm0, 0
    movdqu  xmm1, [r15 + 4]     /* qs[0..15] */
    movdqu  xmm2, [r15 + 20]    /* qs[16..31] */
    add     r15, 36

    /* bytes 0..7 */
    movdqa   xmm3, xmm1
    punpcklbw xmm3, xmm3
    movdqa   xmm4, xmm3
    punpcklwd xmm4, xmm4
    psrad    xmm4, 24
    cvtdq2ps xmm4, xmm4
    mulps    xmm4, xmm0
    movups   xmm5, [rdx]
    movups   xmm6, [r9]
    addps    xmm5, xmm6
    addps    xmm4, xmm5
    movups   [rdi], xmm4

    punpckhwd xmm3, xmm3
    psrad    xmm3, 24
    cvtdq2ps xmm3, xmm3
    mulps    xmm3, xmm0
    movups   xmm5, [rdx + 16]
    movups   xmm6, [r9 + 16]
    addps    xmm5, xmm6
    addps    xmm3, xmm5
    movups   [rdi + 16], xmm3

    /* bytes 8..15 */
    punpckhbw xmm1, xmm1
    movdqa   xmm4, xmm1
    punpcklwd xmm4, xmm4
    psrad    xmm4, 24
    cvtdq2ps xmm4, xmm4
    mulps    xmm4, xmm0
    movups   xmm5, [rdx + 32]
    movups   xmm6, [r9 + 32]
    addps    xmm5, xmm6
    addps    xmm4, xmm5
    movups   [rdi + 32], xmm4

    punpckhwd xmm1, xmm1
    psrad    xmm1, 24
    cvtdq2ps xmm1, xmm1
    mulps    xmm1, xmm0
    movups   xmm5, [rdx + 48]
    movups   xmm6, [r9 + 48]
    addps    xmm5, xmm6
    addps    xmm1, xmm5
    movups   [rdi + 48], xmm1

    /* bytes 16..23 */
    movdqa   xmm3, xmm2
    punpcklbw xmm3, xmm3
    movdqa   xmm4, xmm3
    punpcklwd xmm4, xmm4
    psrad    xmm4, 24
    cvtdq2ps xmm4, xmm4
    mulps    xmm4, xmm0
    movups   xmm5, [rdx + 64]
    movups   xmm6, [r9 + 64]
    addps    xmm5, xmm6
    addps    xmm4, xmm5
    movups   [rdi + 64], xmm4

    punpckhwd xmm3, xmm3
    psrad    xmm3, 24
    cvtdq2ps xmm3, xmm3
    mulps    xmm3, xmm0
    movups   xmm5, [rdx + 80]
    movups   xmm6, [r9 + 80]
    addps    xmm5, xmm6
    addps    xmm3, xmm5
    movups   [rdi + 80], xmm3

    /* bytes 24..31 */
    punpckhbw xmm2, xmm2
    movdqa   xmm4, xmm2
    punpcklwd xmm4, xmm4
    psrad    xmm4, 24
    cvtdq2ps xmm4, xmm4
    mulps    xmm4, xmm0
    movups   xmm5, [rdx + 96]
    movups   xmm6, [r9 + 96]
    addps    xmm5, xmm6
    addps    xmm4, xmm5
    movups   [rdi + 96], xmm4

    punpckhwd xmm2, xmm2
    psrad    xmm2, 24
    cvtdq2ps xmm2, xmm2
    mulps    xmm2, xmm0
    movups   xmm5, [rdx + 112]
    movups   xmm6, [r9 + 112]
    addps    xmm5, xmm6
    addps    xmm2, xmm5
    movups   [rdi + 112], xmm2

    add  rdi, 128
    add  rdx, 128
    add  r9,  128
    sub  r10, 1
    jnz  .Lemb_blk_loop

    add  r14, r13
    sub  rbx, 1
    jnz  .Lemb_tok_loop

.Lemb_done:
    pop  r15
    pop  r14
    pop  r13
    pop  r12
    pop  rbx
    ret

/* ============================================================================
 * 2. void maple_nn_layernorm_f32(
 *        float*       dst,    // rdi (may alias src)
 *        const float* src,    // rsi
 *        const float* gamma,  // rdx
 *        const float* beta,   // rcx
 *        size_t       rows,   // r8
 *        size_t       dim,    // r9
 *        float        eps     // xmm0 (Win64: [rsp + 240] after prologue)
 *    );
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_layernorm_f32)
ENTRY(maple_nn_layernorm_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov   rdi, rcx
    mov   rsi, rdx
    mov   rdx, r8
    mov   rcx, r9
    mov   r8,  [rsp + 224]
    mov   r9,  [rsp + 232]
    movss xmm0, [rsp + 240]
    call  .Lsysv_layernorm_f32
    WIN64_EPILOGUE
.Lsysv_layernorm_f32:
#endif
    test r8, r8
    jz   .Lln_done
    test r9, r9
    jz   .Lln_done

    movaps   xmm7, xmm0         /* eps */
    cvtsi2ss xmm6, r9           /* f32(dim) (dim fits signed 64-bit) */
    mov      eax, 0x3F800000
    movd     xmm5, eax
    movaps   xmm4, xmm5
    divss    xmm4, xmm6         /* inv_dim = 1.0 / dim */

.Lln_row_loop:
    /* Pass 1: mean */
    xorps xmm1, xmm1
    mov   r10, rsi
    mov   r11, r9
.Lln_sum_vec:
    cmp   r11, 4
    jb    .Lln_sum_tail
    movups xmm2, [r10]
    addps  xmm1, xmm2
    add    r10, 16
    sub    r11, 4
    jmp    .Lln_sum_vec
.Lln_sum_tail:
    HSUM_PS xmm1, xmm2
.Lln_sum_scalar:
    test  r11, r11
    jz    .Lln_mean_ready
    movss xmm2, [r10]
    addss xmm1, xmm2
    add   r10, 4
    sub   r11, 1
    jmp   .Lln_sum_scalar
.Lln_mean_ready:
    mulss  xmm1, xmm4           /* mean */
    movaps xmm3, xmm1
    shufps xmm3, xmm3, 0        /* vec mean */

    /* Pass 2: variance */
    xorps xmm0, xmm0
    mov   r10, rsi
    mov   r11, r9
.Lln_var_vec:
    cmp   r11, 4
    jb    .Lln_var_tail
    movups xmm2, [r10]
    subps  xmm2, xmm3
    mulps  xmm2, xmm2
    addps  xmm0, xmm2
    add    r10, 16
    sub    r11, 4
    jmp    .Lln_var_vec
.Lln_var_tail:
    HSUM_PS xmm0, xmm2
.Lln_var_scalar:
    test  r11, r11
    jz    .Lln_invstd_ready
    movss xmm2, [r10]
    subss xmm2, xmm1
    mulss xmm2, xmm2
    addss xmm0, xmm2
    add   r10, 4
    sub   r11, 1
    jmp   .Lln_var_scalar
.Lln_invstd_ready:
    mulss  xmm0, xmm4           /* var */
    addss  xmm0, xmm7           /* var + eps */
    sqrtss xmm0, xmm0
    movaps xmm2, xmm5           /* 1.0 */
    divss  xmm2, xmm0           /* inv_std */
    movaps xmm6, xmm2
    shufps xmm6, xmm6, 0        /* vec inv_std */

    /* Pass 3: dst[i] = (src[i] - mean) * inv_std * gamma[i] + beta[i] */
    mov   r10, rsi
    mov   rax, rdi
    push  rdx
    push  rcx
    mov   r11, r9
.Lln_out_vec:
    cmp   r11, 4
    jb    .Lln_out_tail
    movups xmm0, [r10]
    subps  xmm0, xmm3
    mulps  xmm0, xmm6
    movups xmm8, [rdx]
    movups xmm9, [rcx]
    mulps  xmm0, xmm8
    addps  xmm0, xmm9
    movups [rax], xmm0
    add    r10, 16
    add    rax, 16
    add    rdx, 16
    add    rcx, 16
    sub    r11, 4
    jmp    .Lln_out_vec
.Lln_out_tail:
    test  r11, r11
    jz    .Lln_row_next
    movss xmm0, [r10]
    subss xmm0, xmm1
    mulss xmm0, xmm2
    movss xmm8, [rdx]
    movss xmm9, [rcx]
    mulss xmm0, xmm8
    addss xmm0, xmm9
    movss [rax], xmm0
    add   r10, 4
    add   rax, 4
    add   rdx, 4
    add   rcx, 4
    sub   r11, 1
    jmp   .Lln_out_tail
.Lln_row_next:
    pop  rcx
    pop  rdx
    mov  rsi, r10
    mov  rdi, rax
    sub  r8, 1
    jnz  .Lln_row_loop
.Lln_done:
    ret

/* ============================================================================
 * 2b. void maple_nn_add_layernorm_f32(
 *         float*       dst,      // rdi (x, updated in place: LN(x + residual))
 *         const float* residual, // rsi (proj, read-only)
 *         const float* gamma,    // rdx
 *         const float* beta,     // rcx
 *         size_t       rows,     // r8
 *         size_t       dim,      // r9
 *         float        eps       // xmm0 (Win64: [rsp + 240] after prologue)
 *     );
 * Baseline SSE2 fused residual-add + 2-pass LayerNorm.
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_add_layernorm_f32)
ENTRY(maple_nn_add_layernorm_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov   rdi, rcx
    mov   rsi, rdx
    mov   rdx, r8
    mov   rcx, r9
    mov   r8,  [rsp + 224]
    mov   r9,  [rsp + 232]
    movss xmm0, [rsp + 240]
    call  .Lsysv_add_layernorm_f32
    WIN64_EPILOGUE
.Lsysv_add_layernorm_f32:
#endif
    test r8, r8
    jz   .Laln_done
    test r9, r9
    jz   .Laln_done

    movaps   xmm7, xmm0         /* eps */
    cvtsi2ss xmm6, r9           /* f32(dim) */
    mov      eax, 0x3F800000
    movd     xmm5, eax
    movaps   xmm4, xmm5
    divss    xmm4, xmm6         /* inv_dim = 1.0 / dim */

.Laln_row_loop:
    /* Pass 1: dst[i] += residual[i]; sum += dst[i] */
    xorps xmm1, xmm1
    mov   rax, rdi
    mov   r10, rsi
    mov   r11, r9
.Laln_sum_vec:
    cmp   r11, 4
    jb    .Laln_sum_tail
    movups xmm2, [rax]
    movups xmm0, [r10]
    addps  xmm2, xmm0
    movups [rax], xmm2
    addps  xmm1, xmm2
    add    rax, 16
    add    r10, 16
    sub    r11, 4
    jmp    .Laln_sum_vec
.Laln_sum_tail:
    HSUM_PS xmm1, xmm2
.Laln_sum_scalar:
    test  r11, r11
    jz    .Laln_mean_ready
    movss xmm2, [rax]
    addss xmm2, [r10]
    movss [rax], xmm2
    addss xmm1, xmm2
    add   rax, 4
    add   r10, 4
    sub   r11, 1
    jmp   .Laln_sum_scalar
.Laln_mean_ready:
    mulss  xmm1, xmm4           /* mean */
    movaps xmm3, xmm1
    shufps xmm3, xmm3, 0        /* vec mean */

    /* Pass 2: var = sum((dst[i] - mean)^2) / dim */
    xorps xmm0, xmm0
    mov   rax, rdi
    mov   r11, r9
.Laln_var_vec:
    cmp   r11, 4
    jb    .Laln_var_tail
    movups xmm2, [rax]
    subps  xmm2, xmm3
    mulps  xmm2, xmm2
    addps  xmm0, xmm2
    add    rax, 16
    sub    r11, 4
    jmp    .Laln_var_vec
.Laln_var_tail:
    HSUM_PS xmm0, xmm2
.Laln_var_scalar:
    test  r11, r11
    jz    .Laln_invstd_ready
    movss xmm2, [rax]
    subss xmm2, xmm1
    mulss xmm2, xmm2
    addss xmm0, xmm2
    add   rax, 4
    sub   r11, 1
    jmp   .Laln_var_scalar
.Laln_invstd_ready:
    mulss  xmm0, xmm4           /* var */
    addss  xmm0, xmm7           /* var + eps */
    sqrtss xmm0, xmm0
    movaps xmm2, xmm5           /* 1.0 */
    divss  xmm2, xmm0           /* inv_std */
    movaps xmm6, xmm2
    shufps xmm6, xmm6, 0        /* vec inv_std */

    /* Pass 3: dst[i] = (dst[i] - mean) * inv_std * gamma[i] + beta[i] */
    mov   rax, rdi
    mov   rsi, r10              /* save next residual row ptr */
    push  rdx
    push  rcx
    mov   r11, r9
.Laln_out_vec:
    cmp   r11, 4
    jb    .Laln_out_tail
    movups xmm0, [rax]
    subps  xmm0, xmm3
    mulps  xmm0, xmm6
    movups xmm8, [rdx]
    movups xmm9, [rcx]
    mulps  xmm0, xmm8
    addps  xmm0, xmm9
    movups [rax], xmm0
    add    rax, 16
    add    rdx, 16
    add    rcx, 16
    sub    r11, 4
    jmp    .Laln_out_vec
.Laln_out_tail:
    test  r11, r11
    jz    .Laln_row_next
    movss xmm0, [rax]
    subss xmm0, xmm1
    mulss xmm0, xmm2
    movss xmm8, [rdx]
    movss xmm9, [rcx]
    mulss xmm0, xmm8
    addss xmm0, xmm9
    movss [rax], xmm0
    add   rax, 4
    add   rdx, 4
    add   rcx, 4
    sub   r11, 1
    jmp   .Laln_out_tail
.Laln_row_next:
    pop  rcx
    pop  rdx
    mov  rdi, rax
    sub  r8, 1
    jnz  .Laln_row_loop
.Laln_done:
    ret

/* ============================================================================
 * 3. void maple_nn_q8_matmul_f32(
 *        float*         out,       // rdi
 *        const float*   act_f32,   // rsi
 *        const uint8_t* weight_q8, // rdx
 *        const float*   bias_f32,  // rcx (nullable)
 *        size_t         seq_len,   // r8
 *        size_t         in_dim,    // r9  (multiple of 32)
 *        size_t         out_dim    // [rsp + 8]
 *    );
 * Tiled 4 tokens x 1 output row in the hot loop (L1-resident act rows,
 * 4x Q8 dequantization reuse, zero spills).
 * ============================================================================ */

/* Multiply 4 unpacked f32 weights in xmm12 with 4 activations from [r10..r13+off]. */
.macro MM4_DOT4 off
    movups xmm13, [r10 + \off]
    mulps  xmm13, xmm12
    addps  xmm4,  xmm13
    movups xmm13, [r11 + \off]
    mulps  xmm13, xmm12
    addps  xmm5,  xmm13
    movups xmm13, [r14 + \off]
    mulps  xmm13, xmm12
    addps  xmm6,  xmm13
    movups xmm13, [r15 + \off]
    mulps  xmm13, xmm12
    addps  xmm7,  xmm13
.endm

/* Process 16 signed weight bytes in qreg with activation offset base_off. */
.macro MM4_BYTES16 qreg, base_off
    movdqa    xmm11, \qreg
    punpcklbw xmm11, xmm11
    movdqa    xmm12, xmm11
    punpcklwd xmm12, xmm12
    psrad     xmm12, 24
    cvtdq2ps  xmm12, xmm12
    MM4_DOT4  (\base_off)

    punpckhwd xmm11, xmm11
    psrad     xmm11, 24
    cvtdq2ps  xmm12, xmm11
    MM4_DOT4  (\base_off + 16)

    movdqa    xmm11, \qreg
    punpckhbw xmm11, xmm11
    movdqa    xmm12, xmm11
    punpcklwd xmm12, xmm12
    psrad     xmm12, 24
    cvtdq2ps  xmm12, xmm12
    MM4_DOT4  (\base_off + 32)

    punpckhwd xmm11, xmm11
    psrad     xmm11, 24
    cvtdq2ps  xmm12, xmm11
    MM4_DOT4  (\base_off + 48)
.endm

.macro MM1_BYTES16 qreg, base_off
    movdqa    xmm11, \qreg
    punpcklbw xmm11, xmm11
    movdqa    xmm12, xmm11
    punpcklwd xmm12, xmm12
    psrad     xmm12, 24
    cvtdq2ps  xmm12, xmm12
    movups    xmm13, [r10 + \base_off]
    mulps     xmm13, xmm12
    addps     xmm4,  xmm13

    punpckhwd xmm11, xmm11
    psrad     xmm11, 24
    cvtdq2ps  xmm12, xmm11
    movups    xmm13, [r10 + (\base_off + 16)]
    mulps     xmm13, xmm12
    addps     xmm4,  xmm13

    movdqa    xmm11, \qreg
    punpckhbw xmm11, xmm11
    movdqa    xmm12, xmm11
    punpcklwd xmm12, xmm12
    psrad     xmm12, 24
    cvtdq2ps  xmm12, xmm12
    movups    xmm13, [r10 + (\base_off + 32)]
    mulps     xmm13, xmm12
    addps     xmm4,  xmm13

    punpckhwd xmm11, xmm11
    psrad     xmm11, 24
    cvtdq2ps  xmm12, xmm11
    movups    xmm13, [r10 + (\base_off + 48)]
    mulps     xmm13, xmm12
    addps     xmm4,  xmm13
.endm

.p2align 4
.globl ENTRY(maple_nn_q8_matmul_f32)
ENTRY(maple_nn_q8_matmul_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]       /* out_dim */
    sub  rsp, 16
    mov  [rsp + 0], r10
    call .Lsysv_q8_matmul_f32
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_q8_matmul_f32:
#endif
    mov  rax, [rsp + 8]         /* out_dim */
    test r8, r8
    jz   .Lmm_ret_fast
    test r9, r9
    jz   .Lmm_ret_fast
    test rax, rax
    jz   .Lmm_ret_fast

    push rbx
    push r12
    push r13
    push r14
    push r15
    sub  rsp, 48
    /* Frame locals:
     * [rsp +  0] = weight_base
     * [rsp +  8] = bias_base
     * [rsp + 16] = out_dim
     * [rsp + 24] = blocks_per_row
     * [rsp + 32] = act_row_bytes
     * [rsp + 40] = out_row_bytes */
    mov  [rsp +  0], rdx
    mov  [rsp +  8], rcx
    mov  [rsp + 16], rax
    mov  r10, r9
    shr  r10, 5
    mov  [rsp + 24], r10
    mov  r10, r9
    shl  r10, 2
    mov  [rsp + 32], r10
    mov  r10, rax
    shl  r10, 2
    mov  [rsp + 40], r10

    mov  r12, rdi               /* out_row_ptr */
    mov  r13, rsi               /* act_row_ptr */
    mov  rbx, r8                /* seq_len remaining */

.Lmm_t4_loop:
    cmp  rbx, 4
    jb   .Lmm_t1_loop

    mov  rdx, [rsp +  0]        /* w_ptr = weight_base */
    mov  rcx, [rsp +  8]        /* bias_ptr = bias_base */
    mov  r8,  [rsp + 16]        /* o_rem = out_dim */
    mov  rdi, r12               /* out_ptr = out_row_ptr */

.Lmm_t4_o_loop:
    mov  r10, r13               /* act0 */
    mov  rax, [rsp + 32]        /* act_row_bytes */
    lea  r11, [r10 + rax]       /* act1 */
    lea  r14, [r11 + rax]       /* act2 */
    lea  r15, [r14 + rax]       /* act3 */

    xorps xmm0, xmm0
    xorps xmm1, xmm1
    xorps xmm2, xmm2
    xorps xmm3, xmm3
    mov  r9, [rsp + 24]         /* b_cnt */

.Lmm_t4_blk:
    movss  xmm8, [rdx]
    shufps xmm8, xmm8, 0
    movdqu xmm9,  [rdx + 4]
    movdqu xmm10, [rdx + 20]
    add    rdx, 36

    xorps xmm4, xmm4
    xorps xmm5, xmm5
    xorps xmm6, xmm6
    xorps xmm7, xmm7

    MM4_BYTES16 xmm9,  0
    MM4_BYTES16 xmm10, 64

    mulps xmm4, xmm8
    mulps xmm5, xmm8
    mulps xmm6, xmm8
    mulps xmm7, xmm8
    addps xmm0, xmm4
    addps xmm1, xmm5
    addps xmm2, xmm6
    addps xmm3, xmm7

    add  r10, 128
    add  r11, 128
    add  r14, 128
    add  r15, 128
    sub  r9,  1
    jnz  .Lmm_t4_blk

    HSUM_PS xmm0, xmm14
    HSUM_PS xmm1, xmm14
    HSUM_PS xmm2, xmm14
    HSUM_PS xmm3, xmm14

    test rcx, rcx
    jz   .Lmm_t4_store
    movss xmm8, [rcx]
    add   rcx, 4
    addss xmm0, xmm8
    addss xmm1, xmm8
    addss xmm2, xmm8
    addss xmm3, xmm8

.Lmm_t4_store:
    mov  rax, [rsp + 40]        /* out_row_bytes */
    mov  rsi, rdi
    movss [rsi], xmm0
    add  rsi, rax
    movss [rsi], xmm1
    add  rsi, rax
    movss [rsi], xmm2
    add  rsi, rax
    movss [rsi], xmm3

    add  rdi, 4
    sub  r8,  1
    jnz  .Lmm_t4_o_loop

    mov  rax, [rsp + 32]
    shl  rax, 2
    add  r13, rax               /* act_row_ptr += 4 * act_row_bytes */
    mov  rax, [rsp + 40]
    shl  rax, 2
    add  r12, rax               /* out_row_ptr += 4 * out_row_bytes */
    sub  rbx, 4
    jmp  .Lmm_t4_loop

.Lmm_t1_loop:
    test rbx, rbx
    jz   .Lmm_done

    mov  rdx, [rsp +  0]
    mov  rcx, [rsp +  8]
    mov  r8,  [rsp + 16]
    mov  rdi, r12

.Lmm_t1_o_loop:
    mov  r10, r13
    xorps xmm0, xmm0
    mov  r9, [rsp + 24]

.Lmm_t1_blk:
    movss  xmm8, [rdx]
    shufps xmm8, xmm8, 0
    movdqu xmm9,  [rdx + 4]
    movdqu xmm10, [rdx + 20]
    add    rdx, 36
    xorps  xmm4, xmm4

    MM1_BYTES16 xmm9,  0
    MM1_BYTES16 xmm10, 64

    mulps xmm4, xmm8
    addps xmm0, xmm4
    add   r10, 128
    sub   r9,  1
    jnz   .Lmm_t1_blk

    HSUM_PS xmm0, xmm14
    test rcx, rcx
    jz   .Lmm_t1_store
    addss xmm0, [rcx]
    add   rcx, 4
.Lmm_t1_store:
    movss [rdi], xmm0
    add   rdi, 4
    sub   r8,  1
    jnz   .Lmm_t1_o_loop

    add  r13, [rsp + 32]
    add  r12, [rsp + 40]
    sub  rbx, 1
    jmp  .Lmm_t1_loop

.Lmm_done:
    add  rsp, 48
    pop  r15
    pop  r14
    pop  r13
    pop  r12
    pop  rbx
.Lmm_ret_fast:
    ret

/* ============================================================================
 * 4. void maple_nn_add_residual_f32(float* dst, const float* residual, size_t len);
 *    rdi = dst, rsi = residual, rdx = len
 *    Uses only xmm0..xmm1 (volatile on both SysV and Win64).
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_add_residual_f32)
ENTRY(maple_nn_add_residual_f32):
#ifdef _WIN32
    push rdi
    push rsi
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    call .Lsysv_add_residual_f32
    pop  rsi
    pop  rdi
    ret
.Lsysv_add_residual_f32:
#endif
.Lres_vec:
    cmp  rdx, 4
    jb   .Lres_tail
    movups xmm0, [rdi]
    movups xmm1, [rsi]
    addps  xmm0, xmm1
    movups [rdi], xmm0
    add  rdi, 16
    add  rsi, 16
    sub  rdx, 4
    jmp  .Lres_vec
.Lres_tail:
    test rdx, rdx
    jz   .Lres_done
    movss xmm0, [rdi]
    movss xmm1, [rsi]
    addss xmm0, xmm1
    movss [rdi], xmm0
    add  rdi, 4
    add  rsi, 4
    sub  rdx, 1
    jmp  .Lres_tail
.Lres_done:
    ret

/* ============================================================================
 * 5. void maple_nn_tanh_f32(float* buf, size_t len);
 *    rdi = buf, rsi = len
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_tanh_f32)
ENTRY(maple_nn_tanh_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    call .Lsysv_tanh_f32
    WIN64_EPILOGUE
.Lsysv_tanh_f32:
#endif
    test rsi, rsi
    jz   .Ltanh_done
    push rbp
    mov  rbp, rsp
    and  rsp, -16
    sub  rsp, 64
    LOAD_EXP_CONSTS
    DUP_F32 xmm0, 0x7FFFFFFF
    movaps [rsp +  0], xmm0     /* abs_mask */
    DUP_F32 xmm0, 0x80000000
    movaps [rsp + 16], xmm0     /* sign_mask */
    DUP_F32 xmm0, 0xC0000000
    movaps [rsp + 32], xmm0     /* -2.0 */

.Ltanh_vec:
    cmp  rsi, 4
    jb   .Ltanh_tail
    movups xmm0, [rdi]
    movaps xmm1, xmm0
    andps  xmm1, [rsp + 16]     /* sign(x) */
    movaps [rsp + 48], xmm1     /* save sign(x) */
    andps  xmm0, [rsp +  0]     /* |x| */
    mulps  xmm0, [rsp + 32]     /* -2 * |x| */
    EXP_NEG_4S                  /* xmm0 = e = exp(-2*|x|) */
    movaps xmm1, xmm15          /* 1.0 */
    subps  xmm1, xmm0           /* 1 - e */
    movaps xmm2, xmm15          /* 1.0 */
    addps  xmm2, xmm0           /* 1 + e */
    divps  xmm1, xmm2           /* |tanh(x)| */
    orps   xmm1, [rsp + 48]     /* restore sign */
    movups [rdi], xmm1
    add  rdi, 16
    sub  rsi, 4
    jmp  .Ltanh_vec

.Ltanh_tail:
    test rsi, rsi
    jz   .Ltanh_epilogue
    movss  xmm0, [rdi]
    shufps xmm0, xmm0, 0
    movaps xmm1, xmm0
    andps  xmm1, [rsp + 16]
    movaps [rsp + 48], xmm1
    andps  xmm0, [rsp +  0]
    mulps  xmm0, [rsp + 32]
    EXP_NEG_4S
    movaps xmm1, xmm15
    subps  xmm1, xmm0
    movaps xmm2, xmm15
    addps  xmm2, xmm0
    divps  xmm1, xmm2
    orps   xmm1, [rsp + 48]
    movss  [rdi], xmm1
    add  rdi, 4
    sub  rsi, 1
    jmp  .Ltanh_tail

.Ltanh_epilogue:
    mov  rsp, rbp
    pop  rbp
.Ltanh_done:
    ret

/* ============================================================================
 * 6. void maple_nn_gelu_f32(float* buf, size_t len);
 *    rdi = buf, rsi = len
 *    gelu(x) = 0.5 * x * (1 + tanh(0.7978845608 * (x + 0.044715 * x^3)))
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_gelu_f32)
ENTRY(maple_nn_gelu_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    call .Lsysv_gelu_f32
    WIN64_EPILOGUE
.Lsysv_gelu_f32:
#endif
    test rsi, rsi
    jz   .Lgelu_done
    push rbp
    mov  rbp, rsp
    and  rsp, -16
    sub  rsp, 112
    LOAD_EXP_CONSTS
    DUP_F32 xmm0, 0x7FFFFFFF
    movaps [rsp +  0], xmm0     /* abs_mask */
    DUP_F32 xmm0, 0x80000000
    movaps [rsp + 16], xmm0     /* sign_mask */
    DUP_F32 xmm0, 0xC0000000
    movaps [rsp + 32], xmm0     /* -2.0 */
    DUP_F32 xmm0, 0x3F4C422A
    movaps [rsp + 48], xmm0     /* SQRT_2_OVER_PI */
    DUP_F32 xmm0, 0x3D372713
    movaps [rsp + 64], xmm0     /* GELU_C = 0.044715 */

.Lgelu_vec:
    cmp  rsi, 4
    jb   .Lgelu_tail
    movups xmm1, [rdi]          /* x */
    movaps [rsp + 80], xmm1     /* save x */
    movaps xmm0, xmm1
    mulps  xmm0, xmm1           /* x^2 */
    mulps  xmm0, [rsp + 64]     /* GELU_C * x^2 */
    addps  xmm0, xmm15          /* 1 + GELU_C * x^2 */
    mulps  xmm0, xmm1           /* x + GELU_C * x^3 */
    mulps  xmm0, [rsp + 48]     /* u = sqrt(2/pi) * (...) */
    movaps xmm1, xmm0
    andps  xmm1, [rsp + 16]     /* sign(u) */
    movaps [rsp + 96], xmm1     /* save sign(u) */
    andps  xmm0, [rsp +  0]     /* |u| */
    mulps  xmm0, [rsp + 32]     /* -2 * |u| */
    EXP_NEG_4S                  /* xmm0 = e */
    movaps xmm1, xmm15
    subps  xmm1, xmm0           /* 1 - e */
    movaps xmm2, xmm15
    addps  xmm2, xmm0           /* 1 + e */
    divps  xmm1, xmm2           /* |tanh(u)| */
    orps   xmm1, [rsp + 96]     /* tanh(u) */
    addps  xmm1, xmm15          /* 1 + tanh(u) */
    mulps  xmm1, [rsp + 80]     /* x * (1 + tanh(u)) */
    mulps  xmm1, xmm14          /* 0.5 * x * (1 + tanh(u)) (xmm14 = C2 = 0.5) */
    movups [rdi], xmm1
    add  rdi, 16
    sub  rsi, 4
    jmp  .Lgelu_vec

.Lgelu_tail:
    test rsi, rsi
    jz   .Lgelu_epilogue
    movss  xmm1, [rdi]
    shufps xmm1, xmm1, 0
    movaps [rsp + 80], xmm1
    movaps xmm0, xmm1
    mulps  xmm0, xmm1
    mulps  xmm0, [rsp + 64]
    addps  xmm0, xmm15
    mulps  xmm0, xmm1
    mulps  xmm0, [rsp + 48]
    movaps xmm1, xmm0
    andps  xmm1, [rsp + 16]
    movaps [rsp + 96], xmm1
    andps  xmm0, [rsp +  0]
    mulps  xmm0, [rsp + 32]
    EXP_NEG_4S
    movaps xmm1, xmm15
    subps  xmm1, xmm0
    movaps xmm2, xmm15
    addps  xmm2, xmm0
    divps  xmm1, xmm2
    orps   xmm1, [rsp + 96]
    addps  xmm1, xmm15
    mulps  xmm1, [rsp + 80]
    mulps  xmm1, xmm14
    movss  [rdi], xmm1
    add  rdi, 4
    sub  rsi, 1
    jmp  .Lgelu_tail

.Lgelu_epilogue:
    mov  rsp, rbp
    pop  rbp
.Lgelu_done:
    ret

/* ============================================================================
 * 7. void maple_nn_attn_f32(
 *        float*       out,            // rdi
 *        const float* q,              // rsi
 *        const float* k,              // rdx
 *        const float* v,              // rcx
 *        float*       scores_scratch, // r8
 *        size_t       seq_len,        // r9
 *        size_t       num_heads,      // [rsp + 8]
 *        size_t       head_dim        // [rsp + 16]
 *    );
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_attn_cls_f32)
ENTRY(maple_nn_attn_cls_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]
    mov  r11, [rsp + 248]
    sub  rsp, 16
    mov  [rsp + 0], r10
    mov  [rsp + 8], r11
    call .Lsysv_attn_cls_f32
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_attn_cls_f32:
#endif
    mov  r10, [rsp + 8]
    mov  r11, [rsp + 16]
    test r9,  r9
    jz   .Latt_ret_fast
    test r10, r10
    jz   .Latt_ret_fast
    test r11, r11
    jz   .Latt_ret_fast
    mov  eax, 1                 /* q_rows = 1 ([CLS] row 0 only) */
    jmp  .Latt_common

.p2align 4
.globl ENTRY(maple_nn_attn_f32)
ENTRY(maple_nn_attn_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]       /* num_heads */
    mov  r11, [rsp + 248]       /* head_dim */
    sub  rsp, 16
    mov  [rsp + 0], r10
    mov  [rsp + 8], r11
    call .Lsysv_attn_f32
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_attn_f32:
#endif
    mov  r10, [rsp + 8]         /* num_heads */
    mov  r11, [rsp + 16]        /* head_dim */
    test r9,  r9
    jz   .Latt_ret_fast
    test r10, r10
    jz   .Latt_ret_fast
    test r11, r11
    jz   .Latt_ret_fast
    mov  rax, r9                /* q_rows = seq_len */

.Latt_common:
    push rbp
    mov  rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    and  rsp, -16
    sub  rsp, 160
    /* Frame slots (all 16B aligned base):
     * [rsp +   0] = out
     * [rsp +   8] = q
     * [rsp +  16] = k
     * [rsp +  24] = v
     * [rsp +  32] = scores
     * [rsp +  40] = seq_len
     * [rsp +  48] = num_heads
     * [rsp +  56] = head_dim
     * [rsp +  64] = hidden_bytes
     * [rsp +  72] = h
     * [rsp +  80] = i
     * [rsp +  88] = head_byte_off
     * [rsp +  96] = row_head_off
     * [rsp + 104] = q_rows (seq_len or 1 for [CLS])
     * [rsp + 112] = inv_sqrt_d (4s)
     * [rsp + 128] = max_s / inv_sum (4s)
     * [rsp + 144] = sum_p (4s) */
    mov  [rsp +  0], rdi
    mov  [rsp +  8], rsi
    mov  [rsp + 16], rdx
    mov  [rsp + 24], rcx
    mov  [rsp + 32], r8
    mov  [rsp + 40], r9
    mov  [rsp + 48], r10
    mov  [rsp + 56], r11
    mov  [rsp + 104], rax       /* q_rows */
    mov  rax, r10
    imul rax, r11
    shl  rax, 2
    mov  [rsp + 64], rax        /* hidden_bytes */

    /* inv_sqrt_d = 1.0 / sqrt(head_dim) */
    cvtsi2ss xmm0, r11
    sqrtss   xmm0, xmm0
    mov      eax, 0x3F800000
    movd     xmm1, eax
    divss    xmm1, xmm0
    shufps   xmm1, xmm1, 0
    movaps   [rsp + 112], xmm1

    LOAD_EXP_CONSTS

    xor  rax, rax
    mov  [rsp + 72], rax        /* h = 0 */
.Latt_head_loop:
    mov  rax, [rsp + 72]
    cmp  rax, [rsp + 48]
    jae  .Latt_done
    imul rax, [rsp + 56]
    shl  rax, 2
    mov  [rsp + 88], rax        /* head_byte_off */

    xor  rax, rax
    mov  [rsp + 80], rax        /* i = 0 */
.Latt_i_loop:
    mov  rax, [rsp + 80]
    cmp  rax, [rsp + 104]       /* q_rows */
    jae  .Latt_next_head

    imul rax, [rsp + 64]
    add  rax, [rsp + 88]
    mov  [rsp + 96], rax        /* row_head_off */

    mov  r12, [rsp + 8]
    add  r12, rax               /* q_i_ptr */
    mov  r13, [rsp + 16]
    add  r13, [rsp + 88]        /* k_j_ptr */
    mov  r14, [rsp + 32]        /* s_ptr */
    mov  r15, [rsp + 40]        /* j_rem */
    mov  rbx, [rsp + 64]        /* hidden_bytes */
    mov  eax, 0xFF7FFFFF
    movd xmm4, eax              /* max_s = -FLT_MAX */

.Latt_qk_j_loop:
    mov  rsi, r12               /* q_cur */
    mov  rdx, r13               /* k_cur */
    mov  rcx, [rsp + 56]        /* d_rem */
    xorps xmm0, xmm0
.Latt_qk_vec:
    cmp  rcx, 4
    jb   .Latt_qk_tail
    movups xmm1, [rsi]
    movups xmm2, [rdx]
    mulps  xmm1, xmm2
    addps  xmm0, xmm1
    add  rsi, 16
    add  rdx, 16
    sub  rcx, 4
    jmp  .Latt_qk_vec
.Latt_qk_tail:
    HSUM_PS xmm0, xmm1
.Latt_qk_scalar:
    test rcx, rcx
    jz   .Latt_qk_store
    movss xmm1, [rsi]
    movss xmm2, [rdx]
    mulss xmm1, xmm2
    addss xmm0, xmm1
    add  rsi, 4
    add  rdx, 4
    sub  rcx, 1
    jmp  .Latt_qk_scalar
.Latt_qk_store:
    mulss xmm0, [rsp + 112]     /* * inv_sqrt_d */
    movss [r14], xmm0
    maxss xmm4, xmm0
    add  r14, 4
    add  r13, rbx
    sub  r15, 1
    jnz  .Latt_qk_j_loop

    /* Broadcast max_s into [rsp + 128] */
    shufps xmm4, xmm4, 0
    movaps [rsp + 128], xmm4

    /* Softmax: p[j] = exp(scores[j] - max_s), sum_p */
    xorps xmm0, xmm0
    movaps [rsp + 144], xmm0    /* sum_p = 0 */
    mov  r14, [rsp + 32]        /* s_ptr */
    mov  r15, [rsp + 40]        /* j_rem */
.Latt_sm_vec:
    cmp  r15, 4
    jb   .Latt_sm_tail
    movups xmm0, [r14]
    subps  xmm0, [rsp + 128]
    EXP_NEG_4S
    movups [r14], xmm0
    addps  xmm0, [rsp + 144]
    movaps [rsp + 144], xmm0
    add  r14, 16
    sub  r15, 4
    jmp  .Latt_sm_vec
.Latt_sm_tail:
    movaps xmm0, [rsp + 144]
    HSUM_PS xmm0, xmm1
    movss  [rsp + 144], xmm0
.Latt_sm_scalar:
    test r15, r15
    jz   .Latt_sm_done
    movss  xmm0, [r14]
    subss  xmm0, [rsp + 128]
    shufps xmm0, xmm0, 0
    EXP_NEG_4S
    movss  [r14], xmm0
    addss  xmm0, [rsp + 144]
    movss  [rsp + 144], xmm0
    add  r14, 4
    sub  r15, 1
    jmp  .Latt_sm_scalar
.Latt_sm_done:
    movaps xmm0, xmm15          /* 1.0 */
    divss  xmm0, [rsp + 144]    /* inv_sum */
    shufps xmm0, xmm0, 0
    movaps [rsp + 128], xmm0

    /* Zero out[i, h, 0..head_dim] */
    mov  r12, [rsp + 0]
    add  r12, [rsp + 96]        /* out_i_ptr */
    mov  rdi, r12
    mov  rcx, [rsp + 56]        /* d_rem */
    xorps xmm0, xmm0
.Latt_zero_vec:
    cmp  rcx, 4
    jb   .Latt_zero_scalar
    movups [rdi], xmm0
    add  rdi, 16
    sub  rcx, 4
    jmp  .Latt_zero_vec
.Latt_zero_scalar:
    test rcx, rcx
    jz   .Latt_pv_init
    movss [rdi], xmm0
    add  rdi, 4
    sub  rcx, 1
    jmp  .Latt_zero_scalar

    /* Accumulate out[i, h, d] += p[j] * v[j, h, d] */
.Latt_pv_init:
    mov  r13, [rsp + 24]
    add  r13, [rsp + 88]        /* v_j_ptr */
    mov  r14, [rsp + 32]        /* s_ptr */
    mov  r15, [rsp + 40]        /* j_rem */
.Latt_pv_j_loop:
    movss  xmm3, [r14]          /* w = p[j] */
    shufps xmm3, xmm3, 0
    mov  rdi, r12               /* out_cur */
    mov  rdx, r13               /* v_cur */
    mov  rcx, [rsp + 56]        /* d_rem */
.Latt_pv_vec:
    cmp  rcx, 4
    jb   .Latt_pv_scalar
    movups xmm0, [rdi]
    movups xmm1, [rdx]
    mulps  xmm1, xmm3
    addps  xmm0, xmm1
    movups [rdi], xmm0
    add  rdi, 16
    add  rdx, 16
    sub  rcx, 4
    jmp  .Latt_pv_vec
.Latt_pv_scalar:
    test rcx, rcx
    jz   .Latt_pv_next_j
    movss xmm0, [rdi]
    movss xmm1, [rdx]
    mulss xmm1, xmm3
    addss xmm0, xmm1
    movss [rdi], xmm0
    add  rdi, 4
    add  rdx, 4
    sub  rcx, 1
    jmp  .Latt_pv_scalar
.Latt_pv_next_j:
    add  r14, 4
    add  r13, rbx
    sub  r15, 1
    jnz  .Latt_pv_j_loop

    /* Normalize out[i, h, d] *= inv_sum */
    mov  rdi, r12
    mov  rcx, [rsp + 56]
    movaps xmm2, [rsp + 128]
.Latt_norm_vec:
    cmp  rcx, 4
    jb   .Latt_norm_scalar
    movups xmm0, [rdi]
    mulps  xmm0, xmm2
    movups [rdi], xmm0
    add  rdi, 16
    sub  rcx, 4
    jmp  .Latt_norm_vec
.Latt_norm_scalar:
    test rcx, rcx
    jz   .Latt_next_i
    movss xmm0, [rdi]
    mulss xmm0, xmm2
    movss [rdi], xmm0
    add  rdi, 4
    sub  rcx, 1
    jmp  .Latt_norm_scalar

.Latt_next_i:
    inc  qword ptr [rsp + 80]
    jmp  .Latt_i_loop
.Latt_next_head:
    inc  qword ptr [rsp + 72]
    jmp  .Latt_head_loop

.Latt_done:
    lea  rsp, [rbp - 40]
    pop  r15
    pop  r14
    pop  r13
    pop  r12
    pop  rbx
    pop  rbp
.Latt_ret_fast:
    ret

/* ============================================================================
 * 8. void maple_nn_matvec_f32(
 *        float*       out,     // rdi
 *        const float* x,       // rsi
 *        const float* w,       // rdx
 *        const float* b,       // rcx (nullable)
 *        size_t       in_dim,  // r8
 *        size_t       out_dim  // r9
 *    );
 *    Uses only xmm0..xmm2 (volatile on both SysV and Win64).
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_matvec_f32)
ENTRY(maple_nn_matvec_f32):
#ifdef _WIN32
    push rdi
    push rsi
    sub  rsp, 8
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 64]        /* entry rsp+40; pushed 24 -> rsp+64 */
    mov  r9,  [rsp + 72]        /* entry rsp+48; pushed 24 -> rsp+72 */
    call .Lsysv_matvec_f32
    add  rsp, 8
    pop  rsi
    pop  rdi
    ret
.Lsysv_matvec_f32:
#endif
    test r9, r9
    jz   .Lmv_done
.Lmv_row_loop:
    mov  r10, rsi
    mov  r11, r8
    xorps xmm0, xmm0
.Lmv_vec:
    cmp  r11, 4
    jb   .Lmv_tail
    movups xmm1, [r10]
    movups xmm2, [rdx]
    mulps  xmm1, xmm2
    addps  xmm0, xmm1
    add  r10, 16
    add  rdx, 16
    sub  r11, 4
    jmp  .Lmv_vec
.Lmv_tail:
    HSUM_PS xmm0, xmm1
.Lmv_scalar:
    test r11, r11
    jz   .Lmv_store
    movss xmm1, [r10]
    movss xmm2, [rdx]
    mulss xmm1, xmm2
    addss xmm0, xmm1
    add  r10, 4
    add  rdx, 4
    sub  r11, 1
    jmp  .Lmv_scalar
.Lmv_store:
    test rcx, rcx
    jz   .Lmv_no_bias
    addss xmm0, [rcx]
    add  rcx, 4
.Lmv_no_bias:
    movss [rdi], xmm0
    add  rdi, 4
    sub  r9,  1
    jnz  .Lmv_row_loop
.Lmv_done:
    ret

/* ============================================================================
 * 9. void maple_nn_embed_lookup_q4(
 *        float*          out_f32,    // rdi
 *        const uint8_t*  word_q4,    // rsi  [vocab, hidden/32 * 20]
 *        const float*    pos_f32,    // rdx
 *        const float*    type0_f32,  // rcx
 *        const uint32_t* token_ids,  // r8
 *        size_t          seq_len,    // r9
 *        size_t          hidden,     // [rsp + 8]
 *        uint32_t        pad_idx     // [rsp + 16]
 *    );
 * Unpacks 16 packed bytes -> 32 signed i8 in [-8..7] (low nibble = elem 0..15,
 * high nibble = elem 16..31) using baseline SSE2 psrlw + pand + psubb.
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_embed_lookup_q4)
ENTRY(maple_nn_embed_lookup_q4):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]       /* hidden */
    mov  r11, [rsp + 248]       /* pad_idx */
    sub  rsp, 16
    mov  [rsp + 0], r10
    mov  [rsp + 8], r11
    call .Lsysv_embed_lookup_q4
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_embed_lookup_q4:
#endif
    push rbx
    push r12
    push r13
    push r14
    push r15

    mov  r10, [rsp + 48]        /* hidden */
    mov  eax, [rsp + 56]        /* pad_idx */
    test r9, r9
    jz   .Lemb4_done
    test r10, r10
    jz   .Lemb4_done

    mov    ebx, 0x0F0F0F0F
    movd   xmm14, ebx
    pshufd xmm14, xmm14, 0
    mov    ebx, 0x08080808
    movd   xmm15, ebx
    pshufd xmm15, xmm15, 0

    mov  r11, r10
    shr  r11, 5                 /* blocks_per_row = hidden / 32 */
    imul r12, r11, 20           /* row_bytes = blocks * 20 */
    mov  r13, r10
    shl  r13, 2                 /* hidden_bytes = hidden * 4 */

    add  eax, 1                 /* pos_id = pad_idx + 1 */
    imul rax, r13               /* pos_byte_off */
    lea  r14, [rdx + rax]       /* pos_row */

    mov  rbx, r9                /* seq_len remaining */
.Lemb4_tok_loop:
    mov  eax, [r8]
    add  r8, 4
    imul rax, r12
    lea  r15, [rsi + rax]
    mov  rdx, r14
    mov  r9,  rcx
    mov  r10, r11

.Lemb4_blk_loop:
    movss  xmm0, [r15]
    shufps xmm0, xmm0, 0
    movdqu xmm1, [r15 + 4]
    movdqa xmm2, xmm1
    pand   xmm1, xmm14
    psrlw  xmm2, 4
    pand   xmm2, xmm14
    psubb  xmm1, xmm15
    psubb  xmm2, xmm15
    add    r15, 20

    /* bytes 0..7 */
    movdqa    xmm3, xmm1
    punpcklbw xmm3, xmm3
    movdqa    xmm4, xmm3
    punpcklwd xmm4, xmm4
    psrad     xmm4, 24
    cvtdq2ps  xmm4, xmm4
    mulps     xmm4, xmm0
    movups    xmm5, [rdx]
    movups    xmm6, [r9]
    addps     xmm5, xmm6
    addps     xmm4, xmm5
    movups    [rdi], xmm4

    punpckhwd xmm3, xmm3
    psrad     xmm3, 24
    cvtdq2ps  xmm3, xmm3
    mulps     xmm3, xmm0
    movups    xmm5, [rdx + 16]
    movups    xmm6, [r9 + 16]
    addps     xmm5, xmm6
    addps     xmm3, xmm5
    movups    [rdi + 16], xmm3

    /* bytes 8..15 */
    punpckhbw xmm1, xmm1
    movdqa    xmm4, xmm1
    punpcklwd xmm4, xmm4
    psrad     xmm4, 24
    cvtdq2ps  xmm4, xmm4
    mulps     xmm4, xmm0
    movups    xmm5, [rdx + 32]
    movups    xmm6, [r9 + 32]
    addps     xmm5, xmm6
    addps     xmm4, xmm5
    movups    [rdi + 32], xmm4

    punpckhwd xmm1, xmm1
    psrad     xmm1, 24
    cvtdq2ps  xmm1, xmm1
    mulps     xmm1, xmm0
    movups    xmm5, [rdx + 48]
    movups    xmm6, [r9 + 48]
    addps     xmm5, xmm6
    addps     xmm1, xmm5
    movups    [rdi + 48], xmm1

    /* bytes 16..23 */
    movdqa    xmm3, xmm2
    punpcklbw xmm3, xmm3
    movdqa    xmm4, xmm3
    punpcklwd xmm4, xmm4
    psrad     xmm4, 24
    cvtdq2ps  xmm4, xmm4
    mulps     xmm4, xmm0
    movups    xmm5, [rdx + 64]
    movups    xmm6, [r9 + 64]
    addps     xmm5, xmm6
    addps     xmm4, xmm5
    movups    [rdi + 64], xmm4

    punpckhwd xmm3, xmm3
    psrad     xmm3, 24
    cvtdq2ps  xmm3, xmm3
    mulps     xmm3, xmm0
    movups    xmm5, [rdx + 80]
    movups    xmm6, [r9 + 80]
    addps     xmm5, xmm6
    addps     xmm3, xmm5
    movups    [rdi + 80], xmm3

    /* bytes 24..31 */
    punpckhbw xmm2, xmm2
    movdqa    xmm4, xmm2
    punpcklwd xmm4, xmm4
    psrad     xmm4, 24
    cvtdq2ps  xmm4, xmm4
    mulps     xmm4, xmm0
    movups    xmm5, [rdx + 96]
    movups    xmm6, [r9 + 96]
    addps     xmm5, xmm6
    addps     xmm4, xmm5
    movups    [rdi + 96], xmm4

    punpckhwd xmm2, xmm2
    psrad     xmm2, 24
    cvtdq2ps  xmm2, xmm2
    mulps     xmm2, xmm0
    movups    xmm5, [rdx + 112]
    movups    xmm6, [r9 + 112]
    addps     xmm5, xmm6
    addps     xmm2, xmm5
    movups    [rdi + 112], xmm2

    add  rdi, 128
    add  rdx, 128
    add  r9,  128
    sub  r10, 1
    jnz  .Lemb4_blk_loop

    add  r14, r13
    sub  rbx, 1
    jnz  .Lemb4_tok_loop

.Lemb4_done:
    pop  r15
    pop  r14
    pop  r13
    pop  r12
    pop  rbx
    ret

/* ============================================================================
 * 10. void maple_nn_q4_matmul_f32(
 *         float*         out,       // rdi
 *         const float*   act_f32,   // rsi
 *         const uint8_t* weight_q4, // rdx  [out_dim, in_dim/32 * 20]
 *         const float*   bias_f32,  // rcx (nullable)
 *         size_t         seq_len,   // r8
 *         size_t         in_dim,    // r9  (multiple of 32)
 *         size_t         out_dim    // [rsp + 8]
 *     );
 * Baseline x86-64 SSE2 Q4_0 matmul (4 tokens x 1 output row, 1x1 tail).
 * Keeps xmm14 = 0x0F mask, xmm15 = 0x08 offset; HSUM_PS uses xmm11.
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_q4_matmul_f32)
ENTRY(maple_nn_q4_matmul_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]       /* out_dim */
    sub  rsp, 16
    mov  [rsp + 0], r10
    call .Lsysv_q4_matmul_f32
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_q4_matmul_f32:
#endif
    mov  rax, [rsp + 8]         /* out_dim */
    test r8, r8
    jz   .Lmm4_ret_fast
    test r9, r9
    jz   .Lmm4_ret_fast
    test rax, rax
    jz   .Lmm4_ret_fast

    push rbx
    push r12
    push r13
    push r14
    push r15
    sub  rsp, 48
    mov  [rsp +  0], rdx
    mov  [rsp +  8], rcx
    mov  [rsp + 16], rax
    mov  r10, r9
    shr  r10, 5
    mov  [rsp + 24], r10
    mov  r10, r9
    shl  r10, 2
    mov  [rsp + 32], r10
    mov  r10, rax
    shl  r10, 2
    mov  [rsp + 40], r10

    mov    ebx, 0x0F0F0F0F
    movd   xmm14, ebx
    pshufd xmm14, xmm14, 0
    mov    ebx, 0x08080808
    movd   xmm15, ebx
    pshufd xmm15, xmm15, 0

    mov  r12, rdi
    mov  r13, rsi
    mov  rbx, r8

.Lmm4_t4_loop:
    cmp  rbx, 4
    jb   .Lmm4_t1_loop

    mov  rdx, [rsp +  0]
    mov  rcx, [rsp +  8]
    mov  r8,  [rsp + 16]
    mov  rdi, r12

.Lmm4_t4_o_loop:
    mov  r10, r13
    mov  rax, [rsp + 32]
    lea  r11, [r10 + rax]
    lea  r14, [r11 + rax]
    lea  r15, [r14 + rax]

    xorps xmm0, xmm0
    xorps xmm1, xmm1
    xorps xmm2, xmm2
    xorps xmm3, xmm3
    mov  r9, [rsp + 24]

.Lmm4_t4_blk:
    movss  xmm8, [rdx]
    shufps xmm8, xmm8, 0
    movdqu xmm9,  [rdx + 4]
    movdqa xmm10, xmm9
    pand   xmm9,  xmm14
    psrlw  xmm10, 4
    pand   xmm10, xmm14
    psubb  xmm9,  xmm15
    psubb  xmm10, xmm15
    add    rdx, 20

    xorps xmm4, xmm4
    xorps xmm5, xmm5
    xorps xmm6, xmm6
    xorps xmm7, xmm7

    MM4_BYTES16 xmm9,  0
    MM4_BYTES16 xmm10, 64

    mulps xmm4, xmm8
    mulps xmm5, xmm8
    mulps xmm6, xmm8
    mulps xmm7, xmm8
    addps xmm0, xmm4
    addps xmm1, xmm5
    addps xmm2, xmm6
    addps xmm3, xmm7

    add  r10, 128
    add  r11, 128
    add  r14, 128
    add  r15, 128
    sub  r9,  1
    jnz  .Lmm4_t4_blk

    HSUM_PS xmm0, xmm11
    HSUM_PS xmm1, xmm11
    HSUM_PS xmm2, xmm11
    HSUM_PS xmm3, xmm11

    test rcx, rcx
    jz   .Lmm4_t4_store
    movss xmm8, [rcx]
    add   rcx, 4
    addss xmm0, xmm8
    addss xmm1, xmm8
    addss xmm2, xmm8
    addss xmm3, xmm8

.Lmm4_t4_store:
    mov  rax, [rsp + 40]
    mov  rsi, rdi
    movss [rsi], xmm0
    add  rsi, rax
    movss [rsi], xmm1
    add  rsi, rax
    movss [rsi], xmm2
    add  rsi, rax
    movss [rsi], xmm3

    add  rdi, 4
    sub  r8,  1
    jnz  .Lmm4_t4_o_loop

    mov  rax, [rsp + 32]
    shl  rax, 2
    add  r13, rax
    mov  rax, [rsp + 40]
    shl  rax, 2
    add  r12, rax
    sub  rbx, 4
    jmp  .Lmm4_t4_loop

.Lmm4_t1_loop:
    test rbx, rbx
    jz   .Lmm4_done

    mov  rdx, [rsp +  0]
    mov  rcx, [rsp +  8]
    mov  r8,  [rsp + 16]
    mov  rdi, r12

.Lmm4_t1_o_loop:
    mov  r10, r13
    xorps xmm0, xmm0
    mov  r9, [rsp + 24]

.Lmm4_t1_blk:
    movss  xmm8, [rdx]
    shufps xmm8, xmm8, 0
    movdqu xmm9,  [rdx + 4]
    movdqa xmm10, xmm9
    pand   xmm9,  xmm14
    psrlw  xmm10, 4
    pand   xmm10, xmm14
    psubb  xmm9,  xmm15
    psubb  xmm10, xmm15
    add    rdx, 20
    xorps  xmm4, xmm4

    MM1_BYTES16 xmm9,  0
    MM1_BYTES16 xmm10, 64

    mulps xmm4, xmm8
    addps xmm0, xmm4
    add   r10, 128
    sub   r9,  1
    jnz   .Lmm4_t1_blk

    HSUM_PS xmm0, xmm11
    test rcx, rcx
    jz   .Lmm4_t1_store
    addss xmm0, [rcx]
    add   rcx, 4
.Lmm4_t1_store:
    movss [rdi], xmm0
    add   rdi, 4
    sub   r8,  1
    jnz   .Lmm4_t1_o_loop

    add  r13, [rsp + 32]
    add  r12, [rsp + 40]
    sub  rbx, 1
    jmp  .Lmm4_t1_loop

.Lmm4_done:
    add  rsp, 48
    pop  r15
    pop  r14
    pop  r13
    pop  r12
    pop  rbx
.Lmm4_ret_fast:
    ret

/* ============================================================================
 * AVX2 + FMA FAST PATHS (runtime-dispatched via avx2 && fma).
 * Every AVX2 entry executes `vzeroupper` before returning to avoid AVX-SSE
 * transition penalties on both SysV AMD64 and Win64 ABIs.
 * ============================================================================ */

/* Exact round-to-nearest ties-away-from-zero for 8 floats in \xreg -> i32 in \xreg.
 * Expects ymm10 = abs_mask, ymm11 = 0.5f, ymm12 = sign_mask, ymm13 = 1.0f.
 * Clobbers ymm4, ymm5, ymm6. */
.macro AVX2_ROUND_AWAY xreg
    vroundps \xreg, \xreg, 3         /* trunc */
    vsubps   ymm5, ymm4, \xreg       /* frac = orig - trunc */
    vandps   ymm5, ymm5, ymm10       /* |frac| */
    vcmpps   ymm5, ymm5, ymm11, 13   /* |frac| >= 0.5f (GE_OS) */
    vandps   ymm6, ymm4, ymm12       /* sign(orig) */
    vorps    ymm6, ymm6, ymm13       /* copysign(1.0f, orig) */
    vandps   ymm5, ymm5, ymm6
    vaddps   \xreg, \xreg, ymm5
    vcvtps2dq \xreg, \xreg
.endm

/* ============================================================================
 * 11. void maple_nn_quantize_act_q8_avx2(
 *         uint8_t*     dst_q8,  // rdi [rows, in_dim/32 * 36]
 *         const float* src_f32, // rsi [rows, in_dim]
 *         size_t       rows,    // rdx
 *         size_t       in_dim   // rcx (multiple of 32)
 *     );
 * Quantizes contiguous f32 activations into Q8_0_F32 blocks (f32 scale + 32 i8).
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_quantize_act_q8_avx2)
ENTRY(maple_nn_quantize_act_q8_avx2):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    call .Lsysv_quantize_act_q8_avx2
    WIN64_EPILOGUE
.Lsysv_quantize_act_q8_avx2:
#endif
    test rdx, rdx
    jz   .Lqa2_ret_fast
    shr  rcx, 5                 /* blocks_per_row = in_dim / 32 */
    test rcx, rcx
    jz   .Lqa2_ret_fast
    imul rcx, rdx               /* total_blocks */

    mov  eax, 0x42FE0000        /* 127.0f */
    vmovd xmm9, eax
    vbroadcastss ymm9, xmm9
    mov  eax, 0x7FFFFFFF        /* abs_mask */
    vmovd xmm10, eax
    vbroadcastss ymm10, xmm10
    mov  eax, 0x3F000000        /* 0.5f */
    vmovd xmm11, eax
    vbroadcastss ymm11, xmm11
    mov  eax, 0x80000000        /* sign_mask */
    vmovd xmm12, eax
    vbroadcastss ymm12, xmm12
    mov  eax, 0x3F800000        /* 1.0f */
    vmovd xmm13, eax
    vbroadcastss ymm13, xmm13
    mov  eax, -127
    vmovd xmm14, eax
    vpbroadcastd ymm14, xmm14
    mov  eax, 127
    vmovd xmm15, eax
    vpbroadcastd ymm15, xmm15

.Lqa2_blk_loop:
    vmovups ymm0, [rsi +  0]
    vmovups ymm1, [rsi + 32]
    vmovups ymm2, [rsi + 64]
    vmovups ymm3, [rsi + 96]
    add     rsi, 128

    vandps  ymm4, ymm0, ymm10
    vandps  ymm5, ymm1, ymm10
    vandps  ymm6, ymm2, ymm10
    vandps  ymm7, ymm3, ymm10
    vmaxps  ymm4, ymm4, ymm5
    vmaxps  ymm6, ymm6, ymm7
    vmaxps  ymm4, ymm4, ymm6
    vextractf128 xmm5, ymm4, 1
    vmaxps  xmm4, xmm4, xmm5
    vshufps xmm5, xmm4, xmm4, 0xB1
    vmaxps  xmm4, xmm4, xmm5
    vmovhlps xmm5, xmm5, xmm4
    vmaxss  xmm4, xmm4, xmm5    /* max_abs in xmm4[0] */

    vxorps  xmm5, xmm5, xmm5
    vucomiss xmm4, xmm5
    jbe     .Lqa2_zero_scale
    vdivss  xmm6, xmm4, xmm9    /* scale = max_abs / 127.0 */
    vdivss  xmm7, xmm9, xmm4    /* inv_scale = 127.0 / max_abs */
    jmp     .Lqa2_scale_ok
.Lqa2_zero_scale:
    vxorps  xmm6, xmm6, xmm6
    vxorps  xmm7, xmm7, xmm7
.Lqa2_scale_ok:
    vmovss  [rdi], xmm6
    vbroadcastss ymm8, xmm7

    vmulps  ymm4, ymm0, ymm8
    vmovaps ymm0, ymm4
    AVX2_ROUND_AWAY ymm0
    vpmaxsd ymm0, ymm0, ymm14
    vpminsd ymm0, ymm0, ymm15

    vmulps  ymm4, ymm1, ymm8
    vmovaps ymm1, ymm4
    AVX2_ROUND_AWAY ymm1
    vpmaxsd ymm1, ymm1, ymm14
    vpminsd ymm1, ymm1, ymm15

    vmulps  ymm4, ymm2, ymm8
    vmovaps ymm2, ymm4
    AVX2_ROUND_AWAY ymm2
    vpmaxsd ymm2, ymm2, ymm14
    vpminsd ymm2, ymm2, ymm15

    vmulps  ymm4, ymm3, ymm8
    vmovaps ymm3, ymm4
    AVX2_ROUND_AWAY ymm3
    vpmaxsd ymm3, ymm3, ymm14
    vpminsd ymm3, ymm3, ymm15

    vpackssdw ymm0, ymm0, ymm1
    vpermq    ymm0, ymm0, 0xD8  /* elems 0..15 as i16 */
    vpackssdw ymm2, ymm2, ymm3
    vpermq    ymm2, ymm2, 0xD8  /* elems 16..31 as i16 */
    vpacksswb ymm0, ymm0, ymm2
    vpermq    ymm0, ymm0, 0xD8  /* elems 0..31 as i8 */
    vmovdqu   [rdi + 4], ymm0

    add  rdi, 36
    sub  rcx, 1
    jnz  .Lqa2_blk_loop

    vzeroupper
.Lqa2_ret_fast:
    ret

/* ============================================================================
 * Shared AVX2+FMA MatMul macro (4 output rows x 2 tokens, 4x1 and 1x1 tails).
 * Parameter is_q4: 1 for Q4_0 (20B/blk), 0 for Q8_0 (36B/blk).
 * Exact signed dot product via vpsignb + vpmaddubsw + vpmaddwd + vfmadd231ps:
 *   Q8_0: max |128 * 127 + 128 * 127| = 32,512 <= 32,767 (0 saturation).
 *   Q4_0: max |  8 * 127 +   8 * 127| =  2,032 <= 32,767 (0 saturation).
 * Stack layout (32B aligned rsp):
 *   [rsp +  0]: w_base         [rsp +  8]: bias_base
 *   [rsp + 16]: out_dim        [rsp + 24]: blocks
 *   [rsp + 32]: w_row_bytes    [rsp + 40]: a_row_bytes
 *   [rsp + 48]: out_row_bytes  [rsp + 56]: seq_len
 *   [rsp + 64]: 0x08 * 32      [rsp + 96]: 0x0F * 32
 * ============================================================================ */
.macro AVX2_LOAD_W32 wptr, is_q4
.if \is_q4
    vmovdqu     xmm10, [\wptr + 4]
    vpsrlw      xmm11, xmm10, 4
    vpand       xmm10, xmm10, xmmword ptr [rsp + 96]
    vpand       xmm11, xmm11, xmmword ptr [rsp + 96]
    vinserti128 ymm10, ymm10, xmm11, 1
    vpsubb      ymm10, ymm10, ymmword ptr [rsp + 64]
.else
    vmovdqu     ymm10, [\wptr + 4]
.endif
.endm

.macro AVX2_DOT_OUT_T2 acc0, acc1, wptr, is_q4
    vbroadcastss ymm14, dword ptr [\wptr]
    AVX2_LOAD_W32 \wptr, \is_q4
.if \is_q4
    add \wptr, 20
.else
    add \wptr, 36
.endif
    vpsignb    ymm11, ymm10, ymm10        /* |w| as u8 in [0..128] */
    vpsignb    ymm12, ymm8,  ymm10        /* sign(w) * a0 */
    vpsignb    ymm13, ymm9,  ymm10        /* sign(w) * a1 */
    vpmaddubsw ymm12, ymm11, ymm12
    vpmaddubsw ymm13, ymm11, ymm13
    vpmaddwd   ymm12, ymm12, ymm15        /* 8 x i32 dot for t0 */
    vpmaddwd   ymm13, ymm13, ymm15        /* 8 x i32 dot for t1 */
    vcvtdq2ps  ymm12, ymm12
    vcvtdq2ps  ymm13, ymm13
    vbroadcastss ymm11, dword ptr [r9]    /* sa0 */
    vmulps     ymm11, ymm14, ymm11
    vfmadd231ps \acc0, ymm12, ymm11
    vbroadcastss ymm11, dword ptr [r10]   /* sa1 */
    vmulps     ymm14, ymm14, ymm11
    vfmadd231ps \acc1, ymm13, ymm14
.endm

.macro AVX2_DOT_OUT_T1 acc0, wptr, is_q4
    vbroadcastss ymm14, dword ptr [\wptr]
    AVX2_LOAD_W32 \wptr, \is_q4
.if \is_q4
    add \wptr, 20
.else
    add \wptr, 36
.endif
    vpsignb    ymm11, ymm10, ymm10
    vpsignb    ymm12, ymm8,  ymm10
    vpmaddubsw ymm12, ymm11, ymm12
    vpmaddwd   ymm12, ymm12, ymm15
    vcvtdq2ps  ymm12, ymm12
    vbroadcastss ymm11, dword ptr [r9]    /* sa0 */
    vmulps     ymm11, ymm14, ymm11
    vfmadd231ps \acc0, ymm12, ymm11
.endm

/* Horizontal sum of ymm0..ymm3 -> xmm0 = [sum0, sum1, sum2, sum3]. Clobbers ymm12. */
.macro AVX2_HSUM4_X y0, x0, y1, x1, y2, x2, y3, x3
    vextractf128 xmm12, \y0, 1
    vaddps       \x0, \x0, xmm12
    vextractf128 xmm12, \y1, 1
    vaddps       \x1, \x1, xmm12
    vextractf128 xmm12, \y2, 1
    vaddps       \x2, \x2, xmm12
    vextractf128 xmm12, \y3, 1
    vaddps       \x3, \x3, xmm12
    vhaddps      \x0, \x0, \x1
    vhaddps      \x2, \x2, \x3
    vhaddps      \x0, \x0, \x2
.endm

.macro AVX2_MATMUL_BODY pfx, is_q4
    mov  rax, [rsp + 8]         /* out_dim */
    test r8, r8
    jz   .L\pfx\()_ret_fast
    test r9, r9
    jz   .L\pfx\()_ret_fast
    test rax, rax
    jz   .L\pfx\()_ret_fast

    push rbp
    mov  rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    and  rsp, -32
    sub  rsp, 128

    mov  [rsp +  0], rdx        /* w_base */
    mov  [rsp +  8], rcx        /* bias_base */
    mov  [rsp + 16], rax        /* out_dim */
    mov  r10, r9
    shr  r10, 5                 /* blocks = in_dim / 32 */
    mov  [rsp + 24], r10
.if \is_q4
    imul r11, r10, 20           /* w_row_bytes = blocks * 20 */
.else
    imul r11, r10, 36           /* w_row_bytes = blocks * 36 */
.endif
    mov  [rsp + 32], r11
    imul r11, r10, 36           /* a_row_bytes = blocks * 36 */
    mov  [rsp + 40], r11
    mov  r11, rax
    shl  r11, 2                 /* out_row_bytes = out_dim * 4 */
    mov  [rsp + 48], r11
    mov  [rsp + 56], r8         /* seq_len */

    /* ymm15 = 1i16 x 16; [rsp+64] = 0x08 x 32; [rsp+96] = 0x0F x 32 */
    mov          ebx, 0x00010001
    vmovd        xmm15, ebx
    vpbroadcastd ymm15, xmm15
    mov          ebx, 0x08080808
    vmovd        xmm14, ebx
    vpbroadcastd ymm14, xmm14
    vmovdqa      [rsp + 64], ymm14
    mov          ebx, 0x0F0F0F0F
    vmovd        xmm14, ebx
    vpbroadcastd ymm14, xmm14
    vmovdqa      [rsp + 96], ymm14

    mov  r12, rdi               /* out_col_ptr */
    mov  r13, [rsp + 0]         /* w_ptr0 */
    mov  rbx, [rsp + 16]        /* o_rem = out_dim */

.L\pfx\()_o4_loop:
    cmp  rbx, 4
    jb   .L\pfx\()_o1_loop

    mov  r14, rsi               /* a_base */
    mov  r15, r12               /* out_cur */
    mov  r8,  [rsp + 56]        /* t_rem = seq_len */

.L\pfx\()_t2_loop:
    cmp  r8, 2
    jb   .L\pfx\()_t1_o4_loop

    mov  rax, [rsp + 32]        /* w_row_bytes */
    mov  rdi, r13               /* w0 */
    lea  rdx, [rdi + rax]       /* w1 */
    lea  r11, [rdx + rax]       /* w2 */
    lea  rcx, [r11 + rax]       /* w3 */
    mov  r9,  r14               /* a0 */
    mov  rax, [rsp + 40]        /* a_row_bytes */
    lea  r10, [r9 + rax]        /* a1 */

    vxorps ymm0, ymm0, ymm0
    vxorps ymm1, ymm1, ymm1
    vxorps ymm2, ymm2, ymm2
    vxorps ymm3, ymm3, ymm3
    vxorps ymm4, ymm4, ymm4
    vxorps ymm5, ymm5, ymm5
    vxorps ymm6, ymm6, ymm6
    vxorps ymm7, ymm7, ymm7

    mov  rax, [rsp + 24]        /* b_cnt */
.L\pfx\()_t2_o4_blk:
    vmovdqu ymm8, [r9 + 4]
    vmovdqu ymm9, [r10 + 4]
    AVX2_DOT_OUT_T2 ymm0, ymm4, rdi, \is_q4
    AVX2_DOT_OUT_T2 ymm1, ymm5, rdx, \is_q4
    AVX2_DOT_OUT_T2 ymm2, ymm6, r11, \is_q4
    AVX2_DOT_OUT_T2 ymm3, ymm7, rcx, \is_q4
    add  r9,  36
    add  r10, 36
    sub  rax, 1
    jnz  .L\pfx\()_t2_o4_blk

    AVX2_HSUM4_X ymm0, xmm0, ymm1, xmm1, ymm2, xmm2, ymm3, xmm3
    AVX2_HSUM4_X ymm4, xmm4, ymm5, xmm5, ymm6, xmm6, ymm7, xmm7

    mov  rcx, [rsp + 8]         /* bias_ptr */
    test rcx, rcx
    jz   .L\pfx\()_t2_store
    vmovups xmm12, [rcx]
    vaddps  xmm0, xmm0, xmm12
    vaddps  xmm4, xmm4, xmm12
.L\pfx\()_t2_store:
    vmovups [r15], xmm0
    mov     rax, [rsp + 48]     /* out_row_bytes */
    vmovups [r15 + rax], xmm4

    mov  rax, [rsp + 40]
    lea  r14, [r14 + rax * 2]
    mov  rax, [rsp + 48]
    lea  r15, [r15 + rax * 2]
    sub  r8, 2
    jmp  .L\pfx\()_t2_loop

.L\pfx\()_t1_o4_loop:
    test r8, r8
    jz   .L\pfx\()_o4_next

    mov  rax, [rsp + 32]
    mov  rdi, r13
    lea  rdx, [rdi + rax]
    lea  r11, [rdx + rax]
    lea  rcx, [r11 + rax]
    mov  r9,  r14

    vxorps ymm0, ymm0, ymm0
    vxorps ymm1, ymm1, ymm1
    vxorps ymm2, ymm2, ymm2
    vxorps ymm3, ymm3, ymm3

    mov  rax, [rsp + 24]
.L\pfx\()_t1_o4_blk:
    vmovdqu ymm8, [r9 + 4]
    AVX2_DOT_OUT_T1 ymm0, rdi, \is_q4
    AVX2_DOT_OUT_T1 ymm1, rdx, \is_q4
    AVX2_DOT_OUT_T1 ymm2, r11, \is_q4
    AVX2_DOT_OUT_T1 ymm3, rcx, \is_q4
    add  r9, 36
    sub  rax, 1
    jnz  .L\pfx\()_t1_o4_blk

    AVX2_HSUM4_X ymm0, xmm0, ymm1, xmm1, ymm2, xmm2, ymm3, xmm3
    mov  rcx, [rsp + 8]
    test rcx, rcx
    jz   .L\pfx\()_t1_o4_store
    vmovups xmm12, [rcx]
    vaddps  xmm0, xmm0, xmm12
.L\pfx\()_t1_o4_store:
    vmovups [r15], xmm0

.L\pfx\()_o4_next:
    mov  rcx, [rsp + 8]
    test rcx, rcx
    jz   .L\pfx\()_o4_adv
    add  qword ptr [rsp + 8], 16
.L\pfx\()_o4_adv:
    mov  rax, [rsp + 32]
    lea  r13, [r13 + rax * 4]
    add  r12, 16
    sub  rbx, 4
    jmp  .L\pfx\()_o4_loop

.L\pfx\()_o1_loop:
    test rbx, rbx
    jz   .L\pfx\()_done

    mov  r14, rsi
    mov  r15, r12
    mov  r8,  [rsp + 56]
.L\pfx\()_t1_o1_loop:
    mov  rdi, r13
    mov  r9,  r14
    vxorps ymm0, ymm0, ymm0
    mov  rax, [rsp + 24]
.L\pfx\()_t1_o1_blk:
    vmovdqu ymm8, [r9 + 4]
    AVX2_DOT_OUT_T1 ymm0, rdi, \is_q4
    add  r9, 36
    sub  rax, 1
    jnz  .L\pfx\()_t1_o1_blk

    vextractf128 xmm12, ymm0, 1
    vaddps       xmm0, xmm0, xmm12
    vhaddps      xmm0, xmm0, xmm0
    vhaddps      xmm0, xmm0, xmm0
    mov  rcx, [rsp + 8]
    test rcx, rcx
    jz   .L\pfx\()_t1_o1_store
    vaddss xmm0, xmm0, dword ptr [rcx]
.L\pfx\()_t1_o1_store:
    vmovss [r15], xmm0
    add  r14, [rsp + 40]
    add  r15, [rsp + 48]
    sub  r8, 1
    jnz  .L\pfx\()_t1_o1_loop

    mov  rcx, [rsp + 8]
    test rcx, rcx
    jz   .L\pfx\()_o1_adv
    add  qword ptr [rsp + 8], 4
.L\pfx\()_o1_adv:
    add  r13, [rsp + 32]
    add  r12, 4
    sub  rbx, 1
    jmp  .L\pfx\()_o1_loop

.L\pfx\()_done:
    vzeroupper
    lea  rsp, [rbp - 40]
    pop  r15
    pop  r14
    pop  r13
    pop  r12
    pop  rbx
    pop  rbp
.L\pfx\()_ret_fast:
    ret
.endm

/* ============================================================================
 * 12. void maple_nn_q4_q8_matmul_avx2_f32(...)
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_q4_q8_matmul_avx2_f32)
ENTRY(maple_nn_q4_q8_matmul_avx2_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]
    sub  rsp, 16
    mov  [rsp + 0], r10
    call .Lsysv_q4_q8_matmul_avx2_f32
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_q4_q8_matmul_avx2_f32:
#endif
    AVX2_MATMUL_BODY avx4, 1

/* ============================================================================
 * 13. void maple_nn_q8_q8_matmul_avx2_f32(...)
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_nn_q8_q8_matmul_avx2_f32)
ENTRY(maple_nn_q8_q8_matmul_avx2_f32):
#ifdef _WIN32
    WIN64_PROLOGUE
    mov  rdi, rcx
    mov  rsi, rdx
    mov  rdx, r8
    mov  rcx, r9
    mov  r8,  [rsp + 224]
    mov  r9,  [rsp + 232]
    mov  r10, [rsp + 240]
    sub  rsp, 16
    mov  [rsp + 0], r10
    call .Lsysv_q8_q8_matmul_avx2_f32
    add  rsp, 16
    WIN64_EPILOGUE
.Lsysv_q8_q8_matmul_avx2_f32:
#endif
    AVX2_MATMUL_BODY avx8, 0
