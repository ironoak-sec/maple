/* Maple hand-written AArch64 NEON assembly runtime (macOS Mach-O & Linux ELF).
 * Zero heap allocations, zero libc calls, strict bounds checking on all buffers.
 * Uses only caller-saved NEON registers v0..v6 (preserving callee-saved d8..d15). */

#ifdef __APPLE__
#define ENTRY(name) _##name
#else
#define ENTRY(name) name
#endif

/* Status codes */
#define MAPLE_OK           0
#define MAPLE_ERR_BAD_ABI -1
#define MAPLE_ERR_NULL_PTR -2
#define MAPLE_ERR_HIT_CAP -3
#define MAPLE_ERR_LINE_CAP -4
#define MAPLE_ERR_BAD_CFG -5

#define MAPLE_ABI_VERSION  3
#define MAPLE_NO_BLOCK     0xFFFFFFFF
#define MAPLE_NO_ORIGIN    0xFFFFFFFF

/* Const tags */
#define CONST_INT          1
#define CONST_STR          2

/* MapleSolveCtx offsets (ABI v3, 144 bytes) */
#define CTX_ABI_VERSION        0
#define CTX_NUM_BLOCKS         4
#define CTX_NUM_VARS           8
#define CTX_NUM_INSTS          12
#define CTX_BLOCKS             16
#define CTX_INSTS              24
#define CTX_SUMMARIES          32
#define CTX_NUM_SUMMARIES      40
#define CTX_MAX_ITERS          44
#define CTX_IN_STATES          48
#define CTX_OUT_STATES         56
#define CTX_ORIGINS            64
#define CTX_BLOCK_REACH        72
#define CTX_KEY_TABLE          80
#define CTX_KEY_CAP            88
#define CTX_HIT_CAP            92
#define CTX_HITS               96
#define CTX_HIT_COUNT          104
#define CTX_ITERS_RUN          108
#define CTX_OUT_SUMMARY        112
#define CTX_CHARSET_MASKS      120
#define CTX_NUM_CHARSET_MASKS  128

/* MapleMnetView offsets (48 bytes) */
#define MNET_W1                0
#define MNET_B1                8
#define MNET_W2                16
#define MNET_B2                24
#define MNET_INPUT_DIM         32
#define MNET_HIDDEN_DIM        36
#define MNET_NUM_CLASSES       40
#define MNET_SHIFT1            44

/* Stack frame offsets for maple_solve_cfg (relative to x29, 16-byte aligned) */
#define F_ARG_SLOTS        96   /* 8 * 32 = 256B [96..351]  */
#define F_ARG_ORIGINS      352  /* 8 * 4  = 32B  [352..383] */
#define F_ARG_VARS         384  /* 8 * 4  = 32B  [384..415] */
#define F_MAX_ITERS        416
#define F_ITERS_RUN        424
#define F_BLOCK_STRIDE     432
#define F_CHANGED          440
#define F_FINAL_PASS       444
#define F_BLOCK_IDX        448
#define F_BRANCH_MODE      452
#define F_CUR_BLOCK_PTR    456
#define F_CUR_OUT_B        464
#define F_INST_END         472
#define F_INST_IDX         476
#define F_FRAME_SIZE       480

.text

/* ============================================================================
 * 1. int32_t maple_index_lines(
 *        const uint8_t* src,       // x0
 *        size_t         len,       // x1
 *        uint32_t*      out_off,   // x2
 *        size_t         cap,       // x3
 *        size_t*        out_count  // x4
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_index_lines)
ENTRY(maple_index_lines):
    cbz x4, .Lil_null
    cbz x1, .Lil_src_ok
    cbz x0, .Lil_null
.Lil_src_ok:
    cbz x3, .Lil_cap_err
    cbz x2, .Lil_null

    /* Always emit line 1 offset 0 first */
    str wzr, [x2]
    mov x5, #1                      /* count = 1 */
    mov x6, #0                      /* pos = 0 */

    cmp x1, #16
    b.lo .Lil_tail

    /* NEON constants: v0 = splat(0x0A), v1 = bitmask weights */
    mov w7, #0x0A
    dup v0.16b, w7
    movz x7, #0x0201
    movk x7, #0x0804, lsl #16
    movk x7, #0x2010, lsl #32
    movk x7, #0x8040, lsl #48
    dup v1.2d, x7

    sub x8, x1, #16                 /* vec_last = len - 16 */

.Lil_vec:
    ldr q2, [x0, x6]
    cmeq v2.16b, v2.16b, v0.16b
    and v2.16b, v2.16b, v1.16b
    addp v2.16b, v2.16b, v2.16b
    addp v2.16b, v2.16b, v2.16b
    addp v2.16b, v2.16b, v2.16b
    umov w9, v2.h[0]
    cbz w9, .Lil_vec_next

.Lil_vec_bits:
    cmp x5, x3
    b.hs .Lil_cap_err
    rbit w10, w9
    clz w10, w10
    add x11, x6, x10
    add x11, x11, #1
    str w11, [x2, x5, lsl #2]
    add x5, x5, #1
    sub w12, w9, #1
    and w9, w9, w12
    cbnz w9, .Lil_vec_bits

.Lil_vec_next:
    add x6, x6, #16
    cmp x6, x8
    b.ls .Lil_vec

.Lil_tail:
    cmp x6, x1
    b.hs .Lil_done
.Lil_tail_loop:
    ldrb w9, [x0, x6]
    cmp w9, #0x0A
    b.ne .Lil_tail_next
    cmp x5, x3
    b.hs .Lil_cap_err
    add x11, x6, #1
    str w11, [x2, x5, lsl #2]
    add x5, x5, #1
.Lil_tail_next:
    add x6, x6, #1
    cmp x6, x1
    b.lo .Lil_tail_loop

.Lil_done:
    str x5, [x4]
    mov w0, #MAPLE_OK
    ret

.Lil_null:
    mov w0, #MAPLE_ERR_NULL_PTR
    ret

.Lil_cap_err:
    mov w0, #MAPLE_ERR_LINE_CAP
    ret


/* ============================================================================
 * 2. int32_t maple_scan_bytes(
 *        const uint8_t*     src,         // x0
 *        size_t             len,         // x1
 *        const MapleNeedle* needles,     // x2
 *        size_t             num_needles, // x3
 *        uint64_t*          out_mask     // x4
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_scan_bytes)
ENTRY(maple_scan_bytes):
    cbz x4, .Lsb_null
    cbz x1, .Lsb_src_ok
    cbz x0, .Lsb_null
.Lsb_src_ok:
    cbz x3, .Lsb_zero_done
    cbz x2, .Lsb_null

    sub sp, sp, #32
    stp x19, x20, [sp]
    stp x21, x22, [sp, #16]

    mov x19, #0                     /* out_mask */
    mov x20, #0                     /* needle_idx */

    /* NEON bitmask weights in v1 */
    movz x7, #0x0201
    movk x7, #0x0804, lsl #16
    movk x7, #0x2010, lsl #32
    movk x7, #0x8040, lsl #48
    dup v1.2d, x7

.Lsb_needle_loop:
    add x21, x2, x20, lsl #4        /* &needles[needle_idx] */
    ldrb w5, [x21, #8]              /* nlen */
    cbz w5, .Lsb_next_needle
    cmp w5, #8
    b.hi .Lsb_next_needle
    ldrb w6, [x21, #9]              /* bit_index */
    cmp w6, #64
    b.hs .Lsb_next_needle

    mov x7, #1
    lsl x22, x7, x6                 /* bit_mask = 1u64 << bit_index */
    tst x19, x22
    b.ne .Lsb_next_needle           /* bit already set */

    cmp x1, x5                      /* len < nlen? */
    b.lo .Lsb_next_needle

    ldrh w7, [x21, #10]             /* flags */
    and w7, w7, #1                  /* ci = flags & 1 */

    sub x8, x1, x5
    add x8, x8, #1                  /* limit = len - nlen + 1 */

    ldrb w9, [x21]                  /* b0 */
    mov w10, w9                     /* b0_a */
    mov w11, w9                     /* b0_b */
    cbz w7, .Lsb_b0_ready
    orr w12, w9, #0x20
    sub w13, w12, #0x61             /* 'a' */
    cmp w13, #25
    b.hi .Lsb_b0_ready
    mov w10, w12                    /* lowercase */
    eor w11, w12, #0x20             /* uppercase */

.Lsb_b0_ready:
    dup v0.16b, w10
    dup v3.16b, w11
    mov x9, #0                      /* pos = 0 */

    cmp x8, #16
    b.lo .Lsb_tail
    sub x12, x8, #16                /* vec_last = limit - 16 */

.Lsb_vec:
    ldr q2, [x0, x9]
    cmeq v4.16b, v2.16b, v0.16b
    cmeq v2.16b, v2.16b, v3.16b
    orr v2.16b, v2.16b, v4.16b
    and v2.16b, v2.16b, v1.16b
    addp v2.16b, v2.16b, v2.16b
    addp v2.16b, v2.16b, v2.16b
    addp v2.16b, v2.16b, v2.16b
    umov w13, v2.h[0]
    cbz w13, .Lsb_vec_next

.Lsb_vec_cand:
    rbit w14, w13
    clz w14, w14
    add x15, x9, x14                /* cand = pos + k */
    mov x16, #1                     /* j = 1 */
    cmp x16, x5
    b.hs .Lsb_matched
    cbnz w7, .Lsb_vec_ci_cmp

.Lsb_vec_cs_cmp:
    add x17, x15, x16
    ldrb w14, [x0, x17]
    ldrb w17, [x21, x16]
    cmp w14, w17
    b.ne .Lsb_vec_cand_next
    add x16, x16, #1
    cmp x16, x5
    b.lo .Lsb_vec_cs_cmp
    b .Lsb_matched

.Lsb_vec_ci_cmp:
    add x17, x15, x16
    ldrb w14, [x0, x17]
    sub w6, w14, #0x41              /* 'A' */
    cmp w6, #25
    orr w6, w14, #0x20
    csel w14, w6, w14, ls
    ldrb w17, [x21, x16]
    sub w6, w17, #0x41
    cmp w6, #25
    orr w6, w17, #0x20
    csel w17, w6, w17, ls
    cmp w14, w17
    b.ne .Lsb_vec_cand_next
    add x16, x16, #1
    cmp x16, x5
    b.lo .Lsb_vec_ci_cmp
    b .Lsb_matched

.Lsb_vec_cand_next:
    sub w14, w13, #1
    and w13, w13, w14
    cbnz w13, .Lsb_vec_cand

.Lsb_vec_next:
    add x9, x9, #16
    cmp x9, x12
    b.ls .Lsb_vec

.Lsb_tail:
    cmp x9, x8
    b.hs .Lsb_next_needle
.Lsb_tail_loop:
    ldrb w14, [x0, x9]
    cmp w14, w10
    b.eq .Lsb_tail_check
    cmp w14, w11
    b.ne .Lsb_tail_next
.Lsb_tail_check:
    mov x16, #1
    cmp x16, x5
    b.hs .Lsb_matched
    cbnz w7, .Lsb_tail_ci_cmp
.Lsb_tail_cs_cmp:
    add x17, x9, x16
    ldrb w14, [x0, x17]
    ldrb w17, [x21, x16]
    cmp w14, w17
    b.ne .Lsb_tail_next
    add x16, x16, #1
    cmp x16, x5
    b.lo .Lsb_tail_cs_cmp
    b .Lsb_matched
.Lsb_tail_ci_cmp:
    add x17, x9, x16
    ldrb w14, [x0, x17]
    sub w6, w14, #0x41
    cmp w6, #25
    orr w6, w14, #0x20
    csel w14, w6, w14, ls
    ldrb w17, [x21, x16]
    sub w6, w17, #0x41
    cmp w6, #25
    orr w6, w17, #0x20
    csel w17, w6, w17, ls
    cmp w14, w17
    b.ne .Lsb_tail_next
    add x16, x16, #1
    cmp x16, x5
    b.lo .Lsb_tail_ci_cmp
    b .Lsb_matched

.Lsb_tail_next:
    add x9, x9, #1
    cmp x9, x8
    b.lo .Lsb_tail_loop
    b .Lsb_next_needle

.Lsb_matched:
    orr x19, x19, x22

.Lsb_next_needle:
    add x20, x20, #1
    cmp x20, x3
    b.lo .Lsb_needle_loop

    str x19, [x4]
    ldp x21, x22, [sp, #16]
    ldp x19, x20, [sp]
    add sp, sp, #32
    mov w0, #MAPLE_OK
    ret

.Lsb_zero_done:
    str xzr, [x4]
    mov w0, #MAPLE_OK
    ret

.Lsb_null:
    mov w0, #MAPLE_ERR_NULL_PTR
    ret


/* ============================================================================
 * 3. int32_t maple_compose_summaries(
 *        const MapleSummaryEdge* edges,     // x0
 *        uint32_t                num_edges, // w1
 *        MapleFuncSummary*       summaries, // x2
 *        uint32_t                num_funcs  // w3
 *    );
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_compose_summaries)
ENTRY(maple_compose_summaries):
    mov w1, w1                      /* zero-extend num_edges */
    mov w3, w3                      /* zero-extend num_funcs */
    cbz x1, .Lcs_ok
    cbz x0, .Lcs_null
    cbz x3, .Lcs_bad_cfg
    cbz x2, .Lcs_null

    /* max_iters = max(num_funcs * 4, 32) */
    lsl x4, x3, #2
    mov x5, #32
    cmp x4, x5
    csel x4, x4, x5, hi

    mov x5, #0                      /* iter = 0 */

.Lcs_iter:
    mov w6, #0                      /* changed = 0 */
    mov x7, #0                      /* e_idx = 0 */

.Lcs_edge:
    add x8, x0, x7, lsl #5          /* &edges[e_idx] (32B) */
    ldr w9, [x8, #0]                /* caller_idx */
    ldr w10, [x8, #4]               /* callee_idx */
    cmp x9, x3
    b.hs .Lcs_bad_cfg
    cmp x10, x3
    b.hs .Lcs_bad_cfg

    /* caller = &summaries[caller_idx], callee = &summaries[callee_idx] (384B = 3*128) */
    add x11, x9, x9, lsl #1
    add x11, x2, x11, lsl #7
    add x12, x10, x10, lsl #1
    add x12, x2, x12, lsl #7

    ldr x13, [x8, #24]
    mvn x13, x13                    /* san = !arg_sanitize_mask */
    ldr w14, [x8, #16]              /* ret_reaches_caller_ret */

    cbz w14, .Lcs_params_start
    ldr x15, [x12, #160]            /* callee.ret_sources */
    and x15, x15, x13
    ldr x16, [x11, #160]            /* caller.ret_sources */
    orr x17, x16, x15
    cmp x17, x16
    b.eq .Lcs_params_start
    str x17, [x11, #160]
    mov w6, #1

.Lcs_params_start:
    mov x9, #0                      /* j = 0 */
.Lcs_param_loop:
    add x10, x8, #8
    ldrb w10, [x10, x9]             /* p = arg_param_map[j] */
    cmp w10, #8
    b.hs .Lcs_param_next

    cbz w14, .Lcs_param_sink
    ldr x15, [x12, x9, lsl #3]      /* callee.param_to_ret[j] */
    and x15, x15, x13
    ldr x16, [x11, x10, lsl #3]     /* caller.param_to_ret[p] */
    orr x17, x16, x15
    cmp x17, x16
    b.eq .Lcs_param_charset
    str x17, [x11, x10, lsl #3]
    mov w6, #1

.Lcs_param_charset:
    /* Propagate param_charset_out: caller.param_charset_out[p] |= callee.param_charset_out[j] */
    add x15, x12, #192
    add x15, x15, x9, lsl #4        /* &callee.param_charset_out[j] */
    add x16, x11, #192
    add x16, x16, x10, lsl #4       /* &caller.param_charset_out[p] */
    ldr q0, [x15]
    ldr q1, [x16]
    orr v2.16b, v1.16b, v0.16b
    eor v0.16b, v2.16b, v1.16b
    umaxp v0.4s, v0.4s, v0.4s
    fmov x15, d0
    cbz x15, .Lcs_param_sink
    str q2, [x16]
    mov w6, #1

.Lcs_param_sink:
    add x15, x12, #64
    ldr x15, [x15, x9, lsl #3]      /* callee.param_to_sink[j] */
    and x15, x15, x13               /* propagated_sink */
    cbz x15, .Lcs_param_typestate

    add x16, x11, #64
    ldr x17, [x16, x10, lsl #3]     /* old = caller.param_to_sink[p] */
    and x16, x17, x15
    cmp x16, x15
    b.eq .Lcs_param_typestate

    orr x17, x17, x15
    add x16, x11, #64
    str x17, [x16, x10, lsl #3]

    add x16, x11, #128
    ldr w17, [x16, x10, lsl #2]     /* caller.sink_rule_id[p] */
    cbnz w17, .Lcs_sink_changed
    add x17, x12, #128
    ldr w17, [x17, x9, lsl #2]      /* callee.sink_rule_id[j] */
    str w17, [x16, x10, lsl #2]

.Lcs_sink_changed:
    mov w6, #1

.Lcs_param_typestate:
    /* Propagate param_typestate_out: caller.param_typestate_out[p] |= callee.param_typestate_out[j]
     * When EDGE_FLAG_CONDITIONAL_CALL (edge.pad bit 0) is set, mask off TS_FREED (1 << 41). */
    add x15, x12, #320
    ldr x15, [x15, x9, lsl #3]      /* callee.param_typestate_out[j] */
    ldr w16, [x8, #20]              /* edge.pad (edge_flags) */
    tbz w16, #0, .Lcs_ts_apply
    bic x15, x15, #0x0000020000000000 /* mask off TS_FREED (1 << 41) */
.Lcs_ts_apply:
    cbz x15, .Lcs_param_next
    add x16, x11, #320
    ldr x17, [x16, x10, lsl #3]     /* caller.param_typestate_out[p] */
    orr x15, x17, x15
    cmp x15, x17
    b.eq .Lcs_param_next
    str x15, [x16, x10, lsl #3]
    mov w6, #1

.Lcs_param_next:
    add x9, x9, #1
    cmp x9, #8
    b.lo .Lcs_param_loop

    add x7, x7, #1
    cmp x7, x1
    b.lo .Lcs_edge

    cbz w6, .Lcs_ok
    add x5, x5, #1
    cmp x5, x4
    b.lo .Lcs_iter

.Lcs_ok:
    mov w0, #MAPLE_OK
    ret

.Lcs_null:
    mov w0, #MAPLE_ERR_NULL_PTR
    ret

.Lcs_bad_cfg:
    mov w0, #MAPLE_ERR_BAD_CFG
    ret


/* ============================================================================
 * 4. int32_t maple_solve_cfg(MapleSolveCtx* ctx);  // x0
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_solve_cfg)
ENTRY(maple_solve_cfg):
    cbz x0, .Lcfg_null_early
    ldr w1, [x0, #CTX_ABI_VERSION]
    cmp w1, #MAPLE_ABI_VERSION
    b.ne .Lcfg_bad_abi_early

    sub sp, sp, #F_FRAME_SIZE
    stp x29, x30, [sp, #0]
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    stp x27, x28, [sp, #80]
    mov x29, sp

    mov x19, x0                     /* ctx */
    ldr w20, [x19, #CTX_NUM_BLOCKS]
    ldr w21, [x19, #CTX_NUM_VARS]
    ldr w22, [x19, #CTX_NUM_INSTS]

    cbz x20, .Lcfg_bad_cfg
    cbz x21, .Lcfg_bad_cfg

    ldr x23, [x19, #CTX_BLOCKS]
    cbz x23, .Lcfg_null
    ldr x24, [x19, #CTX_INSTS]
    cbz x22, .Lcfg_insts_ok
    cbz x24, .Lcfg_null
.Lcfg_insts_ok:
    ldr x25, [x19, #CTX_IN_STATES]
    cbz x25, .Lcfg_null
    ldr x26, [x19, #CTX_OUT_STATES]
    cbz x26, .Lcfg_null
    ldr x27, [x19, #CTX_ORIGINS]
    cbz x27, .Lcfg_null
    ldr x28, [x19, #CTX_BLOCK_REACH]
    cbz x28, .Lcfg_null

    ldr w1, [x19, #CTX_NUM_SUMMARIES]
    cbz w1, .Lcfg_sum_ok
    ldr x2, [x19, #CTX_SUMMARIES]
    cbz x2, .Lcfg_null
.Lcfg_sum_ok:
    ldr w1, [x19, #CTX_NUM_CHARSET_MASKS]
    cbz w1, .Lcfg_masks_ok
    ldr x2, [x19, #CTX_CHARSET_MASKS]
    cbz x2, .Lcfg_null
.Lcfg_masks_ok:

    /* Pre-validate all block instruction ranges and successor indices */
    mov x1, #0
.Lcfg_val_blocks:
    add x2, x23, x1, lsl #4         /* &blocks[b] */
    ldr w3, [x2, #0]                /* inst_start */
    ldr w4, [x2, #4]                /* inst_len */
    add x5, x3, x4
    cmp x5, x22
    b.hi .Lcfg_bad_cfg
    ldr w6, [x2, #8]                /* succ_true */
    cmn w6, #1
    b.eq .Lcfg_val_sf
    cmp x6, x20
    b.hs .Lcfg_bad_cfg
.Lcfg_val_sf:
    ldr w7, [x2, #12]               /* succ_false */
    cmn w7, #1
    b.eq .Lcfg_val_next
    cmp x7, x20
    b.hs .Lcfg_bad_cfg
.Lcfg_val_next:
    add x1, x1, #1
    cmp x1, x20
    b.lo .Lcfg_val_blocks

    /* Compute block_stride = num_vars * 32 */
    lsl x1, x21, #5
    str x1, [x29, #F_BLOCK_STRIDE]

    /* Zero in_states and out_states (num_blocks * num_vars slots of 32B) */
    mul x2, x20, x21
    movi v0.16b, #0
    mov x3, x25
    mov x4, x26
.Lcfg_zero_states:
    stp q0, q0, [x3], #32
    stp q0, q0, [x4], #32
    subs x2, x2, #1
    b.ne .Lcfg_zero_states

    /* Zero out_summary.param_typestate_out[0..8] (offsets 320..384) if out_summary != NULL */
    ldr x3, [x19, #CTX_OUT_SUMMARY]
    cbz x3, .Lcfg_zero_reach_init
    stp q0, q0, [x3, #320]
    stp q0, q0, [x3, #352]

.Lcfg_zero_reach_init:
    /* Zero block_reach[0..num_blocks] and set block_reach[0] = 1 */
    mov x2, #0
.Lcfg_zero_reach:
    strb wzr, [x28, x2]
    add x2, x2, #1
    cmp x2, x20
    b.lo .Lcfg_zero_reach
    mov w2, #1
    strb w2, [x28, #0]

    /* Zero key_table[0..key_cap] if non-null and key_cap > 0 (40B per entry) */
    ldr x3, [x19, #CTX_KEY_TABLE]
    cbz x3, .Lcfg_init_origins
    ldr w2, [x19, #CTX_KEY_CAP]
    cbz x2, .Lcfg_init_origins
.Lcfg_zero_keys:
    stp xzr, xzr, [x3]
    stp xzr, xzr, [x3, #16]
    str xzr, [x3, #32]
    add x3, x3, #40
    subs x2, x2, #1
    b.ne .Lcfg_zero_keys

.Lcfg_init_origins:
    /* Initialize origins[0..num_vars] = MAPLE_NO_ORIGIN (0xFFFFFFFF) */
    mov w1, #MAPLE_NO_ORIGIN
    mov x2, #0
.Lcfg_fill_origins:
    str w1, [x27, x2, lsl #2]
    add x2, x2, #1
    cmp x2, x21
    b.lo .Lcfg_fill_origins

    /* Reset hit_count and iters_run */
    str wzr, [x19, #CTX_HIT_COUNT]
    str wzr, [x19, #CTX_ITERS_RUN]

    /* Compute max_iters = ctx.max_iters != 0 ? ctx.max_iters : max(num_blocks * 8, 32) */
    ldr w1, [x19, #CTX_MAX_ITERS]
    cbnz w1, .Lcfg_have_max_iters
    lsl x1, x20, #3
    mov x2, #32
    cmp x1, x2
    csel x1, x1, x2, hi
.Lcfg_have_max_iters:
    str x1, [x29, #F_MAX_ITERS]
    str xzr, [x29, #F_ITERS_RUN]
    str wzr, [x29, #F_FINAL_PASS]

/* ================= Fixed-point outer loop ================= */
.Lcfg_fp_iter:
    ldr x1, [x29, #F_ITERS_RUN]
    ldr x2, [x29, #F_MAX_ITERS]
    cmp x1, x2
    b.hs .Lcfg_fp_done

    str wzr, [x29, #F_CHANGED]
    str wzr, [x29, #F_BLOCK_IDX]

.Lcfg_block_loop:
    ldr w1, [x29, #F_BLOCK_IDX]
    cmp x1, x20
    b.hs .Lcfg_pass_end

    ldrb w2, [x28, x1]              /* block_reach[b] */
    cbz w2, .Lcfg_next_block

    /* Compute block_ptr, in_b, out_b */
    add x3, x23, x1, lsl #4
    str x3, [x29, #F_CUR_BLOCK_PTR]

    ldr x4, [x29, #F_BLOCK_STRIDE]
    mul x5, x1, x4                  /* byte offset = b * num_vars * 32 */
    add x6, x25, x5                 /* in_b */
    add x7, x26, x5                 /* out_b */
    str x7, [x29, #F_CUR_OUT_B]

    /* NEON 32-byte copy: in_b -> out_b */
    mov x8, x21
.Lcfg_copy_state:
    ldp q0, q1, [x6], #32
    stp q0, q1, [x7], #32
    subs x8, x8, #1
    b.ne .Lcfg_copy_state

    /* Clear arg_slots[0..8] (256B) and set arg_origins[0..8] = MAPLE_NO_ORIGIN */
    movi v0.16b, #0
    add x6, x29, #F_ARG_SLOTS
    stp q0, q0, [x6, #0]
    stp q0, q0, [x6, #32]
    stp q0, q0, [x6, #64]
    stp q0, q0, [x6, #96]
    stp q0, q0, [x6, #128]
    stp q0, q0, [x6, #160]
    stp q0, q0, [x6, #192]
    stp q0, q0, [x6, #224]
    movi v1.16b, #0xFF
    add x6, x29, #F_ARG_ORIGINS
    stp q1, q1, [x6, #0]
    add x6, x29, #F_ARG_VARS
    stp q1, q1, [x6, #0]

    /* Default branch_mode = 3 (both successors enabled) */
    mov w2, #3
    str w2, [x29, #F_BRANCH_MODE]

    /* Execute block instructions [inst_start .. inst_start + inst_len) */
    ldr x3, [x29, #F_CUR_BLOCK_PTR]
    ldr w4, [x3, #0]                /* inst_idx = inst_start */
    ldr w5, [x3, #4]                /* inst_len */
    add w5, w4, w5                  /* inst_end */
    str w5, [x29, #F_INST_END]
    str w4, [x29, #F_INST_IDX]

.Lcfg_inst_loop:
    ldr w4, [x29, #F_INST_IDX]
    ldr w5, [x29, #F_INST_END]
    cmp w4, w5
    b.hs .Lcfg_after_insts

    /* Load instruction fields */
    add x6, x24, x4, lsl #4         /* &insts[inst_idx] */
    ldrb w0, [x6, #0]               /* op */
    ldrb w1, [x6, #1]               /* aux */
    ldrh w2, [x6, #2]               /* dst */
    ldrh w3, [x6, #4]               /* src1 */
    ldrh w5, [x6, #6]               /* src2 */
    ldr x7, [x6, #8]                /* imm */
    ldr x8, [x29, #F_CUR_OUT_B]     /* out_b */

    cmp w0, #0
    b.eq .Lcfg_inst_next            /* OP_NOP */
    cmp w0, #1
    b.eq .Lop_source
    cmp w0, #2
    b.eq .Lop_copy
    cmp w0, #3
    b.eq .Lop_merge
    cmp w0, #4
    b.eq .Lop_sanitize
    cmp w0, #5
    b.eq .Lop_kill
    cmp w0, #6
    b.eq .Lop_const_binop
    cmp w0, #7
    b.eq .Lop_branch_const
    cmp w0, #8
    b.eq .Lop_guard_sanitize
    cmp w0, #9
    b.eq .Lop_store_key
    cmp w0, #10
    b.eq .Lop_load_key
    cmp w0, #11
    b.eq .Lop_sink
    cmp w0, #12
    b.eq .Lop_call_summary
    cmp w0, #13
    b.eq .Lop_arg
    cmp w0, #14
    b.eq .Lop_return
    cmp w0, #15
    b.eq .Lop_store_field_summary
    cmp w0, #16
    b.eq .Lop_charset_intersect
    cmp w0, #17
    b.eq .Lop_charset_guard
    cmp w0, #18
    b.eq .Lop_charset_sink
    cmp w0, #19
    b.eq .Lop_typestate
    cmp w0, #20
    b.eq .Lop_int_check
    b .Lcfg_bad_cfg

/* --- OP_SOURCE (1): dst |= imm, val = TOP, charset = ALL if src/haz, origin if NO_ORIGIN --- */
.Lop_source:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x2, lsl #5
    ldr x10, [x9, #0]
    orr x10, x10, x7
    movz x11, #0x0300, lsl #48      /* CONST_TOP_VAL */
    stp x10, x11, [x9]
    tst x7, #0x7fffffff             /* ALL_SOURCE_BITS | ALL_INJECTION_HAZ */
    b.eq .Lsrc_orig
    movi v0.16b, #0xFF              /* CHARSET_ALL */
    str q0, [x9, #16]
.Lsrc_orig:
    ldr w12, [x27, x2, lsl #2]
    cmn w12, #1
    b.ne .Lcfg_inst_next
    str w4, [x27, x2, lsl #2]
    b .Lcfg_inst_next

/* --- OP_COPY (2): out[dst] = out[src1] (32B); origins[dst] = origins[src1] --- */
.Lop_copy:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x3, lsl #5
    add x10, x8, x2, lsl #5
    ldp q0, q1, [x9]
    stp q0, q1, [x10]
    ldr w11, [x27, x3, lsl #2]
    str w11, [x27, x2, lsl #2]
    b .Lcfg_inst_next

/* --- OP_MERGE (3) --- */
.Lop_merge:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    cmp x5, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x3, lsl #5
    add x10, x8, x5, lsl #5
    ldr x11, [x9, #0]               /* t1 */
    ldr x12, [x10, #0]              /* t2 */
    ldr q0, [x9, #16]               /* s1.charset */
    ldr q1, [x10, #16]              /* s2.charset */
    orr v0.16b, v0.16b, v1.16b      /* merged charset */
    ldr w13, [x27, x3, lsl #2]      /* o1 */
    ldr w14, [x27, x5, lsl #2]      /* o2 */
    orr x15, x11, x12
    movz x16, #0x0300, lsl #48      /* CONST_TOP_VAL */
    add x9, x8, x2, lsl #5
    stp x15, x16, [x9]
    str q0, [x9, #16]
    cmp x11, #0
    csel w13, w13, w14, ne
    str w13, [x27, x2, lsl #2]
    b .Lcfg_inst_next

/* --- OP_SANITIZE (4) --- */
.Lop_sanitize:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x3, lsl #5
    ldr x10, [x9, #0]
    ldr q0, [x9, #16]               /* s1.charset */
    ldr w11, [x27, x3, lsl #2]
    bic x10, x10, x7                /* taint & !imm */
    tst x10, #0x7fff0000            /* (taint & ALL_INJECTION_HAZ) == 0? */
    b.ne .Lsan_keep_cs
    movi v0.16b, #0                 /* CHARSET_EMPTY */
.Lsan_keep_cs:
    movz x12, #0x0300, lsl #48
    add x9, x8, x2, lsl #5
    stp x10, x12, [x9]
    str q0, [x9, #16]
    mov w13, #MAPLE_NO_ORIGIN
    cmp x10, #0
    csel w11, w11, w13, ne
    str w11, [x27, x2, lsl #2]
    b .Lcfg_inst_next

/* --- OP_KILL (5) --- */
.Lop_kill:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x2, lsl #5
    stp xzr, x7, [x9]
    movi v0.16b, #0
    str q0, [x9, #16]
    mov w10, #MAPLE_NO_ORIGIN
    str w10, [x27, x2, lsl #2]
    b .Lcfg_inst_next

/* --- OP_CONST_BINOP (6) --- */
.Lop_const_binop:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    cmp x5, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x3, lsl #5
    add x10, x8, x5, lsl #5
    ldp x11, x12, [x9]              /* s1.taint, s1.val */
    ldr q0, [x9, #16]               /* s1.charset */
    ldp x13, x14, [x10]             /* s2.taint, s2.val */
    ldr q1, [x10, #16]              /* s2.charset */
    orr v0.16b, v0.16b, v1.16b      /* merged charset */
    ldr w15, [x27, x3, lsl #2]      /* o1 */
    ldr w16, [x27, x5, lsl #2]      /* o2 */

    orr x17, x11, x13               /* dst.taint */
    add x9, x8, x2, lsl #5
    str x17, [x9, #0]
    str q0, [x9, #16]
    cmp x11, #0
    csel w15, w15, w16, ne
    str w15, [x27, x2, lsl #2]

    lsr x10, x12, #56               /* tag1 */
    lsr x11, x14, #56               /* tag2 */
    cmp x10, #CONST_INT
    b.ne .Lbinop_check_str
    cmp x11, #CONST_INT
    b.ne .Lbinop_top

    /* Both CONST_INT: sign-extend 56-bit a (x12), b (x14) */
    sbfx x12, x12, #0, #56
    sbfx x14, x14, #0, #56

    cmp w1, #0
    b.eq .Lbin_add
    cmp w1, #1
    b.eq .Lbin_sub
    cmp w1, #2
    b.eq .Lbin_mul
    cmp w1, #3
    b.eq .Lbin_div
    cmp w1, #4
    b.eq .Lbin_mod
    cmp w1, #5
    b.eq .Lbin_eq
    cmp w1, #6
    b.eq .Lbin_ne
    cmp w1, #7
    b.eq .Lbin_lt
    cmp w1, #8
    b.eq .Lbin_le
    cmp w1, #9
    b.eq .Lbin_gt
    cmp w1, #10
    b.eq .Lbin_ge
    cmp w1, #11
    b.eq .Lbin_and
    cmp w1, #12
    b.eq .Lbin_or
    cmp w1, #13
    b.eq .Lbin_xor
    b .Lbinop_top

.Lbin_add:
    add x15, x12, x14
    b .Lbinop_pack_int
.Lbin_sub:
    sub x15, x12, x14
    b .Lbinop_pack_int
.Lbin_mul:
    mul x15, x12, x14
    b .Lbinop_pack_int
.Lbin_div:
    cbz x14, .Lbinop_top
    sdiv x15, x12, x14
    b .Lbinop_pack_int
.Lbin_mod:
    cbz x14, .Lbinop_top
    sdiv x16, x12, x14
    msub x15, x16, x14, x12
    b .Lbinop_pack_int
.Lbin_eq:
    cmp x12, x14
    cset x15, eq
    b .Lbinop_pack_int
.Lbin_ne:
    cmp x12, x14
    cset x15, ne
    b .Lbinop_pack_int
.Lbin_lt:
    cmp x12, x14
    cset x15, lt
    b .Lbinop_pack_int
.Lbin_le:
    cmp x12, x14
    cset x15, le
    b .Lbinop_pack_int
.Lbin_gt:
    cmp x12, x14
    cset x15, gt
    b .Lbinop_pack_int
.Lbin_ge:
    cmp x12, x14
    cset x15, ge
    b .Lbinop_pack_int
.Lbin_and:
    and x15, x12, x14
    b .Lbinop_pack_int
.Lbin_or:
    orr x15, x12, x14
    b .Lbinop_pack_int
.Lbin_xor:
    eor x15, x12, x14
    b .Lbinop_pack_int

.Lbinop_check_str:
    cmp x10, #CONST_STR
    b.ne .Lbinop_top
    cmp x11, #CONST_STR
    b.ne .Lbinop_top
    ubfx x12, x12, #0, #56
    ubfx x14, x14, #0, #56
    cmp w1, #5                      /* BIN_EQ */
    b.eq .Lbin_str_eq
    cmp w1, #6                      /* BIN_NE */
    b.ne .Lbinop_top
    cmp x12, x14
    cset x15, ne
    b .Lbinop_pack_int
.Lbin_str_eq:
    cmp x12, x14
    cset x15, eq

.Lbinop_pack_int:
    ubfx x15, x15, #0, #56
    movz x16, #0x0100, lsl #48      /* CONST_INT << 56 */
    orr x15, x15, x16
    str x15, [x9, #8]
    b .Lcfg_inst_next

.Lbinop_top:
    movz x15, #0x0300, lsl #48      /* CONST_TOP_VAL */
    str x15, [x9, #8]
    b .Lcfg_inst_next

/* --- OP_BRANCH_CONST (7) --- */
.Lop_branch_const:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x3, lsl #5
    ldr x10, [x9, #8]               /* val */
    lsr x11, x10, #56
    cmp x11, #CONST_INT
    b.ne .Lbranch_both
    sbfx x12, x10, #0, #56
    cbnz x12, .Lbranch_true_only
    mov w13, #2                     /* succ_false only */
    str w13, [x29, #F_BRANCH_MODE]
    b .Lcfg_inst_next
.Lbranch_true_only:
    mov w13, #1                     /* succ_true only */
    str w13, [x29, #F_BRANCH_MODE]
    b .Lcfg_inst_next
.Lbranch_both:
    mov w13, #3
    str w13, [x29, #F_BRANCH_MODE]
    b .Lcfg_inst_next

/* --- OP_GUARD_SANITIZE (8) --- */
.Lop_guard_sanitize:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x3, lsl #5
    ldr x10, [x9, #0]
    bic x10, x10, x7
    str x10, [x9, #0]
    tst x10, #0x7fff0000            /* (taint & ALL_INJECTION_HAZ) == 0? */
    b.ne .Lcfg_inst_next
    movi v0.16b, #0
    str q0, [x9, #16]
    b .Lcfg_inst_next

/* --- OP_STORE_KEY (9): obj=dst, key_var=src1, val_var=src2 --- */
.Lop_store_key:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x5, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x5, lsl #5
    ldr x10, [x9, #0]               /* val_taint = out[src2].taint */
    ldr q0, [x9, #16]               /* val_cs    = out[src2].charset */

    /* Always mark out[obj].val = CONST_TOP_VAL */
    add x9, x8, x2, lsl #5          /* &out[obj] */
    movz x11, #0x0300, lsl #48
    str x11, [x9, #8]

    /* Determine key_hash (x12) */
    cmp w1, #1
    b.eq .Lsk_static_key
    cbnz w1, .Lsk_fallback
    cmp x3, x21
    b.hs .Lsk_fallback
    add x11, x8, x3, lsl #5
    ldr x12, [x11, #8]              /* out[src1].val */
    lsr x13, x12, #56
    cmp x13, #CONST_STR
    b.eq .Lsk_dyn_key
    cmp x13, #CONST_INT
    b.ne .Lsk_fallback
.Lsk_dyn_key:
    ubfx x12, x12, #0, #56
    b .Lsk_probe
.Lsk_static_key:
    mov x12, x7                     /* imm */

.Lsk_probe:
    ldr x13, [x19, #CTX_KEY_TABLE]
    cbz x13, .Lsk_fallback
    ldr w14, [x19, #CTX_KEY_CAP]
    cbz x14, .Lsk_fallback

    /* start = (obj ^ key_hash) % key_cap */
    eor x15, x2, x12
    udiv x16, x15, x14
    msub x15, x16, x14, x15         /* idx */
    mov x16, #0                     /* step */

.Lsk_probe_loop:
    add x17, x15, x15, lsl #2       /* idx * 5 */
    add x17, x13, x17, lsl #3       /* &key_table[idx] (40B) */
    ldr w0, [x17, #4]               /* occupied */
    cbz w0, .Lsk_write_new
    ldr w0, [x17, #0]               /* obj_id */
    cmp w0, w2
    b.ne .Lsk_probe_next
    ldr x0, [x17, #8]               /* key_hash */
    cmp x0, x12
    b.eq .Lsk_join_existing

.Lsk_probe_next:
    add x15, x15, #1
    cmp x15, x14
    csel x15, xzr, x15, hs
    add x16, x16, #1
    cmp x16, x14
    b.lo .Lsk_probe_loop
    b .Lsk_fallback

.Lsk_write_new:
    str w2, [x17, #0]               /* obj_id */
    mov w0, #1
    str w0, [x17, #4]               /* occupied = 1 */
    str x12, [x17, #8]              /* key_hash */
    str x10, [x17, #16]             /* taint */
    stur q0, [x17, #24]             /* charset_lo, charset_hi */
    umaxp v1.4s, v0.4s, v0.4s
    fmov x11, d1
    orr x11, x11, x10
    cbz x11, .Lcfg_inst_next
    str w0, [x29, #F_CHANGED]
    b .Lcfg_inst_next

.Lsk_join_existing:
    ldr x0, [x17, #16]              /* old_taint */
    orr x11, x0, x10                /* new_taint */
    eor x0, x11, x0                 /* taint_diff */
    ldur q1, [x17, #24]             /* old_cs */
    orr v2.16b, v1.16b, v0.16b      /* new_cs */
    eor v1.16b, v2.16b, v1.16b
    umaxp v1.4s, v1.4s, v1.4s
    fmov x12, d1                    /* cs_diff */
    orr x0, x0, x12
    cbz x0, .Lcfg_inst_next
    str x11, [x17, #16]
    stur q2, [x17, #24]
    mov w0, #1
    str w0, [x29, #F_CHANGED]
    b .Lcfg_inst_next

.Lsk_fallback:
    ldr x11, [x9, #0]
    orr x11, x11, x10
    str x11, [x9, #0]
    ldr q1, [x9, #16]
    orr v1.16b, v1.16b, v0.16b
    str q1, [x9, #16]
    b .Lcfg_inst_next

/* --- OP_LOAD_KEY (10): dst=dst, obj=src1, key_var=src2 --- */
.Lop_load_key:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x2, lsl #5          /* &out[dst] */
    add x10, x8, x3, lsl #5         /* &out[obj] */
    movz x11, #0x0300, lsl #48
    str x11, [x9, #8]               /* out[dst].val = CONST_TOP_VAL */

    cmp w1, #1
    b.eq .Llk_static_key
    cbnz w1, .Llk_fallback
    cmp x5, x21
    b.hs .Llk_fallback
    add x11, x8, x5, lsl #5
    ldr x12, [x11, #8]
    lsr x13, x12, #56
    cmp x13, #CONST_STR
    b.eq .Llk_dyn_key
    cmp x13, #CONST_INT
    b.ne .Llk_fallback
.Llk_dyn_key:
    ubfx x12, x12, #0, #56
    b .Llk_probe
.Llk_static_key:
    mov x12, x7

.Llk_probe:
    ldr x13, [x19, #CTX_KEY_TABLE]
    cbz x13, .Llk_fallback
    ldr w14, [x19, #CTX_KEY_CAP]
    cbz x14, .Llk_fallback

    eor x15, x3, x12
    udiv x16, x15, x14
    msub x15, x16, x14, x15
    mov x16, #0

.Llk_probe_loop:
    add x17, x15, x15, lsl #2       /* idx * 5 */
    add x17, x13, x17, lsl #3       /* &key_table[idx] (40B) */
    ldr w0, [x17, #4]               /* occupied */
    cbz w0, .Llk_fallback
    ldr w0, [x17, #0]               /* obj_id */
    cmp w0, w3
    b.ne .Llk_probe_next
    ldr x0, [x17, #8]               /* key_hash */
    cmp x0, x12
    b.ne .Llk_probe_next
    ldr x11, [x17, #16]             /* entry.taint */
    ldur q0, [x17, #24]             /* entry.charset */
    b .Llk_finish

.Llk_probe_next:
    add x15, x15, #1
    cmp x15, x14
    csel x15, xzr, x15, hs
    add x16, x16, #1
    cmp x16, x14
    b.lo .Llk_probe_loop

.Llk_fallback:
    ldr x11, [x10, #0]              /* out[obj].taint */
    ldr q0, [x10, #16]              /* out[obj].charset */

.Llk_finish:
    str x11, [x9, #0]
    str q0, [x9, #16]
    mov w12, #MAPLE_NO_ORIGIN
    cbz x11, .Llk_store_orig
    ldr w13, [x27, x3, lsl #2]      /* origins[obj] */
    cmn w13, #1
    csel w12, w4, w13, eq
.Llk_store_orig:
    str w12, [x27, x2, lsl #2]      /* origins[dst] */
    b .Lcfg_inst_next

/* --- OP_SINK (11): rule_id=dst, var=src1, sink_mask=imm --- */
.Lop_sink:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    ldr w9, [x29, #F_FINAL_PASS]
    cbz w9, .Lcfg_inst_next

    add x9, x8, x3, lsl #5
    ldr x10, [x9, #0]               /* cur_taint */
    and x11, x10, x7                /* hit_bits = cur_taint & imm */
    cbz x11, .Lcfg_inst_next

    /* Update out_summary if non-null */
    ldr x12, [x19, #CTX_OUT_SUMMARY]
    cbz x12, .Lsink_emit_hit
    lsr x13, x10, #56               /* pbits */
    cbz x13, .Lsink_emit_hit
    mov x14, #0                     /* p = 0 */
.Lsink_sum_loop:
    mov x15, #1
    lsl x15, x15, x14
    tst x13, x15
    b.eq .Lsink_sum_next
    add x16, x12, #64
    ldr x17, [x16, x14, lsl #3]
    orr x17, x17, x11
    str x17, [x16, x14, lsl #3]
    add x16, x12, #128
    ldr w17, [x16, x14, lsl #2]
    cbnz w17, .Lsink_sum_next
    str w2, [x16, x14, lsl #2]      /* rule_id = dst */
.Lsink_sum_next:
    add x14, x14, #1
    cmp x14, #8
    b.lo .Lsink_sum_loop

.Lsink_emit_hit:
    ldr x12, [x19, #CTX_HITS]
    cbz x12, .Lcfg_inst_next
    ldr w13, [x19, #CTX_HIT_COUNT]
    ldr w14, [x19, #CTX_HIT_CAP]
    cmp w13, w14
    b.hs .Lcfg_hit_cap

    add x15, x13, x13, lsl #1       /* hit_count * 3 */
    add x15, x12, x15, lsl #4       /* &hits[hit_count] (48B) */
    str w2, [x15, #0]               /* rule_id */
    str w4, [x15, #4]               /* inst_idx */
    str w3, [x15, #8]               /* var_id */
    ldr w16, [x27, x3, lsl #2]      /* origin_inst */
    str w16, [x15, #12]
    str x10, [x15, #16]             /* taint_mask */
    str x7, [x15, #24]              /* sink_mask */
    ldr q0, [x9, #16]               /* out[src1].charset */
    str q0, [x15, #32]              /* charset_lo, charset_hi */
    add w13, w13, #1
    str w13, [x19, #CTX_HIT_COUNT]
    b .Lcfg_inst_next

/* --- OP_ARG (13): slot=aux, var=src1 --- */
.Lop_arg:
    cmp w1, #8
    b.hs .Lcfg_inst_next
    cmp x3, x21
    b.hs .Lcfg_inst_next
    add x9, x8, x3, lsl #5
    ldp q0, q1, [x9]
    add x10, x29, #F_ARG_SLOTS
    add x10, x10, x1, lsl #5
    stp q0, q1, [x10]
    ldr w11, [x27, x3, lsl #2]
    add x12, x29, #F_ARG_ORIGINS
    str w11, [x12, x1, lsl #2]
    add x12, x29, #F_ARG_VARS
    str w3, [x12, x1, lsl #2]
    b .Lcfg_inst_next

/* --- OP_CALL_SUMMARY (12): dst=ret_var, src1=receiver, imm=summary_id --- */
.Lop_call_summary:
    ldr x9, [x19, #CTX_SUMMARIES]
    cbz x9, .Lcall_unresolved
    ldr w10, [x19, #CTX_NUM_SUMMARIES]
    mov w11, w7                     /* sid = imm as u32 */
    cmp w11, w10
    b.hs .Lcall_unresolved

    /* s = &summaries[sid] (384B = 3*128) */
    add x10, x11, x11, lsl #1
    add x10, x9, x10, lsl #7

    /* Final-pass sink checks for p in 0..8 */
    ldr w11, [x29, #F_FINAL_PASS]
    cbz w11, .Lcall_ret_flow

    mov x11, #0                     /* p = 0 */
.Lcall_sink_loop:
    add x12, x29, #F_ARG_SLOTS
    add x12, x12, x11, lsl #5
    ldr x13, [x12, #0]              /* arg_slots[p].taint */
    add x14, x10, #64
    ldr x14, [x14, x11, lsl #3]     /* s.param_to_sink[p] */
    and x15, x13, x14               /* hit_bits */
    cbz x15, .Lcall_sink_next

    /* Update out_summary.param_to_sink[q] for caller param bits in arg_taint >> 56 */
    ldr x16, [x19, #CTX_OUT_SUMMARY]
    cbz x16, .Lcall_emit_hit
    lsr x17, x13, #56               /* pbits */
    cbz x17, .Lcall_emit_hit
    mov x0, #0                      /* q = 0 */
.Lcall_sum_q:
    mov x1, #1
    lsl x1, x1, x0
    tst x17, x1
    b.eq .Lcall_sum_q_next
    add x6, x16, #64
    ldr x12, [x6, x0, lsl #3]
    orr x12, x12, x15
    str x12, [x6, x0, lsl #3]
    add x6, x16, #128
    ldr w12, [x6, x0, lsl #2]
    cbnz w12, .Lcall_sum_q_next
    add x12, x10, #128
    ldr w12, [x12, x11, lsl #2]     /* s.sink_rule_id[p] */
    str w12, [x6, x0, lsl #2]
.Lcall_sum_q_next:
    add x0, x0, #1
    cmp x0, #8
    b.lo .Lcall_sum_q

.Lcall_emit_hit:
    ldr x16, [x19, #CTX_HITS]
    cbz x16, .Lcall_sink_next
    ldr w17, [x19, #CTX_HIT_COUNT]
    ldr w0, [x19, #CTX_HIT_CAP]
    cmp w17, w0
    b.hs .Lcfg_hit_cap

    add x1, x17, x17, lsl #1        /* hit_count * 3 */
    add x1, x16, x1, lsl #4         /* &hits[hit_count] (48B) */
    add x6, x10, #128
    ldr w12, [x6, x11, lsl #2]      /* s.sink_rule_id[p] */
    str w12, [x1, #0]               /* rule_id */
    str w4, [x1, #4]                /* inst_idx */
    str w11, [x1, #8]               /* var_id = p */
    add x6, x29, #F_ARG_ORIGINS
    ldr w12, [x6, x11, lsl #2]      /* arg_origins[p] */
    str w12, [x1, #12]              /* origin_inst */
    str x13, [x1, #16]              /* taint_mask */
    str x14, [x1, #24]              /* sink_mask */
    add x6, x29, #F_ARG_SLOTS
    add x6, x6, x11, lsl #5
    ldr q0, [x6, #16]               /* arg_slots[p].charset */
    str q0, [x1, #32]               /* charset_lo, charset_hi */
    add w17, w17, #1
    str w17, [x19, #CTX_HIT_COUNT]

.Lcall_sink_next:
    add x11, x11, #1
    cmp x11, #8
    b.lo .Lcall_sink_loop

.Lcall_ret_flow:
    /* Compute ret_taint, ret_orig, and ret_charset (v0) */
    ldr x11, [x10, #160]            /* ret_taint = s.ret_sources */
    mov w12, #MAPLE_NO_ORIGIN
    movi v0.16b, #0                 /* ret_charset = CHARSET_EMPTY */
    cbz x11, .Lcall_ret_init_done
    mov w12, w4
    movi v0.16b, #0xFF              /* ret_charset = CHARSET_ALL */
.Lcall_ret_init_done:

    mov x13, #0                     /* p = 0 */
    add x14, x29, #F_ARG_SLOTS
    add x15, x29, #F_ARG_ORIGINS
.Lcall_ret_loop:
    add x16, x14, x13, lsl #5       /* &arg_slots[p] */
    ldr x0, [x16, #0]               /* at = arg_slots[p].taint */
    ldr x17, [x10, x13, lsl #3]     /* s.param_to_ret[p] */
    and x1, x0, x17                 /* contrib */
    cbz x1, .Lcall_ret_next
    and x17, x0, #0xff0000000000ffff /* preserve PARAM_TAG_MASK | ALL_SOURCE_BITS */
    orr x1, x1, x17
    orr x11, x11, x1
    cmn w12, #1
    b.ne .Lcall_ret_cs
    ldr w12, [x15, x13, lsl #2]
.Lcall_ret_cs:
    ldr q1, [x16, #16]              /* arg_slots[p].charset */
    add x17, x10, #192
    add x17, x17, x13, lsl #4
    ldr q2, [x17]                   /* mask = s.param_charset_out[p] */
    umaxp v3.4s, v2.4s, v2.4s
    fmov x17, d3
    cbz x17, .Lcall_ret_cs_or
    and v1.16b, v1.16b, v2.16b
.Lcall_ret_cs_or:
    orr v0.16b, v0.16b, v1.16b
.Lcall_ret_next:
    add x13, x13, #1
    cmp x13, #8
    b.lo .Lcall_ret_loop

    /* Store return value if dst < num_vars */
    cmp x2, x21
    b.hs .Lcall_receiver
    add x13, x8, x2, lsl #5
    movz x14, #0x0300, lsl #48      /* CONST_TOP_VAL */
    stp x11, x14, [x13]
    str q0, [x13, #16]
    str w12, [x27, x2, lsl #2]

.Lcall_receiver:
    ldr x11, [x10, #176]            /* s.param_to_receiver */
    cbz x11, .Lcall_param_typestate
    cmp x3, x21
    b.hs .Lcall_param_typestate
    add x12, x8, x3, lsl #5         /* &out[src1] */
    ldr x13, [x12, #0]
    add x14, x29, #F_ARG_SLOTS
    mov x15, #0                     /* p = 0..8 */
.Lcall_recv_loop:
    add x16, x14, x15, lsl #5
    ldr x0, [x16]                   /* slot.taint */
    and x16, x0, x11                /* rcontrib = slot.taint & s.param_to_receiver */
    cbz x16, .Lcall_recv_next
    and x17, x0, #0xff0000000000ffff /* preserve PARAM_TAG_MASK | ALL_SOURCE_BITS */
    orr x16, x16, x17
    orr x13, x13, x16
.Lcall_recv_next:
    add x15, x15, #1
    cmp x15, #8
    b.lo .Lcall_recv_loop
    str x13, [x12, #0]

.Lcall_param_typestate:
    add x11, x29, #F_ARG_VARS
    add x12, x10, #320              /* &s.param_typestate_out[0] */
    mov x13, #0                     /* p = 0 */
.Lcall_ts_loop:
    ldr w14, [x11, x13, lsl #2]     /* arg_var = pending_args[p] */
    cmp x14, x21
    b.hs .Lcall_ts_next
    ldr x15, [x12, x13, lsl #3]     /* ts_out = s.param_typestate_out[p] */
    cbz x15, .Lcall_ts_next

    add x16, x8, x14, lsl #5        /* &out[arg_var] */
    ldr x17, [x16, #0]
    orr x17, x17, x15
    str x17, [x16, #0]

    /* Record origin if unset */
    ldr w0, [x27, x14, lsl #2]
    cmn w0, #1
    b.ne .Lcall_ts_summary
    str w4, [x27, x14, lsl #2]

.Lcall_ts_summary:
    ldr w0, [x29, #F_FINAL_PASS]
    cbz w0, .Lcall_ts_next
    ldr x0, [x19, #CTX_OUT_SUMMARY]
    cbz x0, .Lcall_ts_next
    and x15, x15, #0x000ffff000000000 /* ts_out & ALL_TYPESTATE_BITS */
    bic x15, x15, #0x0000020000000000 /* mask off TS_FREED (computed by exit-block MUST-free pass) */
    cbz x15, .Lcall_ts_next
    lsr x16, x17, #56               /* caller ptags = out[arg_var].taint >> 56 */
    cbz x16, .Lcall_ts_next
    add x0, x0, #320                /* &out_summary.param_typestate_out[0] */
    mov x1, #0                      /* cp = 0 */
.Lcall_ts_cp_loop:
    mov x5, #1
    lsl x5, x5, x1
    tst x16, x5
    b.eq .Lcall_ts_cp_next
    ldr x6, [x0, x1, lsl #3]
    orr x6, x6, x15
    str x6, [x0, x1, lsl #3]
.Lcall_ts_cp_next:
    add x1, x1, #1
    cmp x1, #8
    b.lo .Lcall_ts_cp_loop

.Lcall_ts_next:
    add x13, x13, #1
    cmp x13, #8
    b.lo .Lcall_ts_loop
    b .Lcall_clear_args

.Lcall_unresolved:
    /* Unresolved external call: mark out[dst].val = CONST_TOP_VAL (leave taint/charset/origin intact) */
    cmp x2, x21
    b.hs .Lcall_clear_args
    add x9, x8, x2, lsl #5
    movz x10, #0x0300, lsl #48      /* CONST_TOP_VAL */
    str x10, [x9, #8]

.Lcall_clear_args:
    movi v0.16b, #0
    add x9, x29, #F_ARG_SLOTS
    stp q0, q0, [x9, #0]
    stp q0, q0, [x9, #32]
    stp q0, q0, [x9, #64]
    stp q0, q0, [x9, #96]
    stp q0, q0, [x9, #128]
    stp q0, q0, [x9, #160]
    stp q0, q0, [x9, #192]
    stp q0, q0, [x9, #224]
    movi v1.16b, #0xFF
    add x9, x29, #F_ARG_ORIGINS
    stp q1, q1, [x9, #0]
    add x9, x29, #F_ARG_VARS
    stp q1, q1, [x9, #0]
    b .Lcfg_inst_next

/* --- OP_RETURN (14): var=src1 --- */
.Lop_return:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    ldr w9, [x29, #F_FINAL_PASS]
    cbz w9, .Lcfg_inst_next
    ldr x10, [x19, #CTX_OUT_SUMMARY]
    cbz x10, .Lcfg_inst_next

    add x11, x8, x3, lsl #5
    ldr x12, [x11, #0]              /* t */
    ldr q0, [x11, #16]              /* cs = out[src1].charset */
    ubfx x13, x12, #0, #56          /* payload = t & !PARAM_TAG_MASK */
    lsr x14, x12, #56               /* pbits */
    cbz x14, .Lret_write_sources
    tst x12, #0xFFFF                /* (t & ALL_SOURCE_BITS) != 0 */
    b.eq .Lret_param_bits
.Lret_write_sources:
    ldr x15, [x10, #160]
    orr x15, x15, x13
    str x15, [x10, #160]
    cbz x14, .Lcfg_inst_next

.Lret_param_bits:
    mov x15, #0
.Lret_param_loop:
    mov x16, #1
    lsl x16, x16, x15
    tst x14, x16
    b.eq .Lret_param_next
    ldr x17, [x10, x15, lsl #3]
    orr x17, x17, x13
    str x17, [x10, x15, lsl #3]
    add x16, x10, #192
    add x16, x16, x15, lsl #4
    ldr q1, [x16]
    orr v1.16b, v1.16b, v0.16b
    str q1, [x16]
.Lret_param_next:
    add x15, x15, #1
    cmp x15, #8
    b.lo .Lret_param_loop
    b .Lcfg_inst_next

/* --- OP_STORE_FIELD_SUMMARY (15): val_var=src2 --- */
.Lop_store_field_summary:
    cmp x5, x21
    b.hs .Lcfg_bad_cfg
    ldr w9, [x29, #F_FINAL_PASS]
    cbz w9, .Lcfg_inst_next
    ldr x10, [x19, #CTX_OUT_SUMMARY]
    cbz x10, .Lcfg_inst_next

    add x11, x8, x5, lsl #5
    ldr x12, [x11, #0]
    ubfx x12, x12, #0, #56
    ldr x13, [x10, #176]
    orr x13, x13, x12
    str x13, [x10, #176]
    b .Lcfg_inst_next

/* --- OP_CHARSET_INTERSECT (16): dst=dst, src1=src1, imm=mask_idx --- */
.Lop_charset_intersect:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    ldr x9, [x19, #CTX_CHARSET_MASKS]
    cbz x9, .Lcfg_bad_cfg
    ldr w10, [x19, #CTX_NUM_CHARSET_MASKS]
    cmp x7, x10
    b.hs .Lcfg_bad_cfg

    add x11, x8, x3, lsl #5         /* &out[src1] */
    ldr x12, [x11, #0]              /* taint */
    ldr q0, [x11, #16]              /* src1.charset */
    ldr w13, [x27, x3, lsl #2]      /* origins[src1] */
    add x14, x9, x7, lsl #4         /* &charset_masks[imm] */
    ldr q1, [x14]
    and v0.16b, v0.16b, v1.16b
    umaxp v2.4s, v0.4s, v0.4s
    fmov x14, d2
    cbnz x14, .Lci_store
    bic x12, x12, #0x7fff0000       /* clear ALL_INJECTION_HAZ */
.Lci_store:
    movz x14, #0x0300, lsl #48      /* CONST_TOP_VAL */
    add x11, x8, x2, lsl #5         /* &out[dst] */
    stp x12, x14, [x11]
    str q0, [x11, #16]
    mov w15, #MAPLE_NO_ORIGIN
    cmp x12, #0
    csel w13, w13, w15, ne
    str w13, [x27, x2, lsl #2]
    b .Lcfg_inst_next

/* --- OP_CHARSET_GUARD (17): src1=var, dst=parent_var, aux=1 (+parent), imm=mask_idx --- */
.Lop_charset_guard:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    ldr x9, [x19, #CTX_CHARSET_MASKS]
    cbz x9, .Lcfg_bad_cfg
    ldr w10, [x19, #CTX_NUM_CHARSET_MASKS]
    cmp x7, x10
    b.hs .Lcfg_bad_cfg

    add x14, x9, x7, lsl #4
    ldr q1, [x14]                   /* mask */

    add x11, x8, x3, lsl #5         /* &out[src1] */
    ldr q0, [x11, #16]
    and v0.16b, v0.16b, v1.16b
    str q0, [x11, #16]
    umaxp v2.4s, v0.4s, v0.4s
    fmov x12, d2
    cbnz x12, .Lcg_check_parent
    ldr x13, [x11, #0]
    bic x13, x13, #0x7fff0000
    str x13, [x11, #0]

.Lcg_check_parent:
    cmp w1, #1
    b.ne .Lcfg_inst_next
    cmp x2, x21
    b.hs .Lcfg_inst_next
    add x11, x8, x2, lsl #5         /* &out[dst] */
    ldr q0, [x11, #16]
    and v0.16b, v0.16b, v1.16b
    str q0, [x11, #16]
    umaxp v2.4s, v0.4s, v0.4s
    fmov x12, d2
    cbnz x12, .Lcfg_inst_next
    ldr x13, [x11, #0]
    bic x13, x13, #0x7fff0000
    str x13, [x11, #0]
    b .Lcfg_inst_next

/* --- OP_CHARSET_SINK (18): rule_id=dst, var=src1, imm=mask_idx --- */
.Lop_charset_sink:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    ldr x9, [x19, #CTX_CHARSET_MASKS]
    cbz x9, .Lcfg_bad_cfg
    ldr w10, [x19, #CTX_NUM_CHARSET_MASKS]
    cmp x7, x10
    b.hs .Lcfg_bad_cfg
    ldr w11, [x29, #F_FINAL_PASS]
    cbz w11, .Lcfg_inst_next

    add x11, x8, x3, lsl #5         /* &out[src1] */
    ldr q0, [x11, #16]              /* out[src1].charset */
    add x12, x9, x7, lsl #4
    ldr q1, [x12]                   /* charset_masks[imm] */
    and v0.16b, v0.16b, v1.16b      /* overlap */
    umov x12, v0.d[0]               /* overlap.lo */
    umov x13, v0.d[1]               /* overlap.hi */
    orr x14, x12, x13               /* overlap.lo | overlap.hi */
    cbz x14, .Lcfg_inst_next

    ldr x10, [x11, #0]              /* cur_taint */

    /* Update out_summary.param_to_sink[p] if non-null */
    ldr x15, [x19, #CTX_OUT_SUMMARY]
    cbz x15, .Lcsink_emit_hit
    lsr x16, x10, #56               /* pbits */
    cbz x16, .Lcsink_emit_hit
    and x17, x10, #0x7fff0000       /* cur_taint & ALL_INJECTION_HAZ */
    mov x0, #0x7fff0000
    cmp x17, #0
    csel x17, x17, x0, ne           /* haz != 0 ? haz : ALL_INJECTION_HAZ */
    mov x1, #0                      /* p = 0 */
.Lcsink_sum_loop:
    mov x5, #1
    lsl x5, x5, x1
    tst x16, x5
    b.eq .Lcsink_sum_next
    add x6, x15, #64
    ldr x0, [x6, x1, lsl #3]
    orr x0, x0, x17
    str x0, [x6, x1, lsl #3]
    add x6, x15, #128
    ldr w0, [x6, x1, lsl #2]
    cbnz w0, .Lcsink_sum_next
    str w2, [x6, x1, lsl #2]        /* rule_id = dst */
.Lcsink_sum_next:
    add x1, x1, #1
    cmp x1, #8
    b.lo .Lcsink_sum_loop

.Lcsink_emit_hit:
    ldr x15, [x19, #CTX_HITS]
    cbz x15, .Lcfg_inst_next
    ldr w16, [x19, #CTX_HIT_COUNT]
    ldr w17, [x19, #CTX_HIT_CAP]
    cmp w16, w17
    b.hs .Lcfg_hit_cap

    add x0, x16, x16, lsl #1        /* hit_count * 3 */
    add x0, x15, x0, lsl #4         /* &hits[hit_count] (48B) */
    str w2, [x0, #0]                /* rule_id */
    str w4, [x0, #4]                /* inst_idx */
    str w3, [x0, #8]                /* var_id */
    ldr w1, [x27, x3, lsl #2]       /* origin_inst */
    str w1, [x0, #12]
    str x10, [x0, #16]              /* taint_mask */
    str x14, [x0, #24]              /* sink_mask = overlap.lo | overlap.hi */
    stp x12, x13, [x0, #32]         /* charset_lo, charset_hi */
    add w16, w16, #1
    str w16, [x19, #CTX_HIT_COUNT]
    b .Lcfg_inst_next

/* --- OP_TYPESTATE (19): aux 0=SET, 1=CLEAR, 2=CHECK --- */
.Lop_typestate:
    cbz w1, .Lts_set
    cmp w1, #1
    b.eq .Lts_clear
    cmp w1, #2
    b.eq .Lts_check
    b .Lcfg_bad_cfg

.Lts_set:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x2, lsl #5
    ldr x10, [x9, #0]
    orr x10, x10, x7
    str x10, [x9, #0]
    ldr w11, [x27, x2, lsl #2]
    cmn w11, #1
    b.ne .Lts_set_summary
    str w4, [x27, x2, lsl #2]
.Lts_set_summary:
    ldr w11, [x29, #F_FINAL_PASS]
    cbz w11, .Lcfg_inst_next
    ldr x11, [x19, #CTX_OUT_SUMMARY]
    cbz x11, .Lcfg_inst_next
    and x12, x7, #0x000ffff000000000 /* imm & ALL_TYPESTATE_BITS */
    bic x12, x12, #0x0000020000000000 /* mask off TS_FREED (computed by exit-block MUST-free pass) */
    cbz x12, .Lcfg_inst_next
    lsr x13, x10, #56                /* ptags = out[dst].taint >> 56 */
    cbz x13, .Lcfg_inst_next
    add x11, x11, #320               /* &out_summary.param_typestate_out[0] */
    mov x14, #0                      /* p = 0 */
.Lts_set_sum_loop:
    mov x15, #1
    lsl x15, x15, x14
    tst x13, x15
    b.eq .Lts_set_sum_next
    ldr x16, [x11, x14, lsl #3]
    orr x16, x16, x12
    str x16, [x11, x14, lsl #3]
.Lts_set_sum_next:
    add x14, x14, #1
    cmp x14, #8
    b.lo .Lts_set_sum_loop
    b .Lcfg_inst_next

.Lts_clear:
    cmp x2, x21
    b.hs .Lcfg_bad_cfg
    add x9, x8, x2, lsl #5
    ldr x10, [x9, #0]
    bic x10, x10, x7
    str x10, [x9, #0]
    b .Lcfg_inst_next

.Lts_check:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    ldr w9, [x29, #F_FINAL_PASS]
    cbz w9, .Lcfg_inst_next
    add x9, x8, x3, lsl #5
    ldr x10, [x9, #0]
    tst x10, x7
    b.eq .Lcfg_inst_next

    ldr x12, [x19, #CTX_HITS]
    cbz x12, .Lcfg_inst_next
    ldr w13, [x19, #CTX_HIT_COUNT]
    ldr w14, [x19, #CTX_HIT_CAP]
    cmp w13, w14
    b.hs .Lcfg_hit_cap

    add x15, x13, x13, lsl #1       /* hit_count * 3 */
    add x15, x12, x15, lsl #4       /* &hits[hit_count] (48B) */
    str w2, [x15, #0]               /* rule_id */
    str w4, [x15, #4]               /* inst_idx */
    str w3, [x15, #8]               /* var_id */
    ldr w16, [x27, x3, lsl #2]      /* origin_inst */
    str w16, [x15, #12]
    str x10, [x15, #16]             /* taint_mask */
    str x7, [x15, #24]              /* sink_mask */
    ldr q0, [x9, #16]               /* out[src1].charset */
    str q0, [x15, #32]              /* charset_lo, charset_hi */
    add w13, w13, #1
    str w13, [x19, #CTX_HIT_COUNT]
    b .Lcfg_inst_next

/* --- OP_INT_CHECK (20): aux 0=NONZERO, 1=IN_BOUNDS, 2=SIZE_LE, 3=I32_RANGE --- */
.Lop_int_check:
    cmp x3, x21
    b.hs .Lcfg_bad_cfg
    cbz w1, .Lic_check_final
    cmp w1, #3
    b.eq .Lic_check_final
    b.hi .Lcfg_bad_cfg
    cmp x5, x21
    b.hs .Lcfg_bad_cfg

.Lic_check_final:
    ldr w9, [x29, #F_FINAL_PASS]
    cbz w9, .Lcfg_inst_next

    add x9, x8, x3, lsl #5          /* &out[src1] */
    cmp w1, #3
    b.eq .Lic_i32_range
    cbnz w1, .Lic_bounds

    /* aux == INT_CHECK_NONZERO (0): fire if tag1 == CONST_INT && v1 == 0 */
    ldr x10, [x9, #8]               /* out[src1].val */
    lsr x11, x10, #56               /* tag1 */
    cmp x11, #CONST_INT
    b.ne .Lcfg_inst_next
    sbfx x10, x10, #0, #56          /* v1 (signed 56-bit) */
    cbnz x10, .Lcfg_inst_next
    b .Lic_emit_hit

.Lic_i32_range:
    /* aux == INT_CHECK_I32_RANGE (3): fire if tag1 == CONST_INT && (v1 as i32 as i64) != v1 */
    ldr x10, [x9, #8]               /* out[src1].val */
    lsr x11, x10, #56               /* tag1 */
    cmp x11, #CONST_INT
    b.ne .Lcfg_inst_next
    sbfx x10, x10, #0, #56          /* v1 (signed 56-bit) */
    sxtw x11, w10
    cmp x11, x10
    b.eq .Lcfg_inst_next
    b .Lic_emit_hit

.Lic_bounds:
    /* aux == 1 (IN_BOUNDS) or 2 (SIZE_LE): require tag2 == CONST_INT && cap > 0 */
    add x10, x8, x5, lsl #5         /* &out[src2] */
    ldr x11, [x10, #8]              /* out[src2].val */
    lsr x12, x11, #56               /* tag2 */
    cmp x12, #CONST_INT
    b.ne .Lcfg_inst_next
    sbfx x11, x11, #0, #56          /* cap (signed 56-bit) */
    cmp x11, #0
    b.le .Lcfg_inst_next

    ldr x12, [x9, #8]               /* out[src1].val */
    lsr x13, x12, #56               /* tag1 */
    cmp x13, #CONST_INT
    b.ne .Lic_tainted_check

    /* Constant v1: fire if v1 < 0 || (aux==1 ? v1 >= cap : v1 > cap) */
    sbfx x12, x12, #0, #56          /* v1 (signed 56-bit) */
    cmp x12, #0
    b.lt .Lic_emit_hit
    cmp w1, #1
    b.ne .Lic_size_le
    cmp x12, x11
    b.ge .Lic_emit_hit
    b .Lcfg_inst_next
.Lic_size_le:
    cmp x12, x11
    b.gt .Lic_emit_hit
    b .Lcfg_inst_next

.Lic_tainted_check:
    /* Dynamic v1: fire if (taint & ALL_SOURCE_BITS) != 0 && (imm == 0 || (taint & imm) != 0) */
    ldr x10, [x9, #0]               /* out[src1].taint */
    tst x10, #0xFFFF                /* ALL_SOURCE_BITS */
    b.eq .Lcfg_inst_next
    cbz x7, .Lic_emit_hit
    tst x10, x7
    b.eq .Lcfg_inst_next

.Lic_emit_hit:
    ldr x12, [x19, #CTX_HITS]
    cbz x12, .Lcfg_inst_next
    ldr w13, [x19, #CTX_HIT_COUNT]
    ldr w14, [x19, #CTX_HIT_CAP]
    cmp w13, w14
    b.hs .Lcfg_hit_cap

    add x15, x13, x13, lsl #1       /* hit_count * 3 */
    add x15, x12, x15, lsl #4       /* &hits[hit_count] (48B) */
    str w2, [x15, #0]               /* rule_id = dst */
    str w4, [x15, #4]               /* inst_idx */
    str w3, [x15, #8]               /* var_id = src1 */
    ldr w16, [x27, x3, lsl #2]      /* origin_inst = origins[src1] */
    str w16, [x15, #12]
    ldr x10, [x9, #0]               /* out[src1].taint */
    str x10, [x15, #16]             /* taint_mask */
    str x7, [x15, #24]              /* sink_mask = imm */
    ldr q0, [x9, #16]               /* out[src1].charset */
    str q0, [x15, #32]              /* charset_lo, charset_hi */
    add w13, w13, #1
    str w13, [x19, #CTX_HIT_COUNT]
    b .Lcfg_inst_next

.Lcfg_inst_next:
    ldr w4, [x29, #F_INST_IDX]
    add w4, w4, #1
    str w4, [x29, #F_INST_IDX]
    b .Lcfg_inst_loop

/* --- After block instructions: propagate to enabled successors (if not final pass) --- */
.Lcfg_after_insts:
    ldr w0, [x29, #F_FINAL_PASS]
    cbnz w0, .Lcfg_next_block

    ldr w1, [x29, #F_BRANCH_MODE]
    ldr x2, [x29, #F_CUR_BLOCK_PTR]

    tst w1, #1
    b.eq .Lcfg_prop_false
    ldr w0, [x2, #8]                /* succ_true */
    cmn w0, #1
    b.eq .Lcfg_prop_false
    bl .Lcfg_propagate_succ

.Lcfg_prop_false:
    ldr w1, [x29, #F_BRANCH_MODE]
    tst w1, #2
    b.eq .Lcfg_next_block
    ldr x2, [x29, #F_CUR_BLOCK_PTR]
    ldr w0, [x2, #12]               /* succ_false */
    cmn w0, #1
    b.eq .Lcfg_next_block
    bl .Lcfg_propagate_succ

.Lcfg_next_block:
    ldr w1, [x29, #F_BLOCK_IDX]
    add w1, w1, #1
    str w1, [x29, #F_BLOCK_IDX]
    b .Lcfg_block_loop

.Lcfg_pass_end:
    ldr w0, [x29, #F_FINAL_PASS]
    cbnz w0, .Lcfg_must_free

    ldr x1, [x29, #F_ITERS_RUN]
    add x1, x1, #1
    str x1, [x29, #F_ITERS_RUN]
    ldr w2, [x29, #F_CHANGED]
    cbnz w2, .Lcfg_fp_iter

.Lcfg_fp_done:
    ldr x1, [x29, #F_ITERS_RUN]
    str w1, [x19, #CTX_ITERS_RUN]

    /* Start final verification & summary extraction pass */
    mov w0, #1
    str w0, [x29, #F_FINAL_PASS]
    str wzr, [x29, #F_BLOCK_IDX]
    b .Lcfg_block_loop

/* --- Post-pass: Exit-block MUST-free computation for TS_FREED (1 << 41) --- */
.Lcfg_must_free:
    ldr x0, [x19, #CTX_OUT_SUMMARY]
    cbz x0, .Lcfg_ok

    mov x1, #0                      /* saw_freed_mask = 0 (8-bit) */
    mov x2, #0                      /* saw_nonfreed_real_mask = 0 (8-bit) */
    mov x3, #0                      /* b = 0 */
    ldr x4, [x29, #F_BLOCK_STRIDE]  /* num_vars * 32 */
    movz x5, #0x0300, lsl #48       /* CONST_TOP_VAL */

.Lmf_block_loop:
    cmp x3, x20
    b.hs .Lmf_apply
    ldrb w6, [x28, x3]              /* block_reach[b] */
    cbz w6, .Lmf_block_next

    add x6, x23, x3, lsl #4         /* &blocks[b] */
    ldr w7, [x6, #8]                /* succ_true */
    cmn w7, #1
    b.ne .Lmf_block_next
    ldr w7, [x6, #12]               /* succ_false */
    cmn w7, #1
    b.ne .Lmf_block_next

    /* Reachable CFG exit block: scan out_states[b * num_vars + v] for TS_FREED */
    mul x7, x3, x4
    add x7, x26, x7                 /* ptr = &out_states[b * num_vars] */
    mov x8, x21                     /* v_rem = num_vars */
    mov x9, #0                      /* block_freed_mask = 0 */
.Lmf_var_loop:
    ldr x10, [x7, #0]               /* out[b][v].taint */
    tbz x10, #41, .Lmf_var_next     /* skip if TS_FREED (bit 41) not set */
    lsr x11, x10, #56               /* param_tags (bits 56..63) */
    orr x9, x9, x11
.Lmf_var_next:
    add x7, x7, #32
    subs x8, x8, #1
    b.ne .Lmf_var_loop

    orr x1, x1, x9                  /* saw_freed_mask |= block_freed_mask */

    /* Check if exit block b is a trivial void early-return (e.g. `if (!p) return;`):
     *   inst_len >= 2,
     *   inst[end - 2] == OP_KILL(dst=tmp, imm=CONST_TOP_VAL),
     *   inst[end - 1] == OP_RETURN(src1=tmp),
     *   and all preceding insts in [start .. end - 2) are guards/NOPs
     *   (OP_NOP, OP_GUARD_SANITIZE, OP_CHARSET_GUARD, or OP_TYPESTATE with aux=TS_OP_CLEAR). */
    ldr w10, [x6, #0]               /* inst_start */
    ldr w11, [x6, #4]               /* inst_len */
    cmp x11, #2
    b.lo .Lmf_real_exit

    add x12, x10, x11               /* end = inst_start + inst_len */
    sub x13, x12, #2                /* prev_idx = end - 2 */
    add x14, x24, x13, lsl #4       /* &insts[end - 2] */
    ldrb w15, [x14, #0]             /* prev.op */
    cmp w15, #5                     /* OP_KILL */
    b.ne .Lmf_real_exit
    ldr x15, [x14, #8]              /* prev.imm */
    cmp x15, x5                     /* CONST_TOP_VAL */
    b.ne .Lmf_real_exit
    ldrh w16, [x14, #2]             /* prev.dst */

    add x14, x14, #16               /* &insts[end - 1] */
    ldrb w15, [x14, #0]             /* last.op */
    cmp w15, #14                    /* OP_RETURN */
    b.ne .Lmf_real_exit
    ldrh w15, [x14, #4]             /* last.src1 */
    cmp w15, w16
    b.ne .Lmf_real_exit

    mov x12, x10                    /* k = inst_start */
.Lmf_prefix_loop:
    cmp x12, x13
    b.hs .Lmf_block_next            /* trivial void early-return -> skip! */
    add x14, x24, x12, lsl #4       /* &insts[k] */
    ldrb w15, [x14, #0]             /* k.op */
    cbz w15, .Lmf_prefix_next       /* OP_NOP (0) */
    cmp w15, #8                     /* OP_GUARD_SANITIZE (8) */
    b.eq .Lmf_prefix_next
    cmp w15, #17                    /* OP_CHARSET_GUARD (17) */
    b.eq .Lmf_prefix_next
    cmp w15, #19                    /* OP_TYPESTATE (19) */
    b.ne .Lmf_real_exit
    ldrb w15, [x14, #1]             /* k.aux */
    cmp w15, #1                     /* TS_OP_CLEAR (1) */
    b.ne .Lmf_real_exit
.Lmf_prefix_next:
    add x12, x12, #1
    b .Lmf_prefix_loop

.Lmf_real_exit:
    mvn x10, x9
    and x10, x10, #0xFF
    orr x2, x2, x10                 /* saw_nonfreed_real_mask |= (!block_freed_mask) & 0xFF */

.Lmf_block_next:
    add x3, x3, #1
    b .Lmf_block_loop

.Lmf_apply:
    bic x1, x1, x2                  /* must_free_mask = saw_freed_mask & !saw_nonfreed_real_mask */
    and x1, x1, #0xFF
    cbz x1, .Lcfg_ok
    add x0, x0, #320                /* &out_summary.param_typestate_out[0] */
    mov x3, #0                      /* p = 0 */
    mov x4, #1
    lsl x4, x4, #41                 /* TS_FREED = 1 << 41 */
.Lmf_apply_loop:
    mov x5, #1
    lsl x5, x5, x3
    tst x1, x5
    b.eq .Lmf_apply_next
    ldr x6, [x0, x3, lsl #3]
    orr x6, x6, x4
    str x6, [x0, x3, lsl #3]
.Lmf_apply_next:
    add x3, x3, #1
    cmp x3, #8
    b.lo .Lmf_apply_loop
    b .Lcfg_ok

/* --- Helper: propagate out_b -> in_states[succ (w0)] with NEON 32B fast skip --- */
.Lcfg_propagate_succ:
    mov w0, w0                      /* zero-extend succ */
    ldrb w3, [x28, x0]
    cbnz w3, .Lprop_join
    mov w3, #1
    strb w3, [x28, x0]
    str w3, [x29, #F_CHANGED]

.Lprop_join:
    ldr x4, [x29, #F_BLOCK_STRIDE]
    mul x5, x0, x4
    add x6, x25, x5                 /* dst = &in_states[succ * num_vars] */
    ldr x7, [x29, #F_CUR_OUT_B]     /* src = out_b */
    mov x8, x21                     /* v_rem = num_vars */
    movz x14, #0x0300, lsl #48      /* CONST_TOP_VAL */
    mov w15, #0                     /* local changed */

.Lprop_loop:
    ldp q0, q1, [x6]                /* in_tv, in_cs */
    ldp q2, q3, [x7]                /* out_tv, out_cs */
    eor v4.16b, v0.16b, v2.16b
    eor v2.16b, v1.16b, v3.16b
    orr v4.16b, v4.16b, v2.16b
    umaxp v4.4s, v4.4s, v4.4s
    fmov x9, d4
    cbz x9, .Lprop_next             /* identical 256-bit slot -> skip! */

    ldp x9, x10, [x6]               /* in_taint, in_val */
    ldp x11, x12, [x7]              /* out_taint, out_val */
    orr x13, x9, x11                /* new_taint */

    /* new_val lattice join */
    cbz x10, .Lprop_use_out
    cbz x12, .Lprop_use_in
    cmp x10, x12
    csel x16, x10, x14, eq
    b .Lprop_check_diff
.Lprop_use_out:
    mov x16, x12
    b .Lprop_check_diff
.Lprop_use_in:
    mov x16, x10

.Lprop_check_diff:
    orr v2.16b, v1.16b, v3.16b      /* new_cs = in_cs | out_cs */
    eor v4.16b, v2.16b, v1.16b      /* cs_diff */
    umaxp v4.4s, v4.4s, v4.4s
    fmov x12, d4
    eor x11, x13, x9
    eor x17, x16, x10
    orr x11, x11, x17
    orr x11, x11, x12
    cbz x11, .Lprop_next
    stp x13, x16, [x6]
    str q2, [x6, #16]
    mov w15, #1

.Lprop_next:
    add x6, x6, #32
    add x7, x7, #32
    subs x8, x8, #1
    b.ne .Lprop_loop

    cbz w15, .Lprop_ret
    str w15, [x29, #F_CHANGED]
.Lprop_ret:
    ret

/* --- Exit paths --- */
.Lcfg_ok:
    mov w0, #MAPLE_OK
    b .Lcfg_epilogue

.Lcfg_null:
    mov w0, #MAPLE_ERR_NULL_PTR
    b .Lcfg_epilogue

.Lcfg_hit_cap:
    mov w0, #MAPLE_ERR_HIT_CAP
    b .Lcfg_epilogue

.Lcfg_bad_cfg:
    mov w0, #MAPLE_ERR_BAD_CFG

.Lcfg_epilogue:
    ldp x27, x28, [sp, #80]
    ldp x25, x26, [sp, #64]
    ldp x23, x24, [sp, #48]
    ldp x21, x22, [sp, #32]
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp, #0]
    add sp, sp, #F_FRAME_SIZE
    ret

.Lcfg_null_early:
    mov w0, #MAPLE_ERR_NULL_PTR
    ret

.Lcfg_bad_abi_early:
    mov w0, #MAPLE_ERR_BAD_ABI
    ret

/* ============================================================================
 * 5. int32_t maple_infer_int8(
 *        const MapleMnetView* model,      // x0
 *        const uint16_t*      features,   // x1
 *        uint32_t             num_feats,  // w2
 *        int32_t*             out_logits  // x3
 *    );
 *
 * Quantized 2-layer INT8 sparse-feature MLP (hidden_dim = 32, num_classes in 1..=64).
 * Uses only caller-saved GPRs x0..x15 and NEON v0..v6 (no callee-saved spills).
 * Stack buffer: [sp, #0..127] = h[32] (int32_t, 16-byte aligned).
 * ============================================================================ */
.p2align 2
.globl ENTRY(maple_infer_int8)
ENTRY(maple_infer_int8):
    cbz x0, .Lmi_null_early
    cbz x3, .Lmi_null_early
    mov w2, w2                      /* zero-extend num_feats into x2 */
    cbz w2, .Lmi_feats_ok
    cbz x1, .Lmi_null_early
.Lmi_feats_ok:
    ldp x4, x5, [x0, #MNET_W1]      /* x4 = w1, x5 = b1 */
    ldp x6, x7, [x0, #MNET_W2]      /* x6 = w2, x7 = b2 */
    cbz x4, .Lmi_null_early
    cbz x5, .Lmi_null_early
    cbz x6, .Lmi_null_early
    cbz x7, .Lmi_null_early

    ldp w8, w9, [x0, #MNET_INPUT_DIM]     /* w8 = input_dim, w9 = hidden_dim */
    ldp w10, w11, [x0, #MNET_NUM_CLASSES] /* x10 = num_classes (zero-ext), w11 = shift1 */
    cbz w8, .Lmi_bad_cfg_early
    cmp w9, #32
    b.ne .Lmi_bad_cfg_early
    cbz w10, .Lmi_bad_cfg_early
    cmp w10, #64
    b.hi .Lmi_bad_cfg_early
    cmp w11, #31
    b.hi .Lmi_bad_cfg_early

    sub sp, sp, #128

    /* Layer 1: initialize h[0..31] from b1[0..31] (128 bytes = 8 x 16B) */
    ldp q0, q1, [x5, #0]
    ldp q2, q3, [x5, #32]
    stp q0, q1, [sp, #0]
    stp q2, q3, [sp, #32]
    ldp q0, q1, [x5, #64]
    ldp q2, q3, [x5, #96]
    stp q0, q1, [sp, #64]
    stp q2, q3, [sp, #96]

    cbz w2, .Lmi_relu
    mov x12, #0                     /* i = 0 */

.Lmi_feat_loop:
    ldrh w13, [x1, x12, lsl #1]     /* f = features[i] (zero-extended) */
    cmp w13, w8                     /* f >= input_dim? */
    b.hs .Lmi_bad_cfg
    add x13, x4, x13, lsl #5        /* row = w1 + (f << 5) */

    /* Accumulate row[0..15] (i8 -> i32) into h[0..15] */
    ldr q0, [x13, #0]
    sxtl  v1.8h, v0.8b
    sxtl2 v2.8h, v0.16b

    sxtl  v3.4s, v1.4h
    ldr   q4, [sp, #0]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #0]

    sxtl2 v3.4s, v1.8h
    ldr   q4, [sp, #16]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #16]

    sxtl  v3.4s, v2.4h
    ldr   q4, [sp, #32]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #32]

    sxtl2 v3.4s, v2.8h
    ldr   q4, [sp, #48]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #48]

    /* Accumulate row[16..31] (i8 -> i32) into h[16..31] */
    ldr q0, [x13, #16]
    sxtl  v1.8h, v0.8b
    sxtl2 v2.8h, v0.16b

    sxtl  v3.4s, v1.4h
    ldr   q4, [sp, #64]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #64]

    sxtl2 v3.4s, v1.8h
    ldr   q4, [sp, #80]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #80]

    sxtl  v3.4s, v2.4h
    ldr   q4, [sp, #96]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #96]

    sxtl2 v3.4s, v2.8h
    ldr   q4, [sp, #112]
    add   v4.4s, v4.4s, v3.4s
    str   q4, [sp, #112]

    add x12, x12, #1
    cmp x12, x2
    b.lo .Lmi_feat_loop

.Lmi_relu:
    /* ReLU + arithmetic right shift by shift1 + saturate [0, 127] -> h_q[0..31]
     * Result kept directly in v0.16b (h_q[0..15]) and v1.16b (h_q[16..31]). */
    movi v4.4s, #0
    neg  w14, w11                   /* -shift1 in -31..0 for SSHL right shift */
    dup  v5.4s, w14

    /* First 16 hidden units -> v0.16b */
    ldp  q0, q1, [sp, #0]
    ldp  q2, q3, [sp, #32]
    smax v0.4s, v0.4s, v4.4s
    smax v1.4s, v1.4s, v4.4s
    smax v2.4s, v2.4s, v4.4s
    smax v3.4s, v3.4s, v4.4s
    sshl v0.4s, v0.4s, v5.4s
    sshl v1.4s, v1.4s, v5.4s
    sshl v2.4s, v2.4s, v5.4s
    sshl v3.4s, v3.4s, v5.4s
    sqxtn  v0.4h, v0.4s
    sqxtn2 v0.8h, v1.4s
    sqxtn  v2.4h, v2.4s
    sqxtn2 v2.8h, v3.4s
    sqxtn  v0.8b, v0.8h
    sqxtn2 v0.16b, v2.8h

    /* Second 16 hidden units -> v1.16b (preserving v0.16b) */
    ldp  q1, q2, [sp, #64]
    ldp  q3, q6, [sp, #96]
    smax v1.4s, v1.4s, v4.4s
    smax v2.4s, v2.4s, v4.4s
    smax v3.4s, v3.4s, v4.4s
    smax v6.4s, v6.4s, v4.4s
    sshl v1.4s, v1.4s, v5.4s
    sshl v2.4s, v2.4s, v5.4s
    sshl v3.4s, v3.4s, v5.4s
    sshl v6.4s, v6.4s, v5.4s
    sqxtn  v1.4h, v1.4s
    sqxtn2 v1.8h, v2.4s
    sqxtn  v3.4h, v3.4s
    sqxtn2 v3.8h, v6.4s
    sqxtn  v1.8b, v1.8h
    sqxtn2 v1.16b, v3.8h

    /* Layer 2: Dense num_classes x 32 INT8 x INT8 -> INT32 dot product + b2[c].
     * Max pairwise product sum in i16 is 2 * 127 * 127 = 32258 <= 32767,
     * min is 2 * 127 * (-128) = -32512 >= -32768 (zero i16 overflow). */
    mov x12, #0                     /* c = 0 */

.Lmi_cls_loop:
    ldp    q2, q3, [x6], #32        /* v2 = w2_row[0..15], v3 = w2_row[16..31] */
    smull  v4.8h, v0.8b, v2.8b
    smlal2 v4.8h, v0.16b, v2.16b
    saddlp v4.4s, v4.8h
    smull  v5.8h, v1.8b, v3.8b
    smlal2 v5.8h, v1.16b, v3.16b
    sadalp v4.4s, v5.8h
    addv   s4, v4.4s
    fmov   w14, s4
    ldr    w15, [x7, x12, lsl #2]
    add    w14, w14, w15
    str    w14, [x3, x12, lsl #2]

    add x12, x12, #1
    cmp x12, x10
    b.lo .Lmi_cls_loop

    add sp, sp, #128
    mov w0, #MAPLE_OK
    ret

.Lmi_bad_cfg:
    add sp, sp, #128
.Lmi_bad_cfg_early:
    mov w0, #MAPLE_ERR_BAD_CFG
    ret

.Lmi_null_early:
    mov w0, #MAPLE_ERR_NULL_PTR
    ret

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",@progbits
#endif
