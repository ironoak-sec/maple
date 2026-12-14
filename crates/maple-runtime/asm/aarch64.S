/* Maple hand-written AArch64 NEON assembly runtime (macOS Mach-O & Linux ELF).
 * Zero heap allocations, zero libc calls, strict bounds checking on all buffers.
 * Uses only caller-saved NEON registers v0..v4 (preserving callee-saved d8..d15). */

#ifdef __APPLE__
#define ENTRY(name) _##name
#else
#define ENTRY(name) name
#endif

/* Status codes */
#define MAPLE_OK            0
#define MAPLE_ERR_NULL_PTR -2
#define MAPLE_ERR_LINE_CAP -4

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

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",@progbits
#endif
