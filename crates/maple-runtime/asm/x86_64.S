/* Maple hand-written x86_64 SSE2 assembly runtime (macOS Mach-O, Linux ELF, Windows COFF).
 * Zero heap allocations, zero libc calls, strict bounds checking on all buffers.
 * Baseline x86-64 SSE2 only; uses only xmm0..xmm5 (volatile on SysV and Win64,
 * automatically preserving Win64 callee-saved xmm6..xmm15). */

.intel_syntax noprefix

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

/* Stack frame offsets for maple_solve_cfg (relative to rbp, 16-byte aligned) */
#define F_MAX_ITERS        -48
#define F_ITERS_RUN        -56
#define F_BLOCK_STRIDE     -64
#define F_CUR_BLOCK_PTR    -72
#define F_CUR_OUT_B        -80
#define F_NUM_BLOCKS       -88
#define F_NUM_VARS         -96
#define F_NUM_INSTS        -104
#define F_CHANGED          -108
#define F_FINAL_PASS       -112
#define F_BLOCK_IDX        -116
#define F_BRANCH_MODE      -120
#define F_INST_END         -124
#define F_INST_IDX         -128
#define F_ARG_ORIGINS      -160     /* 8 * 4  = 32B  [-160..-129] (16B aligned) */
#define F_ARG_VARS         -192     /* 8 * 4  = 32B  [-192..-161] (16B aligned) */
#define F_ARG_SLOTS        -448     /* 8 * 32 = 256B [-448..-193] (16B aligned) */
#define F_FRAME_SUB        408      /* rbp - 40 - 408 = rbp - 448 (16B aligned) */

.text

/* ============================================================================
 * 1. int32_t maple_index_lines(
 *        const uint8_t* src,       // rdi
 *        size_t         len,       // rsi
 *        uint32_t*      out_off,   // rdx
 *        size_t         cap,       // rcx
 *        size_t*        out_count  // r8
 *    );
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_index_lines)
ENTRY(maple_index_lines):
#ifdef _WIN32
    push rdi
    push rsi
    sub rsp, 8
    mov rdi, rcx
    mov rsi, rdx
    mov rdx, r8
    mov rcx, r9
    mov r8, [rsp + 64]
    call .Lsysv_index_lines
    add rsp, 8
    pop rsi
    pop rdi
    ret
.Lsysv_index_lines:
#endif
    test r8, r8
    jz .Lil_null
    test rsi, rsi
    jz .Lil_src_ok
    test rdi, rdi
    jz .Lil_null
.Lil_src_ok:
    test rcx, rcx
    jz .Lil_cap_err
    test rdx, rdx
    jz .Lil_null

    push rbx
    push r12

    /* Always emit line 1 offset 0 first */
    mov dword ptr [rdx], 0
    mov r9, 1                       /* count = 1 */
    xor r10d, r10d                  /* pos = 0 */

    cmp rsi, 16
    jb .Lil_tail

    /* SSE2 splat of 0x0A into xmm0 */
    mov eax, 0x0A0A0A0A
    movd xmm0, eax
    pshufd xmm0, xmm0, 0
    lea r11, [rsi - 16]             /* vec_last = len - 16 */

.Lil_vec:
    movdqu xmm1, [rdi + r10]
    pcmpeqb xmm1, xmm0
    pmovmskb eax, xmm1
    test eax, eax
    jz .Lil_vec_next

.Lil_vec_bits:
    cmp r9, rcx
    jae .Lil_cap_err_pop
    bsf ebx, eax
    lea r12, [r10 + rbx + 1]
    mov [rdx + r9*4], r12d
    inc r9
    lea ebx, [eax - 1]
    and eax, ebx
    jnz .Lil_vec_bits

.Lil_vec_next:
    add r10, 16
    cmp r10, r11
    jbe .Lil_vec

.Lil_tail:
    cmp r10, rsi
    jae .Lil_done
.Lil_tail_loop:
    cmp byte ptr [rdi + r10], 0x0A
    jne .Lil_tail_next
    cmp r9, rcx
    jae .Lil_cap_err_pop
    lea r12, [r10 + 1]
    mov [rdx + r9*4], r12d
    inc r9
.Lil_tail_next:
    inc r10
    cmp r10, rsi
    jb .Lil_tail_loop

.Lil_done:
    mov [r8], r9
    xor eax, eax
    pop r12
    pop rbx
    ret

.Lil_cap_err_pop:
    pop r12
    pop rbx
.Lil_cap_err:
    mov eax, MAPLE_ERR_LINE_CAP
    ret

.Lil_null:
    mov eax, MAPLE_ERR_NULL_PTR
    ret


/* ============================================================================
 * 2. int32_t maple_scan_bytes(
 *        const uint8_t*     src,         // rdi
 *        size_t             len,         // rsi
 *        const MapleNeedle* needles,     // rdx
 *        size_t             num_needles, // rcx
 *        uint64_t*          out_mask     // r8
 *    );
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_scan_bytes)
ENTRY(maple_scan_bytes):
#ifdef _WIN32
    push rdi
    push rsi
    sub rsp, 8
    mov rdi, rcx
    mov rsi, rdx
    mov rdx, r8
    mov rcx, r9
    mov r8, [rsp + 64]
    call .Lsysv_scan_bytes
    add rsp, 8
    pop rsi
    pop rdi
    ret
.Lsysv_scan_bytes:
#endif
    test r8, r8
    jz .Lsb_null
    test rsi, rsi
    jz .Lsb_src_ok
    test rdi, rdi
    jz .Lsb_null
.Lsb_src_ok:
    test rcx, rcx
    jz .Lsb_zero_done
    test rdx, rdx
    jz .Lsb_null

    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 56                     /* 40 + 56 = 96B (16B aligned) */

    /* Locals:
     * [rbp - 48]: needles
     * [rbp - 56]: num_needles
     * [rbp - 64]: needle_idx
     * [rbp - 72]: out_mask_ptr
     * [rbp - 80]: vec_last
     * [rbp - 84]: b0_a (u32)
     * [rbp - 88]: b0_b (u32)
     */
    mov [rbp - 48], rdx
    mov [rbp - 56], rcx
    mov qword ptr [rbp - 64], 0
    mov [rbp - 72], r8

    xor r12d, r12d                  /* out_mask accum */

.Lsb_needle_loop:
    mov rax, [rbp - 64]
    cmp rax, [rbp - 56]
    jae .Lsb_finish

    shl rax, 4
    add rax, [rbp - 48]
    mov r13, rax                    /* needle_ptr */

    movzx r14d, byte ptr [r13 + 8]  /* nlen */
    test r14d, r14d
    jz .Lsb_next_needle
    cmp r14d, 8
    ja .Lsb_next_needle

    movzx ecx, byte ptr [r13 + 9]   /* bit_index */
    cmp ecx, 64
    jae .Lsb_next_needle

    mov r9, 1
    shl r9, cl                      /* bit_mask = 1u64 << bit_index */
    test r12, r9
    jnz .Lsb_next_needle

    cmp rsi, r14                    /* len < nlen? */
    jb .Lsb_next_needle

    movzx r8d, word ptr [r13 + 10]  /* flags */
    and r8d, 1                      /* ci = flags & 1 */

    mov r15, rsi
    sub r15, r14
    inc r15                         /* limit = len - nlen + 1 */

    movzx eax, byte ptr [r13]       /* b0 */
    mov edx, eax                    /* b0_a */
    mov ecx, eax                    /* b0_b */
    test r8d, r8d
    jz .Lsb_b0_ready
    mov r10d, eax
    or r10d, 0x20
    lea r11d, [r10d - 0x61]
    cmp r11d, 25
    ja .Lsb_b0_ready
    mov edx, r10d                   /* lowercase */
    mov ecx, r10d
    xor ecx, 0x20                   /* uppercase */

.Lsb_b0_ready:
    mov [rbp - 84], edx
    mov [rbp - 88], ecx

    /* Splat b0_a -> xmm0, b0_b -> xmm1 (baseline SSE2) */
    imul edx, edx, 0x01010101
    movd xmm0, edx
    pshufd xmm0, xmm0, 0
    imul ecx, ecx, 0x01010101
    movd xmm1, ecx
    pshufd xmm1, xmm1, 0

    xor ebx, ebx                    /* pos = 0 */
    cmp r15, 16
    jb .Lsb_tail
    lea rax, [r15 - 16]
    mov [rbp - 80], rax             /* vec_last = limit - 16 */

.Lsb_vec:
    movdqu xmm2, [rdi + rbx]
    movdqa xmm3, xmm2
    pcmpeqb xmm2, xmm0
    pcmpeqb xmm3, xmm1
    por xmm2, xmm3
    pmovmskb eax, xmm2
    test eax, eax
    jz .Lsb_vec_next

.Lsb_vec_cand:
    bsf ecx, eax
    lea r10, [rbx + rcx]            /* cand = pos + k */
    mov r11, 1                      /* j = 1 */
    cmp r11, r14
    jae .Lsb_matched
    test r8d, r8d
    jnz .Lsb_vec_ci_cmp

.Lsb_vec_cs_cmp:
    lea rdx, [r10 + r11]
    movzx ecx, byte ptr [rdi + rdx]
    cmp cl, byte ptr [r13 + r11]
    jne .Lsb_vec_cand_next
    inc r11
    cmp r11, r14
    jb .Lsb_vec_cs_cmp
    jmp .Lsb_matched

.Lsb_vec_ci_cmp:
    lea rdx, [r10 + r11]
    movzx ecx, byte ptr [rdi + rdx]
    lea edx, [ecx - 0x41]
    cmp edx, 25
    ja .Lsb_vci_1
    or ecx, 0x20
.Lsb_vci_1:
    movzx edx, byte ptr [r13 + r11]
    push rax
    lea eax, [edx - 0x41]
    cmp eax, 25
    ja .Lsb_vci_2
    or edx, 0x20
.Lsb_vci_2:
    pop rax
    cmp ecx, edx
    jne .Lsb_vec_cand_next
    inc r11
    cmp r11, r14
    jb .Lsb_vec_ci_cmp
    jmp .Lsb_matched

.Lsb_vec_cand_next:
    lea ecx, [eax - 1]
    and eax, ecx
    jnz .Lsb_vec_cand

.Lsb_vec_next:
    add rbx, 16
    cmp rbx, [rbp - 80]
    jbe .Lsb_vec

.Lsb_tail:
    cmp rbx, r15
    jae .Lsb_next_needle
.Lsb_tail_loop:
    movzx eax, byte ptr [rdi + rbx]
    cmp eax, [rbp - 84]
    je .Lsb_tail_check
    cmp eax, [rbp - 88]
    jne .Lsb_tail_next
.Lsb_tail_check:
    mov r11, 1
    cmp r11, r14
    jae .Lsb_matched
    test r8d, r8d
    jnz .Lsb_tail_ci_cmp
.Lsb_tail_cs_cmp:
    lea rdx, [rbx + r11]
    movzx ecx, byte ptr [rdi + rdx]
    cmp cl, byte ptr [r13 + r11]
    jne .Lsb_tail_next
    inc r11
    cmp r11, r14
    jb .Lsb_tail_cs_cmp
    jmp .Lsb_matched
.Lsb_tail_ci_cmp:
    lea rdx, [rbx + r11]
    movzx ecx, byte ptr [rdi + rdx]
    lea eax, [ecx - 0x41]
    cmp eax, 25
    ja .Lsb_tci_1
    or ecx, 0x20
.Lsb_tci_1:
    movzx edx, byte ptr [r13 + r11]
    lea eax, [edx - 0x41]
    cmp eax, 25
    ja .Lsb_tci_2
    or edx, 0x20
.Lsb_tci_2:
    cmp ecx, edx
    jne .Lsb_tail_next
    inc r11
    cmp r11, r14
    jb .Lsb_tail_ci_cmp
    jmp .Lsb_matched

.Lsb_tail_next:
    inc rbx
    cmp rbx, r15
    jb .Lsb_tail_loop
    jmp .Lsb_next_needle

.Lsb_matched:
    or r12, r9

.Lsb_next_needle:
    inc qword ptr [rbp - 64]
    jmp .Lsb_needle_loop

.Lsb_finish:
    mov r8, [rbp - 72]
    mov [r8], r12
    xor eax, eax
    add rsp, 56
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

.Lsb_zero_done:
    mov qword ptr [r8], 0
    xor eax, eax
    ret

.Lsb_null:
    mov eax, MAPLE_ERR_NULL_PTR
    ret


/* ============================================================================
 * 3. int32_t maple_compose_summaries(
 *        const MapleSummaryEdge* edges,     // rdi
 *        uint32_t                num_edges, // esi
 *        MapleFuncSummary*       summaries, // rdx
 *        uint32_t                num_funcs  // ecx
 *    );
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_compose_summaries)
ENTRY(maple_compose_summaries):
#ifdef _WIN32
    push rdi
    push rsi
    sub rsp, 8
    mov rdi, rcx
    mov esi, edx
    mov rdx, r8
    mov ecx, r9d
    call .Lsysv_compose_summaries
    add rsp, 8
    pop rsi
    pop rdi
    ret
.Lsysv_compose_summaries:
#endif
    mov esi, esi                    /* zero-extend num_edges */
    mov ecx, ecx                    /* zero-extend num_funcs */
    test rsi, rsi
    jz .Lcs_ok_early
    test rdi, rdi
    jz .Lcs_null_early
    test rcx, rcx
    jz .Lcs_bad_cfg_early
    test rdx, rdx
    jz .Lcs_null_early

    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 16                     /* [rsp + 0] = num_funcs, [rsp + 8] = max_iters */

    mov [rsp + 0], rcx
    lea rax, [rcx * 4]
    mov r8, 32
    cmp rax, r8
    cmovb rax, r8
    mov [rsp + 8], rax              /* max_iters */

    xor r9d, r9d                    /* iter = 0 */

.Lcs_iter:
    xor r10d, r10d                  /* changed = 0 */
    xor r11d, r11d                  /* e_idx = 0 */

.Lcs_edge:
    mov rbx, r11
    shl rbx, 5
    add rbx, rdi                    /* &edges[e_idx] (32B) */

    mov eax, [rbx + 0]              /* caller_idx */
    mov r12d, [rbx + 4]             /* callee_idx */
    mov rcx, [rsp + 0]              /* num_funcs */
    cmp rax, rcx
    jae .Lcs_bad_cfg
    cmp r12, rcx
    jae .Lcs_bad_cfg

    /* caller = &summaries[caller_idx], callee = &summaries[callee_idx] (384B = 3*128) */
    lea r13, [rax + rax*2]
    shl r13, 7
    add r13, rdx
    lea r14, [r12 + r12*2]
    shl r14, 7
    add r14, rdx

    mov r15, [rbx + 24]
    not r15                         /* san = !arg_sanitize_mask */

    cmp dword ptr [rbx + 16], 0     /* ret_reaches_caller_ret */
    je .Lcs_params_start

    mov rax, [r14 + 160]            /* callee.ret_sources */
    and rax, r15
    mov r12, [r13 + 160]            /* caller.ret_sources */
    or rax, r12
    cmp rax, r12
    je .Lcs_params_start
    mov [r13 + 160], rax
    mov r10d, 1

.Lcs_params_start:
    xor r8d, r8d                    /* j = 0 */
.Lcs_param_loop:
    movzx ecx, byte ptr [rbx + 8 + r8] /* p = arg_param_map[j] */
    cmp ecx, 8
    jae .Lcs_param_next

    cmp dword ptr [rbx + 16], 0
    je .Lcs_param_sink
    mov rax, [r14 + r8*8]           /* callee.param_to_ret[j] */
    and rax, r15
    mov r12, [r13 + rcx*8]          /* caller.param_to_ret[p] */
    or rax, r12
    cmp rax, r12
    je .Lcs_param_charset
    mov [r13 + rcx*8], rax
    mov r10d, 1

.Lcs_param_charset:
    /* Propagate param_charset_out: caller.param_charset_out[p] |= callee.param_charset_out[j] */
    mov rax, r8
    shl rax, 4
    movdqa xmm0, [r14 + 192 + rax]  /* callee_cs */
    mov r12, rcx
    shl r12, 4
    movdqa xmm1, [r13 + 192 + r12]  /* caller_cs */
    movdqa xmm2, xmm1
    por xmm2, xmm0                  /* new_cs */
    movdqa xmm0, xmm2
    pcmpeqb xmm0, xmm1
    pmovmskb eax, xmm0
    cmp eax, 0xFFFF
    je .Lcs_param_sink
    movdqa [r13 + 192 + r12], xmm2
    mov r10d, 1

.Lcs_param_sink:
    mov rax, [r14 + 64 + r8*8]      /* callee.param_to_sink[j] */
    and rax, r15                    /* propagated_sink */
    test rax, rax
    jz .Lcs_param_typestate

    mov r12, [r13 + 64 + rcx*8]     /* old */
    push rdx
    mov rdx, r12
    and rdx, rax
    cmp rdx, rax
    pop rdx
    je .Lcs_param_typestate

    or r12, rax
    mov [r13 + 64 + rcx*8], r12
    cmp dword ptr [r13 + 128 + rcx*4], 0
    jne .Lcs_sink_changed
    mov eax, [r14 + 128 + r8*4]     /* callee.sink_rule_id[j] */
    mov [r13 + 128 + rcx*4], eax

.Lcs_sink_changed:
    mov r10d, 1

.Lcs_param_typestate:
    /* Propagate param_typestate_out: caller.param_typestate_out[p] |= callee.param_typestate_out[j]
     * When EDGE_FLAG_CONDITIONAL_CALL (edge.pad bit 0) is set, mask off TS_FREED (1 << 41). */
    mov rax, [r14 + 320 + r8*8]     /* callee.param_typestate_out[j] */
    test dword ptr [rbx + 20], 1    /* edge.pad & EDGE_FLAG_CONDITIONAL_CALL */
    jz .Lcs_ts_apply
    btr rax, 41                     /* mask off TS_FREED (1 << 41) */
.Lcs_ts_apply:
    test rax, rax
    jz .Lcs_param_next
    mov r12, [r13 + 320 + rcx*8]    /* caller.param_typestate_out[p] */
    or rax, r12
    cmp rax, r12
    je .Lcs_param_next
    mov [r13 + 320 + rcx*8], rax
    mov r10d, 1

.Lcs_param_next:
    inc r8
    cmp r8, 8
    jb .Lcs_param_loop

    inc r11
    cmp r11, rsi
    jb .Lcs_edge

    test r10d, r10d
    jz .Lcs_ok
    inc r9
    cmp r9, [rsp + 8]
    jb .Lcs_iter

.Lcs_ok:
    xor eax, eax
    add rsp, 16
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

.Lcs_bad_cfg:
    mov eax, MAPLE_ERR_BAD_CFG
    add rsp, 16
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

.Lcs_ok_early:
    xor eax, eax
    ret

.Lcs_null_early:
    mov eax, MAPLE_ERR_NULL_PTR
    ret

.Lcs_bad_cfg_early:
    mov eax, MAPLE_ERR_BAD_CFG
    ret


/* ============================================================================
 * 4. int32_t maple_solve_cfg(MapleSolveCtx* ctx);  // rdi
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_solve_cfg)
ENTRY(maple_solve_cfg):
#ifdef _WIN32
    push rdi
    push rsi
    sub rsp, 8
    mov rdi, rcx
    call .Lsysv_solve_cfg
    add rsp, 8
    pop rsi
    pop rdi
    ret
.Lsysv_solve_cfg:
#endif
    test rdi, rdi
    jz .Lcfg_null_early
    cmp dword ptr [rdi + CTX_ABI_VERSION], MAPLE_ABI_VERSION
    jne .Lcfg_bad_abi_early

    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, F_FRAME_SUB

    mov rbx, rdi                    /* ctx */
    mov eax, [rbx + CTX_NUM_BLOCKS]
    mov [rbp + F_NUM_BLOCKS], rax
    mov r14d, [rbx + CTX_NUM_VARS]
    mov [rbp + F_NUM_VARS], r14
    mov ecx, [rbx + CTX_NUM_INSTS]
    mov [rbp + F_NUM_INSTS], rcx

    test rax, rax
    jz .Lcfg_bad_cfg
    test r14, r14
    jz .Lcfg_bad_cfg

    mov r8, [rbx + CTX_BLOCKS]
    test r8, r8
    jz .Lcfg_null
    mov r15, [rbx + CTX_INSTS]
    test rcx, rcx
    jz .Lcfg_insts_ok
    test r15, r15
    jz .Lcfg_null
.Lcfg_insts_ok:
    mov r9, [rbx + CTX_IN_STATES]
    test r9, r9
    jz .Lcfg_null
    mov r10, [rbx + CTX_OUT_STATES]
    test r10, r10
    jz .Lcfg_null
    mov r13, [rbx + CTX_ORIGINS]
    test r13, r13
    jz .Lcfg_null
    mov r11, [rbx + CTX_BLOCK_REACH]
    test r11, r11
    jz .Lcfg_null

    cmp dword ptr [rbx + CTX_NUM_SUMMARIES], 0
    je .Lcfg_sum_ok
    cmp qword ptr [rbx + CTX_SUMMARIES], 0
    je .Lcfg_null
.Lcfg_sum_ok:
    cmp dword ptr [rbx + CTX_NUM_CHARSET_MASKS], 0
    je .Lcfg_masks_ok
    cmp qword ptr [rbx + CTX_CHARSET_MASKS], 0
    je .Lcfg_null
.Lcfg_masks_ok:

    /* Pre-validate all blocks: inst_start + inst_len <= num_insts and valid successors */
    xor edx, edx                    /* b = 0 */
.Lcfg_val_blocks:
    mov rsi, rdx
    shl rsi, 4
    add rsi, r8                     /* &blocks[b] */
    mov edi, [rsi + 0]              /* inst_start */
    mov r12d, [rsi + 4]             /* inst_len */
    add rdi, r12
    cmp rdi, rcx                    /* > num_insts? */
    ja .Lcfg_bad_cfg
    mov edi, [rsi + 8]              /* succ_true */
    cmp edi, MAPLE_NO_BLOCK
    je .Lcfg_val_sf
    cmp rdi, rax
    jae .Lcfg_bad_cfg
.Lcfg_val_sf:
    mov edi, [rsi + 12]             /* succ_false */
    cmp edi, MAPLE_NO_BLOCK
    je .Lcfg_val_next
    cmp rdi, rax
    jae .Lcfg_bad_cfg
.Lcfg_val_next:
    inc rdx
    cmp rdx, rax
    jb .Lcfg_val_blocks

    /* block_stride = num_vars * 32 */
    mov rdx, r14
    shl rdx, 5
    mov [rbp + F_BLOCK_STRIDE], rdx

    /* Zero in_states and out_states (num_blocks * num_vars slots of 32B) */
    mov rcx, rax
    imul rcx, r14
    pxor xmm0, xmm0
    mov rsi, r9
    mov rdi, r10
.Lcfg_zero_states:
    movdqa [rsi], xmm0
    movdqa [rsi + 16], xmm0
    movdqa [rdi], xmm0
    movdqa [rdi + 16], xmm0
    add rsi, 32
    add rdi, 32
    dec rcx
    jnz .Lcfg_zero_states

    /* Zero out_summary.param_typestate_out[0..8] (offsets 320..384) if out_summary != NULL */
    mov rsi, [rbx + CTX_OUT_SUMMARY]
    test rsi, rsi
    jz .Lcfg_zero_reach_init
    movdqu [rsi + 320], xmm0
    movdqu [rsi + 336], xmm0
    movdqu [rsi + 352], xmm0
    movdqu [rsi + 368], xmm0

.Lcfg_zero_reach_init:
    /* Zero block_reach[0..num_blocks], then block_reach[0] = 1 */
    xor edx, edx
.Lcfg_zero_reach:
    mov byte ptr [r11 + rdx], 0
    inc rdx
    cmp rdx, rax
    jb .Lcfg_zero_reach
    mov byte ptr [r11], 1

    /* Zero key_table[0..key_cap] if non-null and key_cap > 0 (40B each) */
    mov rsi, [rbx + CTX_KEY_TABLE]
    test rsi, rsi
    jz .Lcfg_init_origins
    mov ecx, [rbx + CTX_KEY_CAP]
    test rcx, rcx
    jz .Lcfg_init_origins
.Lcfg_zero_keys:
    movdqu [rsi + 0], xmm0
    movdqu [rsi + 16], xmm0
    mov qword ptr [rsi + 32], 0
    add rsi, 40
    dec rcx
    jnz .Lcfg_zero_keys

.Lcfg_init_origins:
    /* Initialize origins[0..num_vars] = MAPLE_NO_ORIGIN */
    xor edx, edx
.Lcfg_fill_origins:
    mov dword ptr [r13 + rdx*4], MAPLE_NO_ORIGIN
    inc rdx
    cmp rdx, r14
    jb .Lcfg_fill_origins

    /* Reset hit_count and iters_run */
    mov dword ptr [rbx + CTX_HIT_COUNT], 0
    mov dword ptr [rbx + CTX_ITERS_RUN], 0

    /* max_iters = ctx.max_iters != 0 ? ctx.max_iters : max(num_blocks * 8, 32) */
    mov ecx, [rbx + CTX_MAX_ITERS]
    test rcx, rcx
    jnz .Lcfg_have_max_iters
    mov rcx, [rbp + F_NUM_BLOCKS]
    shl rcx, 3
    mov rdx, 32
    cmp rcx, rdx
    cmovb rcx, rdx
.Lcfg_have_max_iters:
    mov [rbp + F_MAX_ITERS], rcx
    mov qword ptr [rbp + F_ITERS_RUN], 0
    mov dword ptr [rbp + F_FINAL_PASS], 0

/* ================= Fixed-point outer loop ================= */
.Lcfg_fp_iter:
    mov rax, [rbp + F_ITERS_RUN]
    cmp rax, [rbp + F_MAX_ITERS]
    jae .Lcfg_fp_done

    mov dword ptr [rbp + F_CHANGED], 0
    mov dword ptr [rbp + F_BLOCK_IDX], 0

.Lcfg_block_loop:
    mov eax, [rbp + F_BLOCK_IDX]
    cmp rax, [rbp + F_NUM_BLOCKS]
    jae .Lcfg_pass_end

    mov rcx, [rbx + CTX_BLOCK_REACH]
    cmp byte ptr [rcx + rax], 0
    je .Lcfg_next_block

    /* cur_block_ptr = &blocks[b] */
    mov rdx, rax
    shl rdx, 4
    add rdx, [rbx + CTX_BLOCKS]
    mov [rbp + F_CUR_BLOCK_PTR], rdx

    /* in_b and out_b = base + b * block_stride */
    mov rsi, rax
    imul rsi, [rbp + F_BLOCK_STRIDE]
    mov rdi, [rbx + CTX_IN_STATES]
    add rdi, rsi
    mov r12, [rbx + CTX_OUT_STATES]
    add r12, rsi
    mov [rbp + F_CUR_OUT_B], r12

    /* SSE2 32-byte copy: in_b -> out_b */
    mov rcx, r14
    mov r8, rdi
    mov r9, r12
.Lcfg_copy_state:
    movdqa xmm0, [r8]
    movdqa xmm1, [r8 + 16]
    movdqa [r9], xmm0
    movdqa [r9 + 16], xmm1
    add r8, 32
    add r9, 32
    dec rcx
    jnz .Lcfg_copy_state

    /* Clear arg_slots[0..8] (256B) and set arg_origins[0..8] = MAPLE_NO_ORIGIN */
    pxor xmm0, xmm0
    movdqa [rbp + F_ARG_SLOTS + 0], xmm0
    movdqa [rbp + F_ARG_SLOTS + 16], xmm0
    movdqa [rbp + F_ARG_SLOTS + 32], xmm0
    movdqa [rbp + F_ARG_SLOTS + 48], xmm0
    movdqa [rbp + F_ARG_SLOTS + 64], xmm0
    movdqa [rbp + F_ARG_SLOTS + 80], xmm0
    movdqa [rbp + F_ARG_SLOTS + 96], xmm0
    movdqa [rbp + F_ARG_SLOTS + 112], xmm0
    movdqa [rbp + F_ARG_SLOTS + 128], xmm0
    movdqa [rbp + F_ARG_SLOTS + 144], xmm0
    movdqa [rbp + F_ARG_SLOTS + 160], xmm0
    movdqa [rbp + F_ARG_SLOTS + 176], xmm0
    movdqa [rbp + F_ARG_SLOTS + 192], xmm0
    movdqa [rbp + F_ARG_SLOTS + 208], xmm0
    movdqa [rbp + F_ARG_SLOTS + 224], xmm0
    movdqa [rbp + F_ARG_SLOTS + 240], xmm0
    pcmpeqd xmm1, xmm1
    movdqa [rbp + F_ARG_ORIGINS + 0], xmm1
    movdqa [rbp + F_ARG_ORIGINS + 16], xmm1
    movdqa [rbp + F_ARG_VARS + 0], xmm1
    movdqa [rbp + F_ARG_VARS + 16], xmm1

    /* Default branch_mode = 3 */
    mov dword ptr [rbp + F_BRANCH_MODE], 3

    /* Instruction loop [inst_start .. inst_start + inst_len) */
    mov eax, [rdx + 0]              /* inst_start */
    mov ecx, [rdx + 4]              /* inst_len */
    add ecx, eax                    /* inst_end */
    mov [rbp + F_INST_IDX], eax
    mov [rbp + F_INST_END], ecx

.Lcfg_inst_loop:
    mov eax, [rbp + F_INST_IDX]
    cmp eax, [rbp + F_INST_END]
    jae .Lcfg_after_insts

    /* Load instruction fields:
     * rdx = op, rsi = aux, rdi = dst, r8 = src1, r9 = src2, r10 = imm */
    mov rcx, rax
    shl rcx, 4
    add rcx, r15
    movzx edx, byte ptr [rcx + 0]   /* op */
    movzx esi, byte ptr [rcx + 1]   /* aux */
    movzx edi, word ptr [rcx + 2]   /* dst */
    movzx r8d, word ptr [rcx + 4]   /* src1 */
    movzx r9d, word ptr [rcx + 6]   /* src2 */
    mov r10, [rcx + 8]              /* imm */

    cmp edx, 0
    je .Lcfg_inst_next              /* OP_NOP */
    cmp edx, 1
    je .Lop_source
    cmp edx, 2
    je .Lop_copy
    cmp edx, 3
    je .Lop_merge
    cmp edx, 4
    je .Lop_sanitize
    cmp edx, 5
    je .Lop_kill
    cmp edx, 6
    je .Lop_const_binop
    cmp edx, 7
    je .Lop_branch_const
    cmp edx, 8
    je .Lop_guard_sanitize
    cmp edx, 9
    je .Lop_store_key
    cmp edx, 10
    je .Lop_load_key
    cmp edx, 11
    je .Lop_sink
    cmp edx, 12
    je .Lop_call_summary
    cmp edx, 13
    je .Lop_arg
    cmp edx, 14
    je .Lop_return
    cmp edx, 15
    je .Lop_store_field_summary
    cmp edx, 16
    je .Lop_charset_intersect
    cmp edx, 17
    je .Lop_charset_guard
    cmp edx, 18
    je .Lop_charset_sink
    cmp edx, 19
    je .Lop_typestate
    cmp edx, 20
    je .Lop_int_check
    jmp .Lcfg_bad_cfg

/* --- OP_SOURCE (1) --- */
.Lop_source:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    mov rcx, rdi
    shl rcx, 5
    or [r12 + rcx], r10
    mov r11, 0x0300000000000000
    mov [r12 + rcx + 8], r11
    test r10, 0x7FFFFFFF            /* ALL_SOURCE_BITS | ALL_INJECTION_HAZ */
    jz .Lsrc_orig
    pcmpeqd xmm0, xmm0              /* CHARSET_ALL */
    movdqa [r12 + rcx + 16], xmm0
.Lsrc_orig:
    cmp dword ptr [r13 + rdi*4], MAPLE_NO_ORIGIN
    jne .Lcfg_inst_next
    mov [r13 + rdi*4], eax
    jmp .Lcfg_inst_next

/* --- OP_COPY (2) --- */
.Lop_copy:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rcx, r8
    shl rcx, 5
    movdqa xmm0, [r12 + rcx]
    movdqa xmm1, [r12 + rcx + 16]
    mov rdx, rdi
    shl rdx, 5
    movdqa [r12 + rdx], xmm0
    movdqa [r12 + rdx + 16], xmm1
    mov ecx, [r13 + r8*4]
    mov [r13 + rdi*4], ecx
    jmp .Lcfg_inst_next

/* --- OP_MERGE (3) --- */
.Lop_merge:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r8, r14
    jae .Lcfg_bad_cfg
    cmp r9, r14
    jae .Lcfg_bad_cfg
    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]            /* t1 */
    movdqa xmm0, [r12 + rcx + 16]   /* s1.charset */
    mov rdx, r9
    shl rdx, 5
    mov r11, [r12 + rdx]            /* t2 */
    por xmm0, [r12 + rdx + 16]      /* s1.charset | s2.charset */
    mov ecx, [r13 + r8*4]           /* o1 */
    mov edx, [r13 + r9*4]           /* o2 */
    or r11, rax
    mov rsi, rdi
    shl rsi, 5
    mov [r12 + rsi], r11
    mov r11, 0x0300000000000000
    mov [r12 + rsi + 8], r11
    movdqa [r12 + rsi + 16], xmm0
    test rax, rax
    cmovz ecx, edx
    mov [r13 + rdi*4], ecx
    jmp .Lcfg_inst_next

/* --- OP_SANITIZE (4) --- */
.Lop_sanitize:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]
    movdqa xmm0, [r12 + rcx + 16]   /* s1.charset */
    mov edx, [r13 + r8*4]
    not r10
    and rax, r10
    test rax, 0x7FFF0000            /* (taint & ALL_INJECTION_HAZ) == 0? */
    jnz .Lsan_keep_cs
    pxor xmm0, xmm0
.Lsan_keep_cs:
    mov rcx, rdi
    shl rcx, 5
    mov [r12 + rcx], rax
    mov r11, 0x0300000000000000
    mov [r12 + rcx + 8], r11
    movdqa [r12 + rcx + 16], xmm0
    mov r11d, MAPLE_NO_ORIGIN
    test rax, rax
    cmovz edx, r11d
    mov [r13 + rdi*4], edx
    jmp .Lcfg_inst_next

/* --- OP_KILL (5) --- */
.Lop_kill:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    mov rcx, rdi
    shl rcx, 5
    mov qword ptr [r12 + rcx], 0
    mov [r12 + rcx + 8], r10
    pxor xmm0, xmm0
    movdqa [r12 + rcx + 16], xmm0
    mov dword ptr [r13 + rdi*4], MAPLE_NO_ORIGIN
    jmp .Lcfg_inst_next

/* --- OP_CONST_BINOP (6) --- */
.Lop_const_binop:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r8, r14
    jae .Lcfg_bad_cfg
    cmp r9, r14
    jae .Lcfg_bad_cfg

    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]            /* s1.taint */
    mov r10, [r12 + rcx + 8]        /* s1.val */
    movdqa xmm0, [r12 + rcx + 16]   /* s1.charset */
    mov rdx, r9
    shl rdx, 5
    mov r11, [r12 + rdx]            /* s2.taint */
    mov rcx, [r12 + rdx + 8]        /* s2.val */
    por xmm0, [r12 + rdx + 16]      /* s1.charset | s2.charset */

    mov r8d, [r13 + r8*4]           /* o1 */
    mov r9d, [r13 + r9*4]           /* o2 */

    /* dst.taint = s1.taint | s2.taint; origins[dst] = s1.taint != 0 ? o1 : o2 */
    or r11, rax
    mov rdx, rdi
    shl rdx, 5                      /* dst byte offset in r12 */
    mov [r12 + rdx], r11
    movdqa [r12 + rdx + 16], xmm0
    test rax, rax
    cmovz r8d, r9d
    mov [r13 + rdi*4], r8d

    /* Check tags */
    mov r8, r10
    shr r8, 56                      /* tag1 */
    mov r9, rcx
    shr r9, 56                      /* tag2 */
    cmp r8, CONST_INT
    jne .Lbinop_check_str
    cmp r9, CONST_INT
    jne .Lbinop_top

    /* Sign-extend 56-bit a (rax) and b (rcx); keep dst offset in rdi */
    mov rdi, rdx
    mov rax, r10
    shl rax, 8
    sar rax, 8
    shl rcx, 8
    sar rcx, 8

    cmp esi, 0
    je .Lbin_add
    cmp esi, 1
    je .Lbin_sub
    cmp esi, 2
    je .Lbin_mul
    cmp esi, 3
    je .Lbin_div
    cmp esi, 4
    je .Lbin_mod
    cmp esi, 5
    je .Lbin_eq
    cmp esi, 6
    je .Lbin_ne
    cmp esi, 7
    je .Lbin_lt
    cmp esi, 8
    je .Lbin_le
    cmp esi, 9
    je .Lbin_gt
    cmp esi, 10
    je .Lbin_ge
    cmp esi, 11
    je .Lbin_and
    cmp esi, 12
    je .Lbin_or
    cmp esi, 13
    je .Lbin_xor
    jmp .Lbinop_top_rdi

.Lbin_add:
    add rax, rcx
    jmp .Lbinop_pack_int
.Lbin_sub:
    sub rax, rcx
    jmp .Lbinop_pack_int
.Lbin_mul:
    imul rax, rcx
    jmp .Lbinop_pack_int
.Lbin_div:
    test rcx, rcx
    jz .Lbinop_top_rdi
    cqo
    idiv rcx
    jmp .Lbinop_pack_int
.Lbin_mod:
    test rcx, rcx
    jz .Lbinop_top_rdi
    cqo
    idiv rcx
    mov rax, rdx
    jmp .Lbinop_pack_int
.Lbin_eq:
    cmp rax, rcx
    sete al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_ne:
    cmp rax, rcx
    setne al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_lt:
    cmp rax, rcx
    setl al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_le:
    cmp rax, rcx
    setle al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_gt:
    cmp rax, rcx
    setg al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_ge:
    cmp rax, rcx
    setge al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_and:
    and rax, rcx
    jmp .Lbinop_pack_int
.Lbin_or:
    or rax, rcx
    jmp .Lbinop_pack_int
.Lbin_xor:
    xor rax, rcx
    jmp .Lbinop_pack_int

.Lbinop_check_str:
    mov rdi, rdx
    cmp r8, CONST_STR
    jne .Lbinop_top_rdi
    cmp r9, CONST_STR
    jne .Lbinop_top_rdi
    shl r10, 8
    shr r10, 8
    shl rcx, 8
    shr rcx, 8
    cmp esi, 5
    je .Lbin_str_eq
    cmp esi, 6
    jne .Lbinop_top_rdi
    cmp r10, rcx
    setne al
    movzx eax, al
    jmp .Lbinop_pack_int
.Lbin_str_eq:
    cmp r10, rcx
    sete al
    movzx eax, al

.Lbinop_pack_int:
    shl rax, 8
    shr rax, 8
    mov rcx, 0x0100000000000000
    or rax, rcx
    mov [r12 + rdi + 8], rax
    jmp .Lcfg_inst_next

.Lbinop_top:
    mov rdi, rdx
.Lbinop_top_rdi:
    mov rax, 0x0300000000000000
    mov [r12 + rdi + 8], rax
    jmp .Lcfg_inst_next

/* --- OP_BRANCH_CONST (7) --- */
.Lop_branch_const:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx + 8]
    mov rdx, rax
    shr rdx, 56
    cmp rdx, CONST_INT
    jne .Lbranch_both
    shl rax, 8
    sar rax, 8
    test rax, rax
    jnz .Lbranch_true_only
    mov dword ptr [rbp + F_BRANCH_MODE], 2
    jmp .Lcfg_inst_next
.Lbranch_true_only:
    mov dword ptr [rbp + F_BRANCH_MODE], 1
    jmp .Lcfg_inst_next
.Lbranch_both:
    mov dword ptr [rbp + F_BRANCH_MODE], 3
    jmp .Lcfg_inst_next

/* --- OP_GUARD_SANITIZE (8) --- */
.Lop_guard_sanitize:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]
    not r10
    and rax, r10
    mov [r12 + rcx], rax
    test rax, 0x7FFF0000            /* (taint & ALL_INJECTION_HAZ) == 0? */
    jnz .Lcfg_inst_next
    pxor xmm0, xmm0
    movdqa [r12 + rcx + 16], xmm0
    jmp .Lcfg_inst_next

/* --- OP_STORE_KEY (9): obj=dst(rdi), key_var=src1(r8), val_var=src2(r9), aux=esi, imm=r10 --- */
.Lop_store_key:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r9, r14
    jae .Lcfg_bad_cfg
    mov rcx, r9
    shl rcx, 5
    mov r9, [r12 + rcx]             /* val_taint */
    movdqa xmm0, [r12 + rcx + 16]   /* val_cs */

    /* Always mark out[obj].val = CONST_TOP_VAL */
    mov rax, rdi
    shl rax, 5
    mov rcx, 0x0300000000000000
    mov [r12 + rax + 8], rcx

    /* Determine key_hash -> r10 */
    cmp esi, 1
    je .Lsk_probe
    test esi, esi
    jnz .Lsk_fallback
    cmp r8, r14
    jae .Lsk_fallback
    mov rcx, r8
    shl rcx, 5
    mov r10, [r12 + rcx + 8]
    mov rdx, r10
    shr rdx, 56
    cmp rdx, CONST_STR
    je .Lsk_dyn_key
    cmp rdx, CONST_INT
    jne .Lsk_fallback
.Lsk_dyn_key:
    shl r10, 8
    shr r10, 8

.Lsk_probe:
    mov rsi, [rbx + CTX_KEY_TABLE]
    test rsi, rsi
    jz .Lsk_fallback
    mov r11d, [rbx + CTX_KEY_CAP]
    test r11, r11
    jz .Lsk_fallback

    /* start = (obj ^ key_hash) % key_cap */
    mov rax, rdi
    xor rax, r10
    xor edx, edx
    div r11                         /* rdx = idx */
    xor ecx, ecx                    /* step = 0 */

.Lsk_probe_loop:
    lea r8, [rdx + rdx*4]           /* idx * 5 */
    shl r8, 3                       /* idx * 40 */
    add r8, rsi                     /* &key_table[idx] (40B) */
    cmp dword ptr [r8 + 4], 0       /* occupied == 0? */
    je .Lsk_write_new
    cmp [r8 + 0], edi               /* obj_id == obj? */
    jne .Lsk_probe_next
    cmp [r8 + 8], r10               /* key_hash == h? */
    je .Lsk_join_existing

.Lsk_probe_next:
    inc rdx
    xor eax, eax
    cmp rdx, r11
    cmovae rdx, rax
    inc rcx
    cmp rcx, r11
    jb .Lsk_probe_loop
    jmp .Lsk_fallback

.Lsk_write_new:
    mov [r8 + 0], edi
    mov dword ptr [r8 + 4], 1
    mov [r8 + 8], r10
    mov [r8 + 16], r9
    movdqu [r8 + 24], xmm0
    pxor xmm1, xmm1
    pcmpeqb xmm1, xmm0
    pmovmskb eax, xmm1
    xor eax, 0xFFFF                 /* non-zero iff val_cs != EMPTY */
    or rax, r9
    jz .Lcfg_inst_next
    mov dword ptr [rbp + F_CHANGED], 1
    jmp .Lcfg_inst_next

.Lsk_join_existing:
    mov rax, [r8 + 16]              /* old_taint */
    mov rcx, rax
    or rcx, r9                      /* new_taint */
    xor rax, rcx                    /* taint_diff */
    movdqu xmm1, [r8 + 24]          /* old_cs */
    movdqa xmm2, xmm1
    por xmm2, xmm0                  /* new_cs */
    movdqa xmm3, xmm2
    pcmpeqb xmm3, xmm1
    pmovmskb edx, xmm3
    xor edx, 0xFFFF                 /* cs_diff */
    or rax, rdx
    jz .Lcfg_inst_next
    mov [r8 + 16], rcx
    movdqu [r8 + 24], xmm2
    mov dword ptr [rbp + F_CHANGED], 1
    jmp .Lcfg_inst_next

.Lsk_fallback:
    mov rax, rdi
    shl rax, 5
    or [r12 + rax], r9
    movdqa xmm1, [r12 + rax + 16]
    por xmm1, xmm0
    movdqa [r12 + rax + 16], xmm1
    jmp .Lcfg_inst_next

/* --- OP_LOAD_KEY (10): dst=rdi, obj=src1(r8), key_var=src2(r9), aux=esi, imm=r10 --- */
.Lop_load_key:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rax, rdi
    shl rax, 5
    mov rcx, 0x0300000000000000
    mov [r12 + rax + 8], rcx        /* out[dst].val = CONST_TOP_VAL */

    cmp esi, 1
    je .Llk_probe
    test esi, esi
    jnz .Llk_fallback
    cmp r9, r14
    jae .Llk_fallback
    mov rcx, r9
    shl rcx, 5
    mov r10, [r12 + rcx + 8]
    mov rdx, r10
    shr rdx, 56
    cmp rdx, CONST_STR
    je .Llk_dyn_key
    cmp rdx, CONST_INT
    jne .Llk_fallback
.Llk_dyn_key:
    shl r10, 8
    shr r10, 8

.Llk_probe:
    mov rsi, [rbx + CTX_KEY_TABLE]
    test rsi, rsi
    jz .Llk_fallback
    mov r11d, [rbx + CTX_KEY_CAP]
    test r11, r11
    jz .Llk_fallback

    mov rax, r8
    xor rax, r10
    xor edx, edx
    div r11                         /* rdx = idx */
    xor ecx, ecx                    /* step = 0 */

.Llk_probe_loop:
    lea r9, [rdx + rdx*4]           /* idx * 5 */
    shl r9, 3                       /* idx * 40 */
    add r9, rsi
    cmp dword ptr [r9 + 4], 0       /* occupied == 0? */
    je .Llk_fallback
    cmp [r9 + 0], r8d               /* obj_id == obj? */
    jne .Llk_probe_next
    cmp [r9 + 8], r10               /* key_hash == h? */
    jne .Llk_probe_next
    mov rax, [r9 + 16]              /* entry.taint */
    movdqu xmm0, [r9 + 24]          /* entry.charset */
    jmp .Llk_finish

.Llk_probe_next:
    inc rdx
    xor eax, eax
    cmp rdx, r11
    cmovae rdx, rax
    inc rcx
    cmp rcx, r11
    jb .Llk_probe_loop

.Llk_fallback:
    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]
    movdqa xmm0, [r12 + rcx + 16]

.Llk_finish:
    mov rcx, rdi
    shl rcx, 5
    mov [r12 + rcx], rax
    movdqa [r12 + rcx + 16], xmm0
    mov edx, MAPLE_NO_ORIGIN
    test rax, rax
    jz .Llk_store_orig
    mov edx, [r13 + r8*4]           /* origins[obj] */
    cmp edx, MAPLE_NO_ORIGIN
    jne .Llk_store_orig
    mov edx, [rbp + F_INST_IDX]
.Llk_store_orig:
    mov [r13 + rdi*4], edx          /* origins[dst] */
    jmp .Lcfg_inst_next

/* --- OP_SINK (11): rule_id=dst(rdi), var=src1(r8), sink_mask=imm(r10) --- */
.Lop_sink:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next

    mov rcx, r8
    shl rcx, 5
    mov r9, [r12 + rcx]             /* cur_taint */
    movdqa xmm0, [r12 + rcx + 16]   /* cur_charset */
    mov r11, r9
    and r11, r10                    /* hit_bits */
    test r11, r11
    jz .Lcfg_inst_next

    /* Update out_summary if non-null */
    mov rsi, [rbx + CTX_OUT_SUMMARY]
    test rsi, rsi
    jz .Lsink_emit_hit
    mov rdx, r9
    shr rdx, 56                     /* pbits */
    test rdx, rdx
    jz .Lsink_emit_hit
    xor ecx, ecx                    /* p = 0 */
.Lsink_sum_loop:
    bt rdx, rcx
    jnc .Lsink_sum_next
    or [rsi + 64 + rcx*8], r11
    cmp dword ptr [rsi + 128 + rcx*4], 0
    jne .Lsink_sum_next
    mov [rsi + 128 + rcx*4], edi    /* rule_id = dst */
.Lsink_sum_next:
    inc rcx
    cmp rcx, 8
    jb .Lsink_sum_loop

.Lsink_emit_hit:
    mov rsi, [rbx + CTX_HITS]
    test rsi, rsi
    jz .Lcfg_inst_next
    mov ecx, [rbx + CTX_HIT_COUNT]
    cmp ecx, [rbx + CTX_HIT_CAP]
    jae .Lcfg_hit_cap

    lea rdx, [rcx + rcx*2]          /* hit_count * 3 */
    shl rdx, 4                      /* hit_count * 48 */
    add rdx, rsi                    /* &hits[hit_count] (48B) */
    mov [rdx + 0], edi              /* rule_id */
    mov [rdx + 4], eax              /* inst_idx */
    mov [rdx + 8], r8d              /* var_id */
    mov esi, [r13 + r8*4]           /* origin_inst */
    mov [rdx + 12], esi
    mov [rdx + 16], r9              /* taint_mask */
    mov [rdx + 24], r10             /* sink_mask */
    movdqu [rdx + 32], xmm0         /* charset_lo, charset_hi */
    inc ecx
    mov [rbx + CTX_HIT_COUNT], ecx
    jmp .Lcfg_inst_next

/* --- OP_ARG (13): slot=aux(esi), var=src1(r8) --- */
.Lop_arg:
    cmp esi, 8
    jae .Lcfg_inst_next
    cmp r8, r14
    jae .Lcfg_inst_next
    mov rcx, r8
    shl rcx, 5
    movdqa xmm0, [r12 + rcx]
    movdqa xmm1, [r12 + rcx + 16]
    mov rdx, rsi
    shl rdx, 5
    movdqa [rbp + F_ARG_SLOTS + rdx], xmm0
    movdqa [rbp + F_ARG_SLOTS + rdx + 16], xmm1
    mov ecx, [r13 + r8*4]
    mov [rbp + F_ARG_ORIGINS + rsi*4], ecx
    mov [rbp + F_ARG_VARS + rsi*4], r8d
    jmp .Lcfg_inst_next

/* --- OP_CALL_SUMMARY (12): dst=rdi, src1=r8, imm=r10, inst_idx=eax --- */
.Lop_call_summary:
    mov r9, [rbx + CTX_SUMMARIES]
    test r9, r9
    jz .Lcall_unresolved
    mov ecx, r10d                   /* sid = imm as u32 */
    cmp ecx, [rbx + CTX_NUM_SUMMARIES]
    jae .Lcall_unresolved

    /* rsi = &summaries[sid] (384B = 3*128) */
    lea rsi, [rcx + rcx*2]
    shl rsi, 7
    add rsi, r9

    /* Final-pass sink checks for p in 0..8 */
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcall_ret_flow

    xor r9d, r9d                    /* p = 0 */
.Lcall_sink_loop:
    mov rcx, r9
    shl rcx, 5
    mov r10, [rbp + F_ARG_SLOTS + rcx]      /* arg_slots[p].taint */
    movdqa xmm0, [rbp + F_ARG_SLOTS + rcx + 16] /* arg_slots[p].charset */
    mov r11, [rsi + 64 + r9*8]      /* s.param_to_sink[p] */
    mov rdx, r10
    and rdx, r11                    /* hit_bits */
    test rdx, rdx
    jz .Lcall_sink_next

    /* Update out_summary.param_to_sink[q] */
    push rdi
    push r8
    mov rdi, [rbx + CTX_OUT_SUMMARY]
    test rdi, rdi
    jz .Lcall_emit_hit
    mov r8, r10
    shr r8, 56                      /* pbits */
    test r8, r8
    jz .Lcall_emit_hit
    xor ecx, ecx                    /* q = 0 */
.Lcall_sum_q:
    bt r8, rcx
    jnc .Lcall_sum_q_next
    or [rdi + 64 + rcx*8], rdx
    cmp dword ptr [rdi + 128 + rcx*4], 0
    jne .Lcall_sum_q_next
    mov eax, [rsi + 128 + r9*4]     /* s.sink_rule_id[p] */
    mov [rdi + 128 + rcx*4], eax
.Lcall_sum_q_next:
    inc rcx
    cmp rcx, 8
    jb .Lcall_sum_q

.Lcall_emit_hit:
    pop r8
    pop rdi
    mov rdx, [rbx + CTX_HITS]
    test rdx, rdx
    jz .Lcall_sink_next
    mov ecx, [rbx + CTX_HIT_COUNT]
    cmp ecx, [rbx + CTX_HIT_CAP]
    jae .Lcfg_hit_cap

    lea rcx, [rcx + rcx*2]          /* hit_count * 3 */
    shl rcx, 4                      /* hit_count * 48 */
    add rdx, rcx                    /* &hits[hit_count] (48B) */
    mov eax, [rsi + 128 + r9*4]     /* rule_id */
    mov [rdx + 0], eax
    mov eax, [rbp + F_INST_IDX]
    mov [rdx + 4], eax              /* inst_idx */
    mov [rdx + 8], r9d              /* var_id = p */
    mov eax, [rbp + F_ARG_ORIGINS + r9*4]
    mov [rdx + 12], eax             /* origin_inst */
    mov [rdx + 16], r10             /* taint_mask */
    mov [rdx + 24], r11             /* sink_mask */
    movdqu [rdx + 32], xmm0         /* charset_lo, charset_hi */
    inc dword ptr [rbx + CTX_HIT_COUNT]

.Lcall_sink_next:
    inc r9
    cmp r9, 8
    jb .Lcall_sink_loop

.Lcall_ret_flow:
    mov r9, [rsi + 160]             /* ret_taint = s.ret_sources */
    mov r10d, MAPLE_NO_ORIGIN
    pxor xmm0, xmm0                 /* ret_charset = CHARSET_EMPTY */
    test r9, r9
    jz .Lcall_ret_init_done
    mov r10d, [rbp + F_INST_IDX]    /* ret_orig */
    pcmpeqd xmm0, xmm0              /* ret_charset = CHARSET_ALL */
.Lcall_ret_init_done:

    xor ecx, ecx                    /* p = 0 */
.Lcall_ret_loop:
    mov rdx, rcx
    shl rdx, 5
    mov r11, [rbp + F_ARG_SLOTS + rdx] /* at */
    mov rax, [rsi + rcx*8]          /* s.param_to_ret[p] */
    and rax, r11                    /* contrib */
    test rax, rax
    jz .Lcall_ret_next
    rol r11, 8
    and r11d, 0x00FFFFFF            /* preserve PARAM_TAG_MASK | ALL_SOURCE_BITS */
    ror r11, 8
    or rax, r11
    or r9, rax
    cmp r10d, MAPLE_NO_ORIGIN
    jne .Lcall_ret_cs
    mov r10d, [rbp + F_ARG_ORIGINS + rcx*4]
.Lcall_ret_cs:
    movdqa xmm1, [rbp + F_ARG_SLOTS + rdx + 16] /* arg[p].charset */
    mov rax, rcx
    shl rax, 4
    movdqa xmm2, [rsi + 192 + rax]  /* mask = s.param_charset_out[p] */
    pxor xmm3, xmm3
    pcmpeqb xmm3, xmm2
    pmovmskb eax, xmm3
    cmp eax, 0xFFFF
    je .Lcall_ret_cs_or
    pand xmm1, xmm2
.Lcall_ret_cs_or:
    por xmm0, xmm1
.Lcall_ret_next:
    inc rcx
    cmp rcx, 8
    jb .Lcall_ret_loop

    /* Store return value if dst < num_vars */
    cmp rdi, r14
    jae .Lcall_receiver
    mov rcx, rdi
    shl rcx, 5
    mov [r12 + rcx], r9
    mov rax, 0x0300000000000000
    mov [r12 + rcx + 8], rax
    movdqa [r12 + rcx + 16], xmm0
    mov [r13 + rdi*4], r10d

.Lcall_receiver:
    mov r9, [rsi + 176]             /* s.param_to_receiver */
    test r9, r9
    jz .Lcall_param_typestate
    cmp r8, r14
    jae .Lcall_param_typestate
    mov rdx, r8
    shl rdx, 5
    mov r10, [r12 + rdx]
    xor ecx, ecx                    /* p = 0..8 */
.Lcall_recv_loop:
    mov rax, rcx
    shl rax, 5
    mov r11, [rbp + F_ARG_SLOTS + rax] /* slot.taint */
    mov rax, r11
    and rax, r9                     /* rcontrib = slot.taint & s.param_to_receiver */
    test rax, rax
    jz .Lcall_recv_next
    rol r11, 8
    and r11d, 0x00FFFFFF            /* preserve PARAM_TAG_MASK | ALL_SOURCE_BITS */
    ror r11, 8
    or rax, r11
    or r10, rax
.Lcall_recv_next:
    inc rcx
    cmp rcx, 8
    jb .Lcall_recv_loop
    mov [r12 + rdx], r10

.Lcall_param_typestate:
    xor ecx, ecx                    /* p = 0 */
.Lcall_ts_loop:
    mov r8d, [rbp + F_ARG_VARS + rcx*4] /* arg_var = pending_args[p] */
    cmp r8, r14
    jae .Lcall_ts_next
    mov r9, [rsi + 320 + rcx*8]     /* ts_out = s.param_typestate_out[p] */
    test r9, r9
    jz .Lcall_ts_next

    mov rdx, r8
    shl rdx, 5
    mov r10, [r12 + rdx]
    or r10, r9
    mov [r12 + rdx], r10

    /* Record origin if unset */
    cmp dword ptr [r13 + r8*4], MAPLE_NO_ORIGIN
    jne .Lcall_ts_summary
    mov eax, [rbp + F_INST_IDX]
    mov [r13 + r8*4], eax

.Lcall_ts_summary:
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcall_ts_next
    mov rdi, [rbx + CTX_OUT_SUMMARY]
    test rdi, rdi
    jz .Lcall_ts_next
    mov rax, 0x000FFDF000000000     /* ALL_TYPESTATE_BITS & ~TS_FREED */
    and r9, rax                     /* ts_bits (TS_FREED computed by exit-block MUST-free pass) */
    jz .Lcall_ts_next
    shr r10, 56                     /* caller ptags = out[arg_var].taint >> 56 */
    test r10, r10
    jz .Lcall_ts_next
    xor r11d, r11d                  /* cp = 0 */
.Lcall_ts_cp_loop:
    bt r10, r11
    jnc .Lcall_ts_cp_next
    or [rdi + 320 + r11*8], r9
.Lcall_ts_cp_next:
    inc r11
    cmp r11, 8
    jb .Lcall_ts_cp_loop

.Lcall_ts_next:
    inc rcx
    cmp rcx, 8
    jb .Lcall_ts_loop
    jmp .Lcall_clear_args

.Lcall_unresolved:
    /* Unresolved external call: mark out[dst].val = CONST_TOP_VAL (leave taint/charset/origin intact) */
    cmp rdi, r14
    jae .Lcall_clear_args
    mov rcx, rdi
    shl rcx, 5
    mov rax, 0x0300000000000000     /* CONST_TOP_VAL */
    mov [r12 + rcx + 8], rax

.Lcall_clear_args:
    pxor xmm0, xmm0
    movdqa [rbp + F_ARG_SLOTS + 0], xmm0
    movdqa [rbp + F_ARG_SLOTS + 16], xmm0
    movdqa [rbp + F_ARG_SLOTS + 32], xmm0
    movdqa [rbp + F_ARG_SLOTS + 48], xmm0
    movdqa [rbp + F_ARG_SLOTS + 64], xmm0
    movdqa [rbp + F_ARG_SLOTS + 80], xmm0
    movdqa [rbp + F_ARG_SLOTS + 96], xmm0
    movdqa [rbp + F_ARG_SLOTS + 112], xmm0
    movdqa [rbp + F_ARG_SLOTS + 128], xmm0
    movdqa [rbp + F_ARG_SLOTS + 144], xmm0
    movdqa [rbp + F_ARG_SLOTS + 160], xmm0
    movdqa [rbp + F_ARG_SLOTS + 176], xmm0
    movdqa [rbp + F_ARG_SLOTS + 192], xmm0
    movdqa [rbp + F_ARG_SLOTS + 208], xmm0
    movdqa [rbp + F_ARG_SLOTS + 224], xmm0
    movdqa [rbp + F_ARG_SLOTS + 240], xmm0
    pcmpeqd xmm1, xmm1
    movdqa [rbp + F_ARG_ORIGINS + 0], xmm1
    movdqa [rbp + F_ARG_ORIGINS + 16], xmm1
    movdqa [rbp + F_ARG_VARS + 0], xmm1
    movdqa [rbp + F_ARG_VARS + 16], xmm1
    jmp .Lcfg_inst_next

/* --- OP_RETURN (14): var=src1(r8) --- */
.Lop_return:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next
    mov rsi, [rbx + CTX_OUT_SUMMARY]
    test rsi, rsi
    jz .Lcfg_inst_next

    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]            /* t */
    movdqa xmm0, [r12 + rcx + 16]   /* cs = out[src1].charset */
    mov rdx, rax
    shl rdx, 8
    shr rdx, 8                      /* payload = t & !PARAM_TAG_MASK */
    mov rcx, rax
    shr rax, 56                     /* pbits */
    test rax, rax
    jz .Lret_write_sources
    test ecx, 0xFFFF                /* (t & ALL_SOURCE_BITS) != 0 */
    jz .Lret_param_bits
.Lret_write_sources:
    or [rsi + 160], rdx
    test rax, rax
    jz .Lcfg_inst_next

.Lret_param_bits:
    xor ecx, ecx
.Lret_param_loop:
    bt rax, rcx
    jnc .Lret_param_next
    or [rsi + rcx*8], rdx
    mov r11, rcx
    shl r11, 4
    movdqa xmm1, [rsi + 192 + r11]
    por xmm1, xmm0
    movdqa [rsi + 192 + r11], xmm1
.Lret_param_next:
    inc rcx
    cmp rcx, 8
    jb .Lret_param_loop
    jmp .Lcfg_inst_next

/* --- OP_STORE_FIELD_SUMMARY (15): val_var=src2(r9) --- */
.Lop_store_field_summary:
    cmp r9, r14
    jae .Lcfg_bad_cfg
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next
    mov rsi, [rbx + CTX_OUT_SUMMARY]
    test rsi, rsi
    jz .Lcfg_inst_next

    mov rcx, r9
    shl rcx, 5
    mov rax, [r12 + rcx]
    shl rax, 8
    shr rax, 8
    or [rsi + 176], rax
    jmp .Lcfg_inst_next

/* --- OP_CHARSET_INTERSECT (16): dst=rdi, src1=r8, imm=r10 --- */
.Lop_charset_intersect:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rsi, [rbx + CTX_CHARSET_MASKS]
    test rsi, rsi
    jz .Lcfg_bad_cfg
    mov r11d, [rbx + CTX_NUM_CHARSET_MASKS]
    cmp r10, r11
    jae .Lcfg_bad_cfg

    mov rcx, r8
    shl rcx, 5
    mov rax, [r12 + rcx]            /* taint */
    movdqa xmm0, [r12 + rcx + 16]   /* src1.charset */
    mov edx, [r13 + r8*4]           /* origins[src1] */
    shl r10, 4
    pand xmm0, [rsi + r10]          /* src1.charset & charset_masks[imm] */
    pxor xmm2, xmm2
    pcmpeqb xmm2, xmm0
    pmovmskb ecx, xmm2
    cmp ecx, 0xFFFF
    jne .Lci_store
    mov rcx, 0x7FFF0000
    not rcx
    and rax, rcx                    /* clear ALL_INJECTION_HAZ */
.Lci_store:
    mov rcx, rdi
    shl rcx, 5
    mov [r12 + rcx], rax
    mov r11, 0x0300000000000000
    mov [r12 + rcx + 8], r11
    movdqa [r12 + rcx + 16], xmm0
    mov r11d, MAPLE_NO_ORIGIN
    test rax, rax
    cmovz edx, r11d
    mov [r13 + rdi*4], edx
    jmp .Lcfg_inst_next

/* --- OP_CHARSET_GUARD (17): aux=esi, dst=rdi, src1=r8, imm=r10 --- */
.Lop_charset_guard:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rcx, [rbx + CTX_CHARSET_MASKS]
    test rcx, rcx
    jz .Lcfg_bad_cfg
    mov r11d, [rbx + CTX_NUM_CHARSET_MASKS]
    cmp r10, r11
    jae .Lcfg_bad_cfg

    shl r10, 4
    movdqa xmm1, [rcx + r10]        /* mask */

    mov rdx, r8
    shl rdx, 5
    movdqa xmm0, [r12 + rdx + 16]
    pand xmm0, xmm1
    movdqa [r12 + rdx + 16], xmm0
    pxor xmm2, xmm2
    pcmpeqb xmm2, xmm0
    pmovmskb eax, xmm2
    cmp eax, 0xFFFF
    jne .Lcg_check_parent
    mov rcx, 0x7FFF0000
    not rcx
    and [r12 + rdx], rcx

.Lcg_check_parent:
    cmp esi, 1
    jne .Lcfg_inst_next
    cmp rdi, r14
    jae .Lcfg_inst_next
    mov rdx, rdi
    shl rdx, 5
    movdqa xmm0, [r12 + rdx + 16]
    pand xmm0, xmm1
    movdqa [r12 + rdx + 16], xmm0
    pxor xmm2, xmm2
    pcmpeqb xmm2, xmm0
    pmovmskb eax, xmm2
    cmp eax, 0xFFFF
    jne .Lcfg_inst_next
    mov rcx, 0x7FFF0000
    not rcx
    and [r12 + rdx], rcx
    jmp .Lcfg_inst_next

/* --- OP_CHARSET_SINK (18): rule_id=rdi, var=r8, imm=r10, inst_idx=eax --- */
.Lop_charset_sink:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    mov rcx, [rbx + CTX_CHARSET_MASKS]
    test rcx, rcx
    jz .Lcfg_bad_cfg
    mov r11d, [rbx + CTX_NUM_CHARSET_MASKS]
    cmp r10, r11
    jae .Lcfg_bad_cfg
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next

    mov rdx, r8
    shl rdx, 5
    movdqa xmm0, [r12 + rdx + 16]   /* out[src1].charset */
    shl r10, 4
    pand xmm0, [rcx + r10]          /* overlap */
    movq r10, xmm0                  /* overlap.lo */
    pshufd xmm1, xmm0, 0xEE
    movq r11, xmm1                  /* overlap.hi */
    mov rsi, r10
    or rsi, r11
    jz .Lcfg_inst_next

    mov r9, [r12 + rdx]             /* cur_taint */

    /* Update out_summary.param_to_sink[p] if non-null */
    mov rsi, [rbx + CTX_OUT_SUMMARY]
    test rsi, rsi
    jz .Lcsink_emit_hit
    mov rdx, r9
    shr rdx, 56                     /* pbits */
    test rdx, rdx
    jz .Lcsink_emit_hit
    push r10
    mov r10, r9
    and r10, 0x7FFF0000
    mov rcx, 0x7FFF0000
    test r10, r10
    cmovz r10, rcx                  /* haz != 0 ? haz : ALL_INJECTION_HAZ */
    xor ecx, ecx                    /* p = 0 */
.Lcsink_sum_loop:
    bt rdx, rcx
    jnc .Lcsink_sum_next
    or [rsi + 64 + rcx*8], r10
    cmp dword ptr [rsi + 128 + rcx*4], 0
    jne .Lcsink_sum_next
    mov [rsi + 128 + rcx*4], edi    /* rule_id = dst */
.Lcsink_sum_next:
    inc rcx
    cmp rcx, 8
    jb .Lcsink_sum_loop
    pop r10

.Lcsink_emit_hit:
    mov rsi, [rbx + CTX_HITS]
    test rsi, rsi
    jz .Lcfg_inst_next
    mov ecx, [rbx + CTX_HIT_COUNT]
    cmp ecx, [rbx + CTX_HIT_CAP]
    jae .Lcfg_hit_cap

    lea rdx, [rcx + rcx*2]          /* hit_count * 3 */
    shl rdx, 4                      /* hit_count * 48 */
    add rdx, rsi                    /* &hits[hit_count] (48B) */
    mov [rdx + 0], edi              /* rule_id */
    mov [rdx + 4], eax              /* inst_idx */
    mov [rdx + 8], r8d              /* var_id */
    mov esi, [r13 + r8*4]           /* origin_inst */
    mov [rdx + 12], esi
    mov [rdx + 16], r9              /* taint_mask */
    mov rsi, r10
    or rsi, r11
    mov [rdx + 24], rsi             /* sink_mask = overlap.lo | overlap.hi */
    mov [rdx + 32], r10             /* charset_lo */
    mov [rdx + 40], r11             /* charset_hi */
    inc ecx
    mov [rbx + CTX_HIT_COUNT], ecx
    jmp .Lcfg_inst_next

/* --- OP_TYPESTATE (19): aux 0=SET, 1=CLEAR, 2=CHECK --- */
.Lop_typestate:
    test esi, esi
    jz .Lts_set
    cmp esi, 1
    je .Lts_clear
    cmp esi, 2
    je .Lts_check
    jmp .Lcfg_bad_cfg

.Lts_set:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    mov rcx, rdi
    shl rcx, 5
    mov r9, [r12 + rcx]
    or r9, r10
    mov [r12 + rcx], r9
    cmp dword ptr [r13 + rdi*4], MAPLE_NO_ORIGIN
    jne .Lts_set_summary
    mov [r13 + rdi*4], eax
.Lts_set_summary:
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next
    mov rsi, [rbx + CTX_OUT_SUMMARY]
    test rsi, rsi
    jz .Lcfg_inst_next
    mov rax, 0x000FFDF000000000     /* ALL_TYPESTATE_BITS & ~TS_FREED */
    and r10, rax                    /* ts_bits (TS_FREED computed by exit-block MUST-free pass) */
    jz .Lcfg_inst_next
    shr r9, 56                      /* ptags = out[dst].taint >> 56 */
    test r9, r9
    jz .Lcfg_inst_next
    xor ecx, ecx                    /* p = 0 */
.Lts_set_sum_loop:
    bt r9, rcx
    jnc .Lts_set_sum_next
    or [rsi + 320 + rcx*8], r10
.Lts_set_sum_next:
    inc rcx
    cmp rcx, 8
    jb .Lts_set_sum_loop
    jmp .Lcfg_inst_next

.Lts_clear:
    cmp rdi, r14
    jae .Lcfg_bad_cfg
    mov rcx, rdi
    shl rcx, 5
    not r10
    and [r12 + rcx], r10
    jmp .Lcfg_inst_next

.Lts_check:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next
    mov rcx, r8
    shl rcx, 5
    mov r9, [r12 + rcx]
    test r9, r10
    jz .Lcfg_inst_next
    movdqa xmm0, [r12 + rcx + 16]

    mov rsi, [rbx + CTX_HITS]
    test rsi, rsi
    jz .Lcfg_inst_next
    mov ecx, [rbx + CTX_HIT_COUNT]
    cmp ecx, [rbx + CTX_HIT_CAP]
    jae .Lcfg_hit_cap

    lea rdx, [rcx + rcx*2]          /* hit_count * 3 */
    shl rdx, 4                      /* hit_count * 48 */
    add rdx, rsi                    /* &hits[hit_count] (48B) */
    mov [rdx + 0], edi              /* rule_id */
    mov [rdx + 4], eax              /* inst_idx */
    mov [rdx + 8], r8d              /* var_id */
    mov esi, [r13 + r8*4]           /* origin_inst */
    mov [rdx + 12], esi
    mov [rdx + 16], r9              /* taint_mask */
    mov [rdx + 24], r10             /* sink_mask */
    movdqu [rdx + 32], xmm0         /* charset_lo, charset_hi */
    inc ecx
    mov [rbx + CTX_HIT_COUNT], ecx
    jmp .Lcfg_inst_next

/* --- OP_INT_CHECK (20): aux(esi) 0=NONZERO, 1=IN_BOUNDS, 2=SIZE_LE, 3=I32_RANGE --- */
.Lop_int_check:
    cmp r8, r14
    jae .Lcfg_bad_cfg
    test esi, esi
    jz .Lic_check_final
    cmp esi, 3
    je .Lic_check_final
    ja .Lcfg_bad_cfg
    cmp r9, r14
    jae .Lcfg_bad_cfg

.Lic_check_final:
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    je .Lcfg_inst_next

    mov r11, r8
    shl r11, 5                      /* offset of out[src1] in r12 */
    cmp esi, 3
    je .Lic_i32_range
    test esi, esi
    jnz .Lic_bounds

    /* aux == INT_CHECK_NONZERO (0): fire if tag1 == CONST_INT && v1 == 0 */
    mov rcx, [r12 + r11 + 8]        /* out[src1].val */
    mov rdx, rcx
    shr rdx, 56                     /* tag1 */
    cmp rdx, CONST_INT
    jne .Lcfg_inst_next
    shl rcx, 8
    sar rcx, 8                      /* v1 (signed 56-bit) */
    test rcx, rcx
    jnz .Lcfg_inst_next
    jmp .Lic_emit_hit

.Lic_i32_range:
    /* aux == INT_CHECK_I32_RANGE (3): fire if tag1 == CONST_INT && (v1 as i32 as i64) != v1 */
    mov rcx, [r12 + r11 + 8]        /* out[src1].val */
    mov rdx, rcx
    shr rdx, 56                     /* tag1 */
    cmp rdx, CONST_INT
    jne .Lcfg_inst_next
    shl rcx, 8
    sar rcx, 8                      /* v1 (signed 56-bit) */
    movsxd rdx, ecx
    cmp rdx, rcx
    je .Lcfg_inst_next
    jmp .Lic_emit_hit

.Lic_bounds:
    /* aux == 1 (IN_BOUNDS) or 2 (SIZE_LE): require tag2 == CONST_INT && cap > 0 */
    mov rdx, r9
    shl rdx, 5
    mov rcx, [r12 + rdx + 8]        /* out[src2].val */
    mov rdx, rcx
    shr rdx, 56                     /* tag2 */
    cmp rdx, CONST_INT
    jne .Lcfg_inst_next
    shl rcx, 8
    sar rcx, 8                      /* cap (signed 56-bit) */
    cmp rcx, 0
    jle .Lcfg_inst_next

    mov rdx, [r12 + r11 + 8]        /* out[src1].val */
    mov r9, rdx
    shr r9, 56                      /* tag1 */
    cmp r9, CONST_INT
    jne .Lic_tainted_check

    /* Constant v1: fire if v1 < 0 || (aux==1 ? v1 >= cap : v1 > cap) */
    shl rdx, 8
    sar rdx, 8                      /* v1 (signed 56-bit) */
    cmp rdx, 0
    jl .Lic_emit_hit
    cmp esi, 1
    jne .Lic_size_le
    cmp rdx, rcx
    jge .Lic_emit_hit
    jmp .Lcfg_inst_next
.Lic_size_le:
    cmp rdx, rcx
    jg .Lic_emit_hit
    jmp .Lcfg_inst_next

.Lic_tainted_check:
    /* Dynamic v1: fire if (taint & ALL_SOURCE_BITS) != 0 && (imm == 0 || (taint & imm) != 0) */
    mov rdx, [r12 + r11]            /* out[src1].taint */
    test edx, 0xFFFF                /* ALL_SOURCE_BITS */
    jz .Lcfg_inst_next
    test r10, r10
    jz .Lic_emit_hit
    test rdx, r10
    jz .Lcfg_inst_next

.Lic_emit_hit:
    mov rsi, [rbx + CTX_HITS]
    test rsi, rsi
    jz .Lcfg_inst_next
    mov ecx, [rbx + CTX_HIT_COUNT]
    cmp ecx, [rbx + CTX_HIT_CAP]
    jae .Lcfg_hit_cap

    lea rdx, [rcx + rcx*2]          /* hit_count * 3 */
    shl rdx, 4                      /* hit_count * 48 */
    add rdx, rsi                    /* &hits[hit_count] (48B) */
    mov [rdx + 0], edi              /* rule_id = dst */
    mov [rdx + 4], eax              /* inst_idx */
    mov [rdx + 8], r8d              /* var_id = src1 */
    mov esi, [r13 + r8*4]           /* origin_inst = origins[src1] */
    mov [rdx + 12], esi
    mov r9, [r12 + r11]             /* out[src1].taint */
    mov [rdx + 16], r9              /* taint_mask */
    mov [rdx + 24], r10             /* sink_mask = imm */
    movdqa xmm0, [r12 + r11 + 16]   /* out[src1].charset */
    movdqu [rdx + 32], xmm0         /* charset_lo, charset_hi */
    inc ecx
    mov [rbx + CTX_HIT_COUNT], ecx
    jmp .Lcfg_inst_next

.Lcfg_inst_next:
    inc dword ptr [rbp + F_INST_IDX]
    jmp .Lcfg_inst_loop

/* --- After block instructions: propagate to enabled successors --- */
.Lcfg_after_insts:
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    jne .Lcfg_next_block

    test dword ptr [rbp + F_BRANCH_MODE], 1
    jz .Lcfg_prop_false
    mov rax, [rbp + F_CUR_BLOCK_PTR]
    mov edi, [rax + 8]              /* succ_true */
    cmp edi, MAPLE_NO_BLOCK
    je .Lcfg_prop_false
    call .Lcfg_propagate_succ

.Lcfg_prop_false:
    test dword ptr [rbp + F_BRANCH_MODE], 2
    jz .Lcfg_next_block
    mov rax, [rbp + F_CUR_BLOCK_PTR]
    mov edi, [rax + 12]             /* succ_false */
    cmp edi, MAPLE_NO_BLOCK
    je .Lcfg_next_block
    call .Lcfg_propagate_succ

.Lcfg_next_block:
    inc dword ptr [rbp + F_BLOCK_IDX]
    jmp .Lcfg_block_loop

.Lcfg_pass_end:
    cmp dword ptr [rbp + F_FINAL_PASS], 0
    jne .Lcfg_must_free

    inc qword ptr [rbp + F_ITERS_RUN]
    cmp dword ptr [rbp + F_CHANGED], 0
    jne .Lcfg_fp_iter

.Lcfg_fp_done:
    mov rax, [rbp + F_ITERS_RUN]
    mov [rbx + CTX_ITERS_RUN], eax

    mov dword ptr [rbp + F_FINAL_PASS], 1
    mov dword ptr [rbp + F_BLOCK_IDX], 0
    jmp .Lcfg_block_loop

/* --- Post-pass: Exit-block MUST-free computation for TS_FREED (1 << 41) --- */
.Lcfg_must_free:
    mov r13, [rbx + CTX_OUT_SUMMARY]
    test r13, r13
    jz .Lcfg_ok

    xor r8d, r8d                    /* saw_freed_mask = 0 (8-bit) */
    xor r9d, r9d                    /* saw_nonfreed_real_mask = 0 (8-bit) */
    xor r10d, r10d                  /* b = 0 */
    mov r12, 0x0300000000000000     /* CONST_TOP_VAL */

.Lmf_block_loop:
    cmp r10, [rbp + F_NUM_BLOCKS]
    jae .Lmf_apply

    mov rax, [rbx + CTX_BLOCK_REACH]
    cmp byte ptr [rax + r10], 0
    je .Lmf_block_next

    mov rsi, r10
    shl rsi, 4
    add rsi, [rbx + CTX_BLOCKS]     /* rsi = &blocks[b] */
    cmp dword ptr [rsi + 8], MAPLE_NO_BLOCK  /* succ_true */
    jne .Lmf_block_next
    cmp dword ptr [rsi + 12], MAPLE_NO_BLOCK /* succ_false */
    jne .Lmf_block_next

    /* Reachable CFG exit block: scan out_states[b * num_vars + v] for TS_FREED */
    mov rdi, r10
    imul rdi, [rbp + F_BLOCK_STRIDE]
    add rdi, [rbx + CTX_OUT_STATES] /* rdi = &out_states[b * num_vars] */
    mov rcx, r14                    /* v_rem = num_vars */
    xor edx, edx                    /* block_freed_mask = 0 */
.Lmf_var_loop:
    mov rax, [rdi]                  /* out[b][v].taint */
    bt rax, 41                      /* TS_FREED (bit 41) */
    jnc .Lmf_var_next
    shr rax, 56                     /* param_tags (bits 56..63) */
    or rdx, rax
.Lmf_var_next:
    add rdi, 32
    dec rcx
    jnz .Lmf_var_loop

    or r8, rdx                      /* saw_freed_mask |= block_freed_mask */

    /* Check if exit block b is a trivial void early-return (e.g. `if (!p) return;`):
     *   inst_len >= 2,
     *   inst[end - 2] == OP_KILL(dst=tmp, imm=CONST_TOP_VAL),
     *   inst[end - 1] == OP_RETURN(src1=tmp),
     *   and all preceding insts in [start .. end - 2) are guards/NOPs
     *   (OP_NOP, OP_GUARD_SANITIZE, OP_CHARSET_GUARD, or OP_TYPESTATE with aux=TS_OP_CLEAR). */
    mov eax, [rsi + 0]              /* rax = inst_start */
    mov ecx, [rsi + 4]              /* rcx = inst_len */
    cmp rcx, 2
    jb .Lmf_real_exit

    lea r11, [rax + rcx - 2]        /* r11 = prev_idx = inst_start + inst_len - 2 */
    mov rdi, r11
    shl rdi, 4
    add rdi, r15                    /* rdi = &insts[end - 2] */
    cmp byte ptr [rdi + 0], 5       /* OP_KILL */
    jne .Lmf_real_exit
    cmp [rdi + 8], r12              /* prev.imm == CONST_TOP_VAL */
    jne .Lmf_real_exit
    movzx ecx, word ptr [rdi + 2]   /* ecx = prev.dst */

    add rdi, 16                     /* rdi = &insts[end - 1] */
    cmp byte ptr [rdi + 0], 14      /* OP_RETURN */
    jne .Lmf_real_exit
    cmp word ptr [rdi + 4], cx      /* last.src1 == prev.dst */
    jne .Lmf_real_exit

.Lmf_prefix_loop:
    cmp rax, r11
    jae .Lmf_block_next             /* trivial void early-return -> skip! */
    mov rdi, rax
    shl rdi, 4
    add rdi, r15                    /* &insts[k] */
    movzx ecx, byte ptr [rdi + 0]   /* k.op */
    test ecx, ecx
    jz .Lmf_prefix_next             /* OP_NOP (0) */
    cmp ecx, 8                      /* OP_GUARD_SANITIZE (8) */
    je .Lmf_prefix_next
    cmp ecx, 17                     /* OP_CHARSET_GUARD (17) */
    je .Lmf_prefix_next
    cmp ecx, 19                     /* OP_TYPESTATE (19) */
    jne .Lmf_real_exit
    cmp byte ptr [rdi + 1], 1       /* k.aux == TS_OP_CLEAR (1) */
    jne .Lmf_real_exit
.Lmf_prefix_next:
    inc rax
    jmp .Lmf_prefix_loop

.Lmf_real_exit:
    not rdx
    and edx, 0xFF
    or r9, rdx                      /* saw_nonfreed_real_mask |= (!block_freed_mask) & 0xFF */

.Lmf_block_next:
    inc r10
    jmp .Lmf_block_loop

.Lmf_apply:
    not r9
    and r8, r9
    and r8d, 0xFF                   /* must_free_mask = saw_freed_mask & !saw_nonfreed_real_mask */
    jz .Lcfg_ok
    mov rax, 0x0000020000000000     /* TS_FREED = 1ULL << 41 */
    xor ecx, ecx                    /* p = 0 */
.Lmf_apply_loop:
    bt r8, rcx
    jnc .Lmf_apply_next
    or [r13 + 320 + rcx*8], rax
.Lmf_apply_next:
    inc rcx
    cmp rcx, 8
    jb .Lmf_apply_loop
    jmp .Lcfg_ok

/* --- Helper: propagate out_b (r12) -> in_states[succ (edi)] with SSE2 32B fast skip --- */
.Lcfg_propagate_succ:
    mov edi, edi                    /* zero-extend succ */
    mov rax, [rbx + CTX_BLOCK_REACH]
    cmp byte ptr [rax + rdi], 0
    jne .Lprop_join
    mov byte ptr [rax + rdi], 1
    mov dword ptr [rbp + F_CHANGED], 1

.Lprop_join:
    mov rsi, rdi
    imul rsi, [rbp + F_BLOCK_STRIDE]
    add rsi, [rbx + CTX_IN_STATES]  /* dst = &in_states[succ * num_vars] */
    mov rdi, r12                    /* src = out_b */
    mov rcx, r14                    /* v_rem = num_vars */
    mov r11, 0x0300000000000000     /* CONST_TOP_VAL */
    xor edx, edx                    /* local changed */

.Lprop_loop:
    movdqa xmm0, [rsi]              /* in_tv */
    movdqa xmm1, [rsi + 16]         /* in_cs */
    movdqa xmm2, [rdi]              /* out_tv */
    movdqa xmm3, [rdi + 16]         /* out_cs */
    movdqa xmm4, xmm0
    pcmpeqb xmm4, xmm2
    movdqa xmm2, xmm1
    pcmpeqb xmm2, xmm3
    pand xmm4, xmm2
    pmovmskb eax, xmm4
    cmp eax, 0xFFFF
    je .Lprop_next                  /* identical 256-bit slot -> skip! */

    por xmm3, xmm1                  /* new_cs = out_cs | in_cs */
    mov rax, [rsi + 0]              /* in_taint */
    mov r8, [rsi + 8]               /* in_val */
    mov r9, [rdi + 0]               /* out_taint */
    mov r10, [rdi + 8]              /* out_val */
    or r9, rax                      /* new_taint */

    /* new_val lattice join */
    test r8, r8
    jz .Lprop_use_out
    test r10, r10
    jz .Lprop_use_in
    cmp r8, r10
    je .Lprop_use_in
    mov r10, r11                    /* CONST_TOP_VAL */
    jmp .Lprop_check_diff
.Lprop_use_in:
    mov r10, r8
.Lprop_use_out:
.Lprop_check_diff:
    xor rax, r9
    xor r8, r10
    or rax, r8
    movdqa xmm2, xmm3
    pcmpeqb xmm2, xmm1
    pmovmskb r8d, xmm2
    xor r8d, 0xFFFF                 /* cs_diff */
    or rax, r8
    jz .Lprop_next
    mov [rsi + 0], r9
    mov [rsi + 8], r10
    movdqa [rsi + 16], xmm3
    mov edx, 1

.Lprop_next:
    add rsi, 32
    add rdi, 32
    dec rcx
    jnz .Lprop_loop

    test edx, edx
    jz .Lprop_ret
    mov dword ptr [rbp + F_CHANGED], 1
.Lprop_ret:
    ret

/* --- Exit paths --- */
.Lcfg_ok:
    xor eax, eax
    jmp .Lcfg_epilogue

.Lcfg_null:
    mov eax, MAPLE_ERR_NULL_PTR
    jmp .Lcfg_epilogue

.Lcfg_hit_cap:
    mov eax, MAPLE_ERR_HIT_CAP
    jmp .Lcfg_epilogue

.Lcfg_bad_cfg:
    mov eax, MAPLE_ERR_BAD_CFG

.Lcfg_epilogue:
    add rsp, F_FRAME_SUB
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

.Lcfg_null_early:
    mov eax, MAPLE_ERR_NULL_PTR
    ret

.Lcfg_bad_abi_early:
    mov eax, MAPLE_ERR_BAD_ABI
    ret

/* ============================================================================
 * 5. int32_t maple_infer_int8(
 *        const MapleMnetView* model,      // rdi (Win64: rcx)
 *        const uint16_t*      features,   // rsi (Win64: rdx)
 *        uint32_t             num_feats,  // edx (Win64: r8d)
 *        int32_t*             out_logits  // rcx (Win64: r9)
 *    );
 *
 * Quantized 2-layer INT8 sparse-feature MLP (hidden_dim = 32, num_classes in 1..=64).
 * Baseline x86-64 SSE2 only; uses only volatile xmm0..xmm5 (preserving Win64
 * callee-saved xmm6..xmm15).
 * Stack layout (16B aligned):
 *   [rsp +   0..127] = h[32]       (int32_t)
 *   [rsp + 128..159] = h_q[32]     (int8_t)
 *   [rsp + 160..163] = num_classes (uint32_t, 1..=64)
 * ============================================================================ */
.p2align 4
.globl ENTRY(maple_infer_int8)
ENTRY(maple_infer_int8):
#ifdef _WIN32
    push rdi
    push rsi
    sub rsp, 8
    mov rdi, rcx
    mov rsi, rdx
    mov edx, r8d
    mov rcx, r9
    call .Lsysv_infer_int8
    add rsp, 8
    pop rsi
    pop rdi
    ret
.Lsysv_infer_int8:
#endif
    test rdi, rdi
    jz .Lmi_null_early
    test rcx, rcx
    jz .Lmi_null_early
    mov edx, edx                    /* zero-extend num_feats into rdx */
    test edx, edx
    jz .Lmi_feats_ok
    test rsi, rsi
    jz .Lmi_null_early
.Lmi_feats_ok:
    mov r8,  [rdi + MNET_W1]
    mov r9,  [rdi + MNET_B1]
    mov r10, [rdi + MNET_W2]
    mov r11, [rdi + MNET_B2]
    test r8, r8
    jz .Lmi_null_early
    test r9, r9
    jz .Lmi_null_early
    test r10, r10
    jz .Lmi_null_early
    test r11, r11
    jz .Lmi_null_early

    mov eax, dword ptr [rdi + MNET_INPUT_DIM]
    test eax, eax
    jz .Lmi_bad_cfg_early
    cmp dword ptr [rdi + MNET_HIDDEN_DIM], 32
    jne .Lmi_bad_cfg_early
    cmp dword ptr [rdi + MNET_NUM_CLASSES], 0
    je .Lmi_bad_cfg_early
    cmp dword ptr [rdi + MNET_NUM_CLASSES], 64
    ja .Lmi_bad_cfg_early
    cmp dword ptr [rdi + MNET_SHIFT1], 31
    ja .Lmi_bad_cfg_early

    push rbx                        /* rsp % 16 == 0 */
    sub rsp, 176                    /* [rsp+0..127]=h[32], [rsp+128..159]=h_q[32], [rsp+160]=num_classes */

    mov ebx, dword ptr [rdi + MNET_SHIFT1]

    /* Layer 1: initialize h[0..31] from b1[0..31] (unaligned loads, aligned stores) */
    movdqu xmm0, [r9 + 0]
    movdqu xmm1, [r9 + 16]
    movdqu xmm2, [r9 + 32]
    movdqu xmm3, [r9 + 48]
    movdqa [rsp + 0],  xmm0
    movdqa [rsp + 16], xmm1
    movdqa [rsp + 32], xmm2
    movdqa [rsp + 48], xmm3
    movdqu xmm0, [r9 + 64]
    movdqu xmm1, [r9 + 80]
    movdqu xmm2, [r9 + 96]
    movdqu xmm3, [r9 + 112]
    movdqa [rsp + 64],  xmm0
    movdqa [rsp + 80],  xmm1
    movdqa [rsp + 96],  xmm2
    movdqa [rsp + 112], xmm3

    mov r9d, dword ptr [rdi + MNET_NUM_CLASSES]
    mov dword ptr [rsp + 160], r9d

    pxor xmm5, xmm5                 /* xmm5 = 0 (kept zero for entire kernel) */
    test rdx, rdx
    jz .Lmi_relu
    xor r9d, r9d                    /* i = 0 */

.Lmi_feat_loop:
    movzx edi, word ptr [rsi + r9*2] /* f = features[i] (zero-extended) */
    cmp edi, eax                    /* f >= input_dim? */
    jae .Lmi_bad_cfg
    shl rdi, 5                      /* f * 32 */
    add rdi, r8                     /* row = w1 + (f << 5) */

    /* Accumulate row[0..15] (i8 -> i32) into h[0..15] */
    movdqu xmm0, [rdi + 0]
    movdqa xmm1, xmm5
    pcmpgtb xmm1, xmm0              /* sign bytes of row[0..15] */

    movdqa xmm2, xmm0
    punpcklbw xmm2, xmm1            /* row[0..7] as 8 x i16 */
    movdqa xmm3, xmm5
    pcmpgtw xmm3, xmm2              /* sign words of row[0..7] */
    movdqa xmm4, xmm2
    punpcklwd xmm4, xmm3            /* row[0..3] as 4 x i32 */
    paddd xmm4, [rsp + 0]
    movdqa [rsp + 0], xmm4
    punpckhwd xmm2, xmm3            /* row[4..7] as 4 x i32 */
    paddd xmm2, [rsp + 16]
    movdqa [rsp + 16], xmm2

    punpckhbw xmm0, xmm1            /* row[8..15] as 8 x i16 */
    movdqa xmm3, xmm5
    pcmpgtw xmm3, xmm0              /* sign words of row[8..15] */
    movdqa xmm4, xmm0
    punpcklwd xmm4, xmm3            /* row[8..11] as 4 x i32 */
    paddd xmm4, [rsp + 32]
    movdqa [rsp + 32], xmm4
    punpckhwd xmm0, xmm3            /* row[12..15] as 4 x i32 */
    paddd xmm0, [rsp + 48]
    movdqa [rsp + 48], xmm0

    /* Accumulate row[16..31] (i8 -> i32) into h[16..31] */
    movdqu xmm0, [rdi + 16]
    movdqa xmm1, xmm5
    pcmpgtb xmm1, xmm0              /* sign bytes of row[16..31] */

    movdqa xmm2, xmm0
    punpcklbw xmm2, xmm1            /* row[16..23] as 8 x i16 */
    movdqa xmm3, xmm5
    pcmpgtw xmm3, xmm2              /* sign words of row[16..23] */
    movdqa xmm4, xmm2
    punpcklwd xmm4, xmm3            /* row[16..19] as 4 x i32 */
    paddd xmm4, [rsp + 64]
    movdqa [rsp + 64], xmm4
    punpckhwd xmm2, xmm3            /* row[20..23] as 4 x i32 */
    paddd xmm2, [rsp + 80]
    movdqa [rsp + 80], xmm2

    punpckhbw xmm0, xmm1            /* row[24..31] as 8 x i16 */
    movdqa xmm3, xmm5
    pcmpgtw xmm3, xmm0              /* sign words of row[24..31] */
    movdqa xmm4, xmm0
    punpcklwd xmm4, xmm3            /* row[24..27] as 4 x i32 */
    paddd xmm4, [rsp + 96]
    movdqa [rsp + 96], xmm4
    punpckhwd xmm0, xmm3            /* row[28..31] as 4 x i32 */
    paddd xmm0, [rsp + 112]
    movdqa [rsp + 112], xmm0

    inc r9
    cmp r9, rdx
    jb .Lmi_feat_loop

.Lmi_relu:
    /* ReLU + arithmetic right shift by shift1 + saturate [0, 127] -> h_q[0..31] */
    movd xmm4, ebx                  /* xmm4 = shift1 (64-bit count in 0..31) */
    mov ebx, dword ptr [rsp + 160]  /* ebx = num_classes (1..=64) */

    /* First 16 hidden units: h[0..15] -> h_q[0..15] */
    movdqa xmm0, [rsp + 0]
    movdqa xmm1, xmm0
    pcmpgtd xmm1, xmm5
    pand xmm0, xmm1
    psrad xmm0, xmm4

    movdqa xmm1, [rsp + 16]
    movdqa xmm2, xmm1
    pcmpgtd xmm2, xmm5
    pand xmm1, xmm2
    psrad xmm1, xmm4
    packssdw xmm0, xmm1             /* h[0..7] saturated to i16 in [0, 32767] */

    movdqa xmm2, [rsp + 32]
    movdqa xmm1, xmm2
    pcmpgtd xmm1, xmm5
    pand xmm2, xmm1
    psrad xmm2, xmm4

    movdqa xmm3, [rsp + 48]
    movdqa xmm1, xmm3
    pcmpgtd xmm1, xmm5
    pand xmm3, xmm1
    psrad xmm3, xmm4
    packssdw xmm2, xmm3             /* h[8..15] saturated to i16 in [0, 32767] */

    packsswb xmm0, xmm2             /* h_q[0..15] saturated to i8 in [0, 127] */
    movdqa [rsp + 128], xmm0

    /* Second 16 hidden units: h[16..31] -> h_q[16..31] */
    movdqa xmm0, [rsp + 64]
    movdqa xmm1, xmm0
    pcmpgtd xmm1, xmm5
    pand xmm0, xmm1
    psrad xmm0, xmm4

    movdqa xmm1, [rsp + 80]
    movdqa xmm2, xmm1
    pcmpgtd xmm2, xmm5
    pand xmm1, xmm2
    psrad xmm1, xmm4
    packssdw xmm0, xmm1             /* h[16..23] saturated to i16 in [0, 32767] */

    movdqa xmm2, [rsp + 96]
    movdqa xmm1, xmm2
    pcmpgtd xmm1, xmm5
    pand xmm2, xmm1
    psrad xmm2, xmm4

    movdqa xmm3, [rsp + 112]
    movdqa xmm1, xmm3
    pcmpgtd xmm1, xmm5
    pand xmm3, xmm1
    psrad xmm3, xmm4
    packssdw xmm2, xmm3             /* h[24..31] saturated to i16 in [0, 32767] */

    packsswb xmm0, xmm2             /* h_q[16..31] saturated to i8 in [0, 127] */
    movdqa [rsp + 144], xmm0

    /* Layer 2: Dense num_classes x 32 INT8 x INT8 -> INT32 dot product + b2[c] */
    xor edx, edx                    /* c = 0 */

.Lmi_cls_loop:
    /* First 16 bytes: w2_row[0..15] dot h_q[0..15] */
    movdqu xmm1, [r10 + 0]
    movdqa xmm2, xmm5
    pcmpgtb xmm2, xmm1              /* sign bytes of w2_row[0..15] */

    movdqa xmm3, xmm1
    punpcklbw xmm3, xmm2            /* w2_row[0..7] as 8 x i16 */
    movdqa xmm4, [rsp + 128]
    punpcklbw xmm4, xmm5            /* h_q[0..7] as 8 x i16 (non-negative) */
    pmaddwd xmm3, xmm4              /* 4 x i32 partial sums */
    movdqa xmm0, xmm3

    punpckhbw xmm1, xmm2            /* w2_row[8..15] as 8 x i16 */
    movdqa xmm4, [rsp + 128]
    punpckhbw xmm4, xmm5            /* h_q[8..15] as 8 x i16 */
    pmaddwd xmm1, xmm4
    paddd xmm0, xmm1

    /* Second 16 bytes: w2_row[16..31] dot h_q[16..31] */
    movdqu xmm1, [r10 + 16]
    movdqa xmm2, xmm5
    pcmpgtb xmm2, xmm1              /* sign bytes of w2_row[16..31] */

    movdqa xmm3, xmm1
    punpcklbw xmm3, xmm2            /* w2_row[16..23] as 8 x i16 */
    movdqa xmm4, [rsp + 144]
    punpcklbw xmm4, xmm5            /* h_q[16..23] as 8 x i16 */
    pmaddwd xmm3, xmm4
    paddd xmm0, xmm3

    punpckhbw xmm1, xmm2            /* w2_row[24..31] as 8 x i16 */
    movdqa xmm4, [rsp + 144]
    punpckhbw xmm4, xmm5            /* h_q[24..31] as 8 x i16 */
    pmaddwd xmm1, xmm4
    paddd xmm0, xmm1

    /* Horizontal sum of 4 x i32 in xmm0 */
    pshufd xmm1, xmm0, 0xEE
    paddd xmm0, xmm1
    pshufd xmm1, xmm0, 0x55
    paddd xmm0, xmm1
    movd eax, xmm0

    add eax, dword ptr [r11 + rdx*4]
    mov dword ptr [rcx + rdx*4], eax

    add r10, 32
    inc edx
    cmp edx, ebx
    jb .Lmi_cls_loop

    xor eax, eax
    add rsp, 176
    pop rbx
    ret

.Lmi_bad_cfg:
    add rsp, 176
    pop rbx
.Lmi_bad_cfg_early:
    mov eax, MAPLE_ERR_BAD_CFG
    ret

.Lmi_null_early:
    mov eax, MAPLE_ERR_NULL_PTR
    ret

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",@progbits
#endif
