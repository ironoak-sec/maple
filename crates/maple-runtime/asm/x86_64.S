/* Maple hand-written x86_64 SSE2 assembly runtime (macOS Mach-O, Linux ELF, Windows COFF).
 * Zero heap allocations, zero libc calls, strict bounds checking on all buffers.
 * Baseline x86-64 SSE2 only; uses only xmm0..xmm3 (volatile on SysV and Win64,
 * automatically preserving Win64 callee-saved xmm6..xmm15). */

.intel_syntax noprefix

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

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",@progbits
#endif
