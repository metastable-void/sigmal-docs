/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
.section .bss
.balign 8
/* DECISION(2026-12-28): Reserve 64 MiB for this Linux adapter. Why: reverse and tidy need more than 8 MiB at the 64 KiB input limit. Rejected: 8 MiB (ordinary programs exhausted scratch before that limit). */
.set SCRATCH_WORDS, 8388608
input: .skip 65537
output: .skip 65536
.balign 8
output_len: .skip 8
scratch: .skip SCRATCH_WORDS * 8

.text
.globl _start
.type _start,@function
_start:
    xorl %ebp, %ebp
    xorl %r12d, %r12d
.Lread:
    xorl %eax, %eax
    xorl %edi, %edi
    leaq input(%rip), %rsi
    addq %r12, %rsi
    movl $65537, %edx
    subq %r12, %rdx
    syscall
    cmpq $-4, %rax            /* EINTR */
    je .Lread
    testq %rax, %rax
    js .Lfail
    je .Lrun
    addq %rax, %r12
    cmpq $65536, %r12
    ja .Lfail                 /* refuse excess input, never truncate it */
    jmp .Lread
.Lrun:
    leaq input(%rip), %rdi
    movq %r12, %rsi
    leaq output(%rip), %rdx
    movl $65536, %ecx
    leaq output_len(%rip), %r8
    leaq scratch(%rip), %r9
    subq $16, %rsp           /* stack argument and SysV call alignment */
    movq $SCRATCH_WORDS, (%rsp)
    call run
    addq $16, %rsp
    movl %eax, %r14d
    movl %eax, %edi
    cmpl $4, %eax
    je .Ldeliver
    testl %eax, %eax
    jne .Lexit
.Ldeliver:
    movq output_len(%rip), %r12
    cmpq $65536, %r12
    ja .Lfail
    xorl %r13d, %r13d
.Lwrite:
    cmpq %r12, %r13
    je .Lok
    movl $1, %eax
    movl $1, %edi
    cmpl $4, %r14d
    jne .Lwrite_ready
    movl $2, %edi
.Lwrite_ready:
    leaq output(%rip), %rsi
    addq %r13, %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    syscall
    cmpq $-4, %rax
    je .Lwrite
    testq %rax, %rax
    jle .Lfail
    addq %rax, %r13
    jmp .Lwrite
.Lok:
    movl %r14d, %edi
    jmp .Lexit
.Lfail:
    movl $1, %edi
.Lexit:
    movl $60, %eax
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
