/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
.section .bss
.balign 8
.set SCRATCH_WORDS, 8388608
input: .skip 65536
output: .skip 65536
.balign 8
output_len: .skip 8
scratch: .skip SCRATCH_WORDS * 8

.text
.globl _start
.type _start,@function
_start:
    xorl %ebp, %ebp
    xorl %r12d, %r12d       /* reply count */
.Lrun:
    leaq input(%rip), %rdi
    movq %r12, %rsi
    leaq output(%rip), %rdx
    movl $65536, %ecx
    leaq output_len(%rip), %r8
    leaq scratch(%rip), %r9
    subq $16, %rsp          /* stack argument and SysV call alignment */
    movq $SCRATCH_WORDS, (%rsp)
    call run
    addq $16, %rsp
    movl %eax, %r14d
    cmpl $4, %eax
    je .Lerror
    testl %eax, %eax
    jne .Lstatus
    movq output_len(%rip), %r15
    cmpq $65536, %r15
    ja .Lfail
    testq %r15, %r15
    je .Lfail
    movzbl output(%rip), %eax
    testl %eax, %eax
    je .Lfinal
    cmpl $1, %eax
    jne .Lfail
    cmpq $65536, %r12
    je .Lfail               /* never offer a request without reply capacity */
    movl $1, %r14d
    jmp .Ldeliver
.Lfinal:
    xorl %r14d, %r14d
.Ldeliver:
    movl $1, %r13d         /* omit the protocol tag */
    jmp .Lwrite
.Lerror:
    movq output_len(%rip), %r15
    cmpq $65536, %r15
    ja .Lfail
    xorl %r13d, %r13d      /* error bytes have no protocol tag */
.Lwrite:
    cmpq %r15, %r13
    je .Lwritten
    movl $1, %eax
    movl $1, %edi
    cmpl $4, %r14d
    jne .Lwrite_ready
    movl $2, %edi
.Lwrite_ready:
    leaq output(%rip), %rsi
    addq %r13, %rsi
    movq %r15, %rdx
    subq %r13, %rdx
    syscall
    cmpq $-4, %rax         /* EINTR */
    je .Lwrite
    testq %rax, %rax
    jle .Lfail
    addq %rax, %r13
    jmp .Lwrite
.Lwritten:
    cmpl $1, %r14d
    jne .Lstatus
.Lread:
    xorl %eax, %eax
    xorl %edi, %edi
    leaq input(%rip), %rsi
    addq %r12, %rsi
    movl $1, %edx
    syscall
    cmpq $-4, %rax
    je .Lread
    cmpq $1, %rax
    jne .Lfail
    incq %r12
    jmp .Lrun
.Lfail:
    movl $1, %edi
    jmp .Lexit
.Lstatus:
    movl %r14d, %edi
.Lexit:
    movl $60, %eax
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
