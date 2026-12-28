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
    xorl %r12d, %r12d       /* input frame length */
    xorl %ebx, %ebx         /* EOF delivered */
.Lrun:
#ifdef RETAINED
    movl %ebp, %edi          /* resume mode */
    leaq input(%rip), %rsi
    movq %r12, %rdx
    leaq output(%rip), %rcx
    movl $65536, %r8d
    leaq output_len(%rip), %r9
    subq $16, %rsp
    leaq scratch(%rip), %rax
    movq %rax, (%rsp)
    movq $SCRATCH_WORDS, 8(%rsp)
#else
    leaq input(%rip), %rdi
    movq %r12, %rsi
    leaq output(%rip), %rdx
    movl $65536, %ecx
    leaq output_len(%rip), %r8
    leaq scratch(%rip), %r9
    subq $16, %rsp          /* stack argument and SysV call alignment */
    movq $SCRATCH_WORDS, (%rsp)
#endif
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
    cmpq $3, %r15
    jb .Lfail
    movzwl output+1(%rip), %r8d
    addq $3, %r8           /* first byte after the request */
    cmpq %r15, %r8
    ja .Lfail
#ifdef RETAINED
    cmpq %r15, %r8          /* retained state has no frame suffix */
    jne .Lfail
#else
    subq %r8, %r15         /* state length */
    movq %r15, %r12
#endif
    testl %ebx, %ebx
    jne .Lfail             /* never offer a request after EOF */
    movq %r8, %r15         /* request end */
    movl $1, %r14d
    movl $3, %r13d         /* omit tag and request length */
    jmp .Lwrite
.Lfinal:
    xorl %r14d, %r14d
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
    leaq input+1(%rip), %rsi
    movl $1, %edx
    syscall
    cmpq $-4, %rax
    je .Lread
    testq %rax, %rax
    js .Lfail
#ifdef RETAINED
    movl $1, %ebp
    testq %rax, %rax
    je .Leof
    movb $1, input(%rip)
    movl $2, %r12d
    jmp .Lrun
.Leof:
    movl $1, %ebx
    movb $0, input(%rip)
    movl $1, %r12d
    jmp .Lrun
#else
    leaq output(%rip), %rsi
    addq %r8, %rsi
    movq %r12, %rcx
    testq %rax, %rax
    je .Leof
    movb $1, input(%rip)
    leaq input+2(%rip), %rdi
    addq $2, %r12
    rep movsb
    jmp .Lrun
.Leof:
    movl $1, %ebx
    movb $0, input(%rip)
    leaq input+1(%rip), %rdi
    incq %r12
    rep movsb
    jmp .Lrun
#endif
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
