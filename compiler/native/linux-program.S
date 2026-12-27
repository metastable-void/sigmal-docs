/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
.section .bss
.balign 8
input: .skip 65537
output: .skip 65536
.balign 8
output_len: .skip 8
scratch: .skip 8388608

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
    movq $1048576, (%rsp)
    call run
    addq $16, %rsp
    movl %eax, %edi
    testl %eax, %eax
    jne .Lexit
    movq output_len(%rip), %r12
    cmpq $65536, %r12
    ja .Lfail
    xorl %r13d, %r13d
.Lwrite:
    cmpq %r12, %r13
    je .Lok
    movl $1, %eax
    movl $1, %edi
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
    xorl %edi, %edi
    jmp .Lexit
.Lfail:
    movl $1, %edi
.Lexit:
    movl $60, %eax
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
