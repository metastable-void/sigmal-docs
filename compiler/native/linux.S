/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
.text
.globl _start
.type _start,@function
_start:
    xorl %ebp, %ebp
    call run
    movl %eax, %edi
    movl $60, %eax  /* exit */
    syscall
    ud2
.size _start, .-_start

.globl emitByte
.type emitByte,@function
emitByte:
    pushq %rdi      /* the low byte is at (%rsp) */
    movq %rsp, %rsi
    movl $1, %edi   /* stdout */
    movl $1, %edx   /* one byte */
    movl $1, %eax   /* write */
    syscall
    addq $8, %rsp
    cmpq $1, %rax
    sete %al
    movzbl %al, %eax
    ret
.size emitByte, .-emitByte
.section .note.GNU-stack,"",@progbits
