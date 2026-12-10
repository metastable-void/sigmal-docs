.text
.globl _start
.type _start,@function
_start:
    xorl %ebp, %ebp
    movq (%rsp), %rdi
    call status_for_count
    movl %eax, %edi
    movl $60, %eax
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
