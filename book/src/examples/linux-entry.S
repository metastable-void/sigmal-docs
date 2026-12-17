/* A Linux x86-64 process starts with an aligned stack. */
.section .text
.globl _start
.type _start, @function
_start:
    mov $40, %edi
    call addTwo
    mov %eax, %edi
    mov $60, %eax  /* exit */
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
