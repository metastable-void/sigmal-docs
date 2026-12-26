/* Linux x86-64 adapter for the pure countLines step. No C runtime is linked. */
.section .text
.globl _start
.type _start, @function
_start:
    lea read_chunk(%rip), %rdi
    lea input_buffer(%rip), %rsi
    lea input_buffer(%rip), %rdx
    xor %ecx, %ecx
    call countLines
    cmp $-1, %rax
    je .Lfailure

    sub $32, %rsp
    lea 31(%rsp), %rsi
    movb $10, (%rsi)
    mov $1, %r10d
    mov $10, %r8d
.Ldigit:
    xor %edx, %edx
    div %r8
    dec %rsi
    add $48, %dl
    mov %dl, (%rsi)
    inc %r10d
    test %rax, %rax
    jne .Ldigit

    mov %r10, %rdx
.Lwrite:
    mov $1, %eax
    mov $1, %edi
    syscall
    cmp $-4, %rax
    je .Lwrite
    test %rax, %rax
    jle .Lfailure
    add %rax, %rsi
    sub %rax, %rdx
    jne .Lwrite
    xor %edi, %edi
    jmp .Lexit

.Lfailure:
    mov $1, %edi
.Lexit:
    mov $60, %eax
    syscall
    ud2
.size _start, .-_start

.type read_chunk, @function
read_chunk:
.Lread:
    xor %eax, %eax
    mov %rdi, %rsi
    xor %edi, %edi
    mov $4096, %edx
    syscall
    cmp $-4, %rax
    je .Lread
    test %rax, %rax
    jns .Lread_done
    mov $-1, %eax
.Lread_done:
    ret
.size read_chunk, .-read_chunk

.section .bss
.balign 16
input_buffer:
    .skip 4096
.section .note.GNU-stack,"",@progbits
