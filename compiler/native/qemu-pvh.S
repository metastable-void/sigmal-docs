/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#define pvh_entry _start
#include "boot.S"

.text
.code64
start_runtime:
    mov $app_top, %rsp
    call run
    outl %eax, $0xf4
    ud2

.globl emitByte
.type emitByte,@function
emitByte:
    movl %edi, %eax
    outb %al, $0xe9
    movl $1, %eax
    ret
.size emitByte, .-emitByte

/* No system calls are available. */
host_call:
    movl $1, %eax
    outl %eax, $0xf4
    ud2
