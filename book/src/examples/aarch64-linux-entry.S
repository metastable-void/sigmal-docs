// SPDX-License-Identifier: CC0-1.0
// This Linux entry calls a no-argument Sigmal export and exits with its U32 result.
.text
.globl _start
.type _start, %function
_start:
    bl answer
    mov x8, #93
    svc #0
