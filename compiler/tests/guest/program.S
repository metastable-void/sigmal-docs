/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* The ELF entry and the PVH note point to the same 32-bit startup code. */
#define pvh_entry _start
#include "../../native/boot.S"

.text
.code64
start_runtime:
    mov $app_top, %rsp
    mov $40, %edi
    call addTwo
    outl %eax, $0xf4
    ud2

/* No system services are available to the program. */
host_call:
    mov $1, %eax
    outl %eax, $0xf4
    ud2
