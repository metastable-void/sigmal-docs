/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* QEMU enters in 32-bit PVH mode. Identity-map the first GiB in 2 MiB pages. */
.section .note.Xen,"aR",@note
.p2align 2
.long 4, 4, 18
.asciz "Xen"
.p2align 2
.long pvh_entry

.section .text.pvh,"ax"
.globl pvh_entry
.code32
pvh_entry:
  cli
  cld
  movl $boot_top, %esp
  lgdt descriptor
  movl $pml4, %edi
  xorl %eax, %eax
  movl $3072, %ecx
  rep stosl
  movl $pdp, %eax
  orl $3, %eax
  movl %eax, pml4
  movl $pd, %eax
  orl $3, %eax
  movl %eax, pdp
  movl $pd, %edi
  movl $0x83, %eax
  movl $512, %ecx
1:
  movl %eax, (%edi)
  addl $0x200000, %eax
  addl $8, %edi
  loop 1b
  movl $pml4, %eax
  movl %eax, %cr3
  movl %cr4, %eax
  orl $0x620, %eax
  movl %eax, %cr4
  movl $0xc0000080, %ecx
  rdmsr
  orl $0x101, %eax
  wrmsr
  movl %cr0, %eax
  andl $0xfffffffb, %eax
  orl $0x80000003, %eax
  movl %eax, %cr0
  ljmp $8, $long_start
.code64
long_start:
  mov $16, %eax
  mov %eax, %ds
  mov %eax, %es
  mov %eax, %ss
  xor %eax, %eax
  mov %eax, %fs
  mov %eax, %gs
  mov $0xc0000081, %ecx
  mov $0x00080000, %edx
  wrmsr
  mov $0xc0000082, %ecx
  mov $sys_entry, %eax
  xor %edx, %edx
  wrmsr
  mov $0xc0000084, %ecx
  mov $0x400, %eax
  wrmsr
  mov $boot_top, %rsp
  fninit
  call start_runtime
  ud2
/* The guest runs on one CPU with interrupts off. Save the interrupted stack
   before using a separate, aligned stack for the Rust service routine. */
sys_entry:
  movq %rsp, saved_sp(%rip)
  mov $service_top, %rsp
  sub $512, %rsp
  fxsave64 (%rsp)
  push %rcx
  push %r11
  push %rdi
  push %rsi
  push %rdx
  push %r10
  push %r8
  push %r9
  mov %r10, %rcx
  sub $16, %rsp
  mov %rax, (%rsp)
  call host_call
  add $16, %rsp
  pop %r9
  pop %r8
  pop %r10
  pop %rdx
  pop %rsi
  pop %rdi
  pop %r11
  pop %rcx
  fxrstor64 (%rsp)
  push %r11
  popfq
  movq saved_sp(%rip), %rsp
  jmp *%rcx
.section .rodata
.p2align 3
gdt:
  .quad 0, 0x00af9b000000ffff, 0x00cf93000000ffff
descriptor:
  .word . - gdt - 1
  .long gdt
.section .bss
.balign 4096
pml4: .skip 4096
pdp: .skip 4096
.globl pd
pd: .skip 4096
saved_sp: .skip 8
.balign 16
.skip 32768
service_top:
.skip 32768
boot_top:
.globl app_stack, app_top
.balign 4096
.skip 4096 /* unmapped stack guard */
app_stack: .skip 2097152
app_top:
.section .note.GNU-stack,"",@progbits
