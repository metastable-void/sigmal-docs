/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* Assembled after boot.S in the two compiler guests. The firmware loader
   reads these four little-endian words from the Sigmal ELF note. */
.section .note.Sigmal,"aR",@note
.p2align 2
.long 7, 16, 1
.asciz "Sigmal"
.p2align 2
.long firmware_entry, pml4, pd, guest_mib

/* The loader has left boot services, disabled interrupts and switched
   to the kernel's page tables. Reload CS before sharing the PVH entry. */
.section .text.pvh,"ax"
.code64
firmware_entry:
  mov $boot_top, %rsp
  /* Drop the firmware loader's temporary identity mappings. */
  mov $(pd + 8 * (guest_mib / 2)), %edi
  mov $(512 - guest_mib / 2), %ecx
  xor %eax, %eax
  rep stosq
  mov %cr3, %rax
  mov %rax, %cr3
  lgdt firmware_gdtr(%rip)
  mov $0xc0000080, %ecx
  rdmsr
  orl $1, %eax
  wrmsr
  pushq $8
  pushq $long_start
  lretq
firmware_gdtr:
  .word descriptor - gdt - 1
  .quad gdt
.section .note.GNU-stack,"",@progbits
