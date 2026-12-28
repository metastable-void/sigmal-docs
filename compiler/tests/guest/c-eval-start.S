/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
.section .text
.globl start_runtime
start_runtime:
  mov $app_top, %rsp
  call c_eval_run
  ud2

.section .rodata
.globl sigmal_program_source, sigmal_program_source_end
sigmal_program_source:
  .incbin "book/src/examples/program-reverse.sigmal"
sigmal_program_source_end:
.globl sigmal_word_source, sigmal_word_source_end
sigmal_word_source:
  .incbin "book/src/examples/program-word-argument.sigmal"
sigmal_word_source_end:
.globl sigmal_retained_source, sigmal_retained_source_end
sigmal_retained_source:
  .incbin "book/src/examples/program-retained.sigmal"
sigmal_retained_source_end:
.section .note.GNU-stack,"",@progbits
