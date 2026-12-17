; SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
; EFI grants a valid handle and a system table with an aligned header.
define win64cc i64 @efi_main(ptr %image, ptr %table) {
entry:
  %no_image = icmp eq ptr %image, null
  %no_table = icmp eq ptr %table, null
  %invalid = or i1 %no_image, %no_table
  br i1 %invalid, label %reject, label %read

reject:
  ret i64 u0x8000000000000002  ; EFI_INVALID_PARAMETER

read:
  %signature = load i64, ptr %table, align 8
  %status = call i64 @run(i64 %signature)
  ret i64 %status
}
