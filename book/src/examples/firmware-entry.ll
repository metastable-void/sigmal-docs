; The firmware grants a read of the aligned signature field at the table pointer.
target triple = "x86_64-pc-windows-msvc"

define win64cc i64 @efi_main(ptr %image, ptr %table) {
entry:
  %has_image = icmp ne ptr %image, null
  %has_table = icmp ne ptr %table, null
  %can_read = and i1 %has_image, %has_table
  br i1 %can_read, label %read_header, label %invalid

read_header:
  %signature = load i64, ptr %table, align 8
  %matches = icmp eq i64 %signature, u0x5453595320494249
  br i1 %matches, label %observed, label %invalid

observed:
  ret i64 u0x8000000000000015  ; EFI_ABORTED

invalid:
  ret i64 u0x8000000000000002  ; EFI_INVALID_PARAMETER
}
