; SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
; x64 EFI application. Only the adapter can see the borrowed system table.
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
  %status = call i64 @run(ptr @outputChar, ptr %table, i64 %signature)
  ret i64 %status
}

; Each request borrows a two-element CHAR16 array for one synchronous call.
define internal i64 @outputChar(ptr %table, i32 %code) {
entry:
  ; Keep the fixed-size slot in the entry block so LLVM needs no __chkstk.
  %s = alloca [2 x i16], align 2
  %nul = icmp eq i32 %code, 0
  %wide = icmp ugt i32 %code, 65535
  %outside = or i1 %nul, %wide
  %block = and i32 %code, 63488  ; 0xf800
  %surrogate = icmp eq i32 %block, 55296  ; 0xd800..0xdfff
  %bad = or i1 %outside, %surrogate
  br i1 %bad, label %reject, label %header

reject:
  ret i64 u0x8000000000000002  ; EFI_INVALID_PARAMETER

header:
  ; EFI_TABLE_HEADER.HeaderSize must cover EFI_SYSTEM_TABLE.ConOut.
  %size_addr = getelementptr i8, ptr %table, i64 12
  %size = load i32, ptr %size_addr, align 4
  %short = icmp ult i32 %size, 72
  br i1 %short, label %missing, label %console

console:
  %out_addr = getelementptr i8, ptr %table, i64 64
  %out = load ptr, ptr %out_addr, align 8
  %no_console = icmp eq ptr %out, null
  br i1 %no_console, label %missing, label %method

method:
  ; EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL.OutputString follows Reset.
  %write_addr = getelementptr ptr, ptr %out, i64 1
  %write = load ptr, ptr %write_addr, align 8
  %no_write = icmp eq ptr %write, null
  br i1 %no_write, label %missing, label %send

missing:
  ret i64 u0x8000000000000003  ; EFI_UNSUPPORTED

send:
  %ch = trunc i32 %code to i16
  store i16 %ch, ptr %s, align 2
  %end = getelementptr i16, ptr %s, i64 1
  store i16 0, ptr %end, align 2
  %status = call win64cc i64 %write(ptr %out, ptr %s)
  ret i64 %status
}
