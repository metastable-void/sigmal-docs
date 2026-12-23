#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
set -eu
cli=$1
work=$2
llvm_bin=$3

PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/windows-exit.obj" --object "kernel32=$work/kernel32.lib" \
    < book/src/examples/answer.sigmal > "$work/answer.exe"
"$llvm_bin/llvm-readobj" --file-headers --coff-imports --coff-exports \
    "$work/answer.exe" > "$work/windows-info"
grep -Fq 'IMAGE_SUBSYSTEM_WINDOWS_CUI' "$work/windows-info"
grep -Eq 'AddressOfEntryPoint: 0x[1-9A-F]' "$work/windows-info"
grep -Fq 'ExportTableRVA: 0x0' "$work/windows-info"
grep -Fq 'Name: KERNEL32.dll' "$work/windows-info"
grep -Fq 'Symbol: ExitProcess' "$work/windows-info"
test "$(grep -c '^Import {' "$work/windows-info")" -eq 1

PATH=/nonexistent "$cli" windows-x86_64-object answer 0 \
    < book/src/examples/answer.sigmal > "$work/answer.obj"
PATH=/nonexistent "$cli" windows-x86_64-exe --link-objects answer \
    --object "code=$work/answer.obj" --object "entry=$work/windows-exit.obj" \
    --object "kernel32=$work/kernel32.lib" > "$work/saved.exe"
cmp "$work/answer.exe" "$work/saved.exe"

"$llvm_bin/llvm-ar" --format=gnu rcs "$work/entry-gnu.a" "$work/windows-exit.obj"
PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/entry-gnu.a" --object "kernel32=$work/kernel32.lib" \
    < book/src/examples/answer.sigmal > "$work/gnu.exe"
"$llvm_bin/llvm-readobj" --coff-imports "$work/gnu.exe" > "$work/gnu-info"
grep -Fq 'Symbol: ExitProcess' "$work/gnu-info"

if PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/windows-exit.obj" \
    < book/src/examples/answer.sigmal > "$work/rejected.exe" 2> "$work/windows-error"; then
    exit 1
fi
test ! -s "$work/rejected.exe"
grep -Fq 'ExitProcess' "$work/windows-error"

"$llvm_bin/llvm-dlltool" -m i386 -d "$work/windows-inputs/kernel32.def" \
    -l "$work/wrong-kernel32.lib"
if PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/windows-exit.obj" --object "kernel32=$work/kernel32.lib" \
    --object "unused=$work/wrong-kernel32.lib" \
    < book/src/examples/answer.sigmal > "$work/rejected.exe" 2> "$work/windows-error"; then
    exit 1
fi
test ! -s "$work/rejected.exe"
grep -Fq 'COFF archive contains a non-x86-64 member' "$work/windows-error"
echo 'Checked Windows console EXE and indexed COFF and GNU archives passed.'
