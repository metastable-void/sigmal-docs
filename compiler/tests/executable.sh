#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Exercise the Linux process adapter on an x86-64 Linux host.
set -eu
cli=$1
work=$2
cc="${CC:-cc}"
examples=book/src/examples
source=$examples/add-two.sigmal
entry=$work/linux-entry.o
"$cc" -c "$examples/linux-entry.S" -o "$entry"

run_image() {
    LC_ALL=C readelf -hlWd "$work/process" > "$work/elf"
    grep -Eq 'Type: +EXEC' "$work/elf"
    if grep -E 'INTERP|DYNAMIC|NEEDED|GNU_STACK.*RWE' "$work/elf"; then
        echo 'expected a static executable with a non-executable stack' >&2
        exit 1
    fi
    chmod +x "$work/process"
    status=0
    timeout 10 "$work/process" || status=$?
    test "$status" -eq 42
}

reject_link() {
    message=$1
    shift
    if "$cli" x86_64-exe addTwo 1 "$@" < "$source" > "$work/rejected" 2> "$work/diagnostic"; then
        echo "unexpected executable for $*" >&2
        exit 1
    fi
    test ! -s "$work/rejected"
    grep -Fq "$message" "$work/diagnostic" || { cat "$work/diagnostic" >&2; exit 1; }
}

PATH=/nonexistent "$cli" x86_64-exe addTwo 1 --object "entry=$entry" < "$source" > "$work/process"
run_image
size=$(wc -c < "$work/process")
"$cli" x86_64-exe addTwo 1 --object "other=$entry" --max-link-bytes "$size" \
    < "$source" > "$work/repeat"
cmp "$work/process" "$work/repeat"
reject_link 'output byte limit' --object "entry=$entry" --max-link-bytes "$((size - 1))"
reject_link '_start'
reject_link '_start' --object "entry=$entry" --object "second=$entry"
for definition in '.globl other; other: ret' '.weak _start; _start: ret' \
    '.globl _start; .data; _start: .long 0' '.globl _start; _start:' \
    '.globl _start; .set _start, 42' '.globl _start; .type _start,@object; _start: ret'; do
    printf '%s\n' "$definition" | "$cc" -c -x assembler - -o "$work/bad-start.o"
    reject_link '_start' --object "start=$work/bad-start.o"
done

# A relocatable object can carry its own interpreter request.
printf '%s\n' '.section .interp,"a",@progbits' '.asciz "/unwanted"' |
    "$cc" -c -x assembler - -o "$work/interp.o"
reject_link 'interpreter' --object "entry=$entry" --object "interp=$work/interp.o"

# The adapter can consume several exports or supply a borrowed slice.
sed 's/call addTwo/mov $2, %esi; call add/' "$examples/linux-entry.S" > "$work/record.S"
"$cc" -c "$work/record.S" -o "$work/record.o"
"$cli" x86_64-exe --export add=2 --export answer=0 --object "entry=$work/record.o" \
    < "$examples/arithmetic-exports.sigmal" > "$work/process"
run_image
sed 's/mov $40, %edi/lea bytes(%rip), %rdi; mov $2, %esi/; s/call addTwo/call sum/' \
    "$examples/linux-entry.S" > "$work/fold.S"
printf '.section .rodata\nbytes: .byte 40, 2\n' >> "$work/fold.S"
"$cc" -c "$work/fold.S" -o "$work/fold.o"
"$cli" x86_64-exe sum bytes --unit "checksumInputs=$examples/checksum-inputs.sigmal" \
    --object "entry=$work/fold.o" < "$examples/checksum.sigmal" > "$work/process"
run_image
echo 'Static Linux executables returned 42 for a function, a record and a byte fold.'

# Supply the real Linux argument count through the typed scalar ABI.
"$cc" -c "$examples/process-entry.s" -o "$work/process-entry.o"
"$cli" x86_64-exe status_for_count 'U64->U32' --object "entry=$work/process-entry.o" \
    < "$examples/process-status.sigmal" > "$work/process"
run_image
status=0
timeout 10 "$work/process" extra || status=$?
test "$status" -eq 43
echo 'The Sigmal process saw argc 1 and 2 and returned 42 and 43.'
