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
    timeout 10 "$work/process" > "$work/out" || status=$?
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

# With a built-in startup object, the only input is the checked source.
greeting=$examples/greeting.sigmal
PATH=/nonexistent "$cli" x86_64-exe run 0 --startup linux --call-u32 emitByte/1 \
    < "$greeting" > "$work/process"
run_image
printf 'OK\n' | cmp - "$work/out"
size=$(wc -c < "$work/process")
"$cli" x86_64-exe run '->U32' --call 'emitByte=U32->U32' --startup linux --max-link-bytes "$size" \
    < "$greeting" > "$work/repeat"
cmp "$work/process" "$work/repeat"
status=0
# Close stdout after timeout has set up its own file descriptors.
timeout 10 sh -c 'exec "$1" >&-' test "$work/process" || status=$?
test "$status" -eq 1
"$cli" x86_64-exe run 0 --startup linux < "$examples/answer.sigmal" > "$work/process"
run_image
test ! -s "$work/out"
echo 'Built-in Linux startup printed OK, reported a closed stdout and ran a pure entry.'

# A checked pure list function can be a complete static stdin/stdout program.
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/list-byte-tidy.sigmal" > "$work/program-process"
LC_ALL=C readelf -hlWd "$work/program-process" > "$work/program-elf"
grep -Eq 'Type: +EXEC' "$work/program-elf"
if grep -E 'INTERP|DYNAMIC|NEEDED|GNU_STACK.*RWE' "$work/program-elf"; then
    echo 'expected a static pure-program executable' >&2
    exit 1
fi
chmod +x "$work/program-process"
printf 'a\n\n\nb' | timeout 10 "$work/program-process" > "$work/program-out"
printf 'a\nb\n' | cmp - "$work/program-out"
timeout 10 "$work/program-process" < /dev/null > "$work/program-out"
test ! -s "$work/program-out"
{ printf a; sleep 1; printf b; } | timeout 10 "$work/program-process" > "$work/program-out"
printf 'ab\n' | cmp - "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/list-byte-identity.sigmal" > "$work/identity-process"
chmod +x "$work/identity-process"
awk 'BEGIN { for (i = 0; i < 65536; i++) printf "x" }' > "$work/program-limit"
timeout 20 "$work/identity-process" < "$work/program-limit" > "$work/program-out"
cmp "$work/program-limit" "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/program-reverse.sigmal" > "$work/reverse-process"
chmod +x "$work/reverse-process"
printf '\007\001\011' | "$cli" eval "$examples/program-reverse.sigmal" > "$work/reference"
printf '\007\001\011' | timeout 10 "$work/reverse-process" > "$work/program-out"
cmp "$work/reference" "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    --unit "handles=$examples/handles.sigmal" \
    < "$examples/program-owned-byte.sigmal" > "$work/owned-process"
chmod +x "$work/owned-process"
printf ab | timeout 10 "$work/owned-process" > "$work/program-out"
printf bb | cmp - "$work/program-out"
"$cli" prove < "$examples/program-reverse.sigmal" > "$work/reverse.cbor"
printf '.p\n' | PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    --portable "p=$work/reverse.cbor" > "$work/portable-process"
chmod +x "$work/portable-process"
printf '\007\001\011' | timeout 10 "$work/portable-process" > "$work/program-out"
cmp "$work/reference" "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$examples/program-stateful-session.sigmal" > "$work/session-process"
LC_ALL=C readelf -hlWd "$work/session-process" > "$work/session-elf"
if grep -E 'INTERP|DYNAMIC|NEEDED|GNU_STACK.*RWE' "$work/session-elf"; then
    echo 'expected a static session executable' >&2
    exit 1
fi
chmod +x "$work/session-process"
printf '\007\001\011' | timeout 10 "$work/session-process" > "$work/program-out" 2> "$work/program-err"
printf '\012\007\001\011\011' | cmp - "$work/program-out"
test ! -s "$work/program-err"
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$examples/program-retained-session.sigmal" > "$work/retained-session"
LC_ALL=C readelf -hlWd "$work/retained-session" > "$work/retained-session-elf"
if grep -E 'INTERP|DYNAMIC|NEEDED|GNU_STACK.*RWE' "$work/retained-session-elf"; then
    echo 'expected a static retained session executable' >&2
    exit 1
fi
chmod +x "$work/retained-session"
printf '\007\001\011' | timeout 10 "$work/retained-session" \
    > "$work/program-out" 2> "$work/program-err"
printf '\012\007\001\011\011' | cmp - "$work/program-out"
test ! -s "$work/program-err"
timeout 10 "$work/retained-session" < /dev/null > "$work/program-out"
printf '\012\000' | cmp - "$work/program-out"
status=0
printf '\377' | timeout 10 "$work/retained-session" \
    > "$work/program-out" 2> "$work/program-err" || status=$?
test "$status" -eq 4
printf '\012' | cmp - "$work/program-out"
printf '\377' | cmp - "$work/program-err"
sed 's/List.Cons U8 request nil/List.Cons U8 request (List.Cons U8 9 nil)/' \
    "$examples/program-retained-session.sigmal" > "$work/retained-trailing.sigmal"
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$work/retained-trailing.sigmal" > "$work/retained-trailing"
chmod +x "$work/retained-trailing"
status=0
timeout 10 "$work/retained-trailing" < /dev/null > "$work/program-out" || status=$?
test "$status" -eq 1
test ! -s "$work/program-out"
sed 's/Nil => done state;/Nil => ask state 10;/' \
    "$examples/program-retained-session.sigmal" > "$work/retained-after-eof.sigmal"
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$work/retained-after-eof.sigmal" > "$work/retained-after-eof"
chmod +x "$work/retained-after-eof"
status=0
timeout 10 "$work/retained-after-eof" < /dev/null > "$work/program-out" || status=$?
test "$status" -eq 1
printf '\012' | cmp - "$work/program-out"
printf '\000\001\377' | timeout 10 "$work/session-process" \
    > "$work/program-out" 2> "$work/program-err"
printf '\012\000\001\377\377' | cmp - "$work/program-out"
test ! -s "$work/program-err"
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$examples/program-session-wide.sigmal" > "$work/session-wide"
chmod +x "$work/session-wide"
printf '\177' | timeout 10 "$work/session-wide" > "$work/program-out"
awk 'BEGIN { for (i = 0; i < 256; i++) printf "%c", 42; printf "%c%c%c", 127, 11, 22 }' |
    cmp - "$work/program-out"
mkfifo "$work/session-in" "$work/session-out"
timeout 10 "$work/session-process" < "$work/session-in" > "$work/session-out" &
session_pid=$!
exec 3>"$work/session-in"
exec 4<"$work/session-out"
dd bs=1 count=1 <&4 > "$work/byte" 2> /dev/null
printf '\012' | cmp - "$work/byte"
printf '\007' >&3
dd bs=1 count=1 <&4 > "$work/byte" 2> /dev/null
printf '\007' | cmp - "$work/byte"
printf '\001' >&3
dd bs=1 count=1 <&4 > "$work/byte" 2> /dev/null
printf '\001' | cmp - "$work/byte"
exec 3>&-
dd bs=1 count=1 <&4 > "$work/byte" 2> /dev/null
printf '\001' | cmp - "$work/byte"
exec 4<&-
wait "$session_pid"
timeout 10 "$work/session-process" < /dev/null > "$work/program-out"
printf '\012\000' | cmp - "$work/program-out"
for name in program-session-short program-session-length program-session-zero; do
    PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
        < "$examples/$name.sigmal" > "$work/$name"
    chmod +x "$work/$name"
    status=0
    timeout 10 "$work/$name" < /dev/null > "$work/program-out" || status=$?
    test "$status" -eq 1
    test ! -s "$work/program-out"
done
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$examples/program-result.sigmal" > "$work/session-invalid"
chmod +x "$work/session-invalid"
status=0
timeout 10 "$work/session-invalid" < /dev/null > "$work/program-out" || status=$?
test "$status" -eq 1
test ! -s "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run session --startup linux \
    < "$examples/program-session-error.sigmal" > "$work/session-error"
chmod +x "$work/session-error"
status=0
timeout 10 "$work/session-error" < /dev/null \
    > "$work/program-out" 2> "$work/program-err" || status=$?
test "$status" -eq 4
test ! -s "$work/program-out"
printf '?!' | cmp - "$work/program-err"
if "$cli" x86_64-exe run session --startup linux \
    < "$examples/program-copy.sigmal" > "$work/rejected" 2> "$work/diagnostic"; then
    exit 1
fi
test ! -s "$work/rejected"
grep -Fq 'a session program needs Result (List U8) (List U8) output' "$work/diagnostic"
awk 'BEGIN { printf "a"; for (i = 0; i < 65535; i++) printf "b" }' > "$work/program-reverse-limit"
timeout 20 "$work/reverse-process" < "$work/program-reverse-limit" > "$work/program-out"
awk 'BEGIN { for (i = 0; i < 65535; i++) printf "b"; printf "a" }' | cmp - "$work/program-out"

# Compare lowering paths that select, defer, share or rebuild checked values.
for name in program-share-branch program-share-scalar-branch \
    program-stop-nested program-record-grouped-children \
    program-record-grouped-function program-word-nat-lookalike \
    program-nat-length program-list-length program-fallible-count \
    program-vec-roundtrip program-free-bind \
    program-result list-byte-state-fold program-byte-string-choice \
    program-byte-string-match program-byte-string-enum \
    program-byte-string-nested-match \
    program-byte-string-record-choice program-byte-string-nominal-record \
    program-byte-string-record-match; do
    program_source=$examples/$name.sigmal
    PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
        --unit "free=$examples/free.sigmal" < "$program_source" > "$work/diff-process"
    chmod +x "$work/diff-process"
    for bytes in '' '\000' '\001' '\002' '\0377' '\001\002\000\011' '\0377\0200\000\001'; do
        expected=0
        actual=0
        printf '%b' "$bytes" | "$cli" eval "$program_source" --unit "free=$examples/free.sigmal" \
            > "$work/reference" 2> "$work/reference-err" || expected=$?
        printf '%b' "$bytes" | timeout 10 "$work/diff-process" \
            > "$work/program-out" 2> "$work/program-err" || actual=$?
        case $expected in
            0|4) ;;
            *) cat "$work/reference-err" >&2; exit 1 ;;
        esac
        if ! test "$expected" -eq "$actual" ||
            ! cmp "$work/reference" "$work/program-out" ||
            ! cmp "$work/reference-err" "$work/program-err"; then
            printf 'pure program differs: %s, input %s\n' "$name" "$bytes" >&2
            exit 1
        fi
    done
done
echo 'Twenty native pure programs matched the checked evaluator on seven inputs each.'
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    --unit "free=$examples/free.sigmal" \
    < "$examples/program-free-reverse.sigmal" > "$work/free-reverse-process"
chmod +x "$work/free-reverse-process"
printf abc | timeout 10 "$work/free-reverse-process" > "$work/program-out"
printf dcb | cmp - "$work/program-out"
timeout 10 "$work/free-reverse-process" < /dev/null > "$work/program-out"
test ! -s "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    --unit "free=$examples/free.sigmal" \
    < "$examples/program-free-bind.sigmal" > "$work/free-bind-process"
chmod +x "$work/free-bind-process"
printf abc | timeout 10 "$work/free-bind-process" > "$work/program-out"
printf aabdc | cmp - "$work/program-out"
timeout 10 "$work/free-bind-process" < /dev/null > "$work/program-out"
test ! -s "$work/program-out"
awk 'BEGIN { for (i = 0; i < 65535; i++) printf "x" }' > "$work/program-tidy-limit"
timeout 20 "$work/program-process" < "$work/program-tidy-limit" > "$work/program-out"
{ cat "$work/program-tidy-limit"; printf '\n'; } | cmp - "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/list-byte-escape.sigmal" > "$work/escape-process"
chmod +x "$work/escape-process"
awk 'BEGIN { for (i = 0; i < 32769; i++) printf "%c", 0 }' > "$work/program-expanding"
status=0
timeout 20 "$work/escape-process" < "$work/program-expanding" > "$work/program-out" || status=$?
test "$status" -eq 3
test ! -s "$work/program-out"
awk 'BEGIN { for (i = 0; i < 65537; i++) printf "x" }' > "$work/program-too-long"
status=0
timeout 10 "$work/program-process" < "$work/program-too-long" > "$work/program-out" || status=$?
test "$status" -eq 1
test ! -s "$work/program-out"
status=0
printf x | timeout 10 sh -c 'exec "$1" >&-' test "$work/program-process" || status=$?
test "$status" -eq 1
echo 'A checked pure list program read and wrote bounded byte streams without libc.'
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/program-result.sigmal" > "$work/result-process"
chmod +x "$work/result-process"
printf ab | timeout 10 "$work/result-process" \
    > "$work/program-out" 2> "$work/program-err"
printf ab | cmp - "$work/program-out"
test ! -s "$work/program-err"
status=0
printf 'a\000b' | timeout 10 "$work/result-process" \
    > "$work/program-out" 2> "$work/program-err" || status=$?
test "$status" -eq 4
test ! -s "$work/program-out"
printf '?' | cmp - "$work/program-err"
status=0
printf 'a\000b' | timeout 10 sh -c 'exec "$1" 2>&-' test "$work/result-process" \
    > "$work/program-out" || status=$?
test "$status" -eq 1
test ! -s "$work/program-out"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/program-result-error.sigmal" > "$work/error-process"
chmod +x "$work/error-process"
status=0
timeout 10 "$work/error-process" < /dev/null \
    > "$work/program-out" 2> "$work/program-err" || status=$?
test "$status" -eq 4
test ! -s "$work/program-out"
test ! -s "$work/program-err"
awk 'BEGIN { for (i = 0; i < 32768; i++) printf "x" }' > "$work/result-limit"
awk 'BEGIN { for (i = 0; i < 65536; i++) printf "x" }' > "$work/result-expected"
status=0
timeout 60 "$work/error-process" < "$work/result-limit" \
    > "$work/program-out" 2> "$work/program-err" || status=$?
test "$status" -eq 4
test ! -s "$work/program-out"
cmp "$work/result-expected" "$work/program-err"
printf x >> "$work/result-limit"
status=0
timeout 60 "$work/error-process" < "$work/result-limit" \
    > "$work/program-out" 2> "$work/program-err" || status=$?
test "$status" -eq 3
test ! -s "$work/program-out"
test ! -s "$work/program-err"
PATH=/nonexistent "$cli" x86_64-exe run program --startup linux \
    < "$examples/program-decrease.sigmal" > "$work/decrease-process"
chmod +x "$work/decrease-process"
printf abcde | timeout 10 "$work/decrease-process" > "$work/program-out"
printf '\003' | cmp - "$work/program-out"
size=$(wc -c < "$work/program-process")
test "$size" -lt 1048576
"$cli" x86_64-exe run program --max-link-bytes "$size" --startup linux \
    < "$examples/list-byte-tidy.sigmal" > "$work/repeat"
cmp "$work/program-process" "$work/repeat"
if "$cli" x86_64-exe run program --startup linux \
    --max-link-bytes "$((size - 1))" \
    < "$examples/list-byte-tidy.sigmal" > "$work/rejected" 2> "$work/diagnostic"; then
    echo 'pure program ignored the image size limit' >&2
    exit 1
fi
test ! -s "$work/rejected"
grep -Fq 'output byte limit' "$work/diagnostic"
if "$cli" x86_64-exe other program --startup linux \
    < "$examples/list-byte-tidy.sigmal" > "$work/rejected" 2> "$work/diagnostic"; then
    echo 'pure program accepted a startup with no run export' >&2
    exit 1
fi
test ! -s "$work/rejected"
grep -Fq 'requires run' "$work/diagnostic"

reject_startup() {
    message=$1
    shift
    if "$cli" "$@" --unit "unused=$work/absent" < "$greeting" > "$work/bad" 2> "$work/err"; then
        echo "unexpected startup for $*" >&2
        exit 1
    fi
    test ! -s "$work/bad"
    grep -Fq "$message" "$work/err" || { cat "$work/err" >&2; exit 1; }
}
reject_startup 'expected --startup' x86_64-exe run 0 --startup unknown
reject_startup 'one --startup' x86_64 run 0 --startup linux
reject_startup 'one --startup' x86_64-exe run 0 --startup linux --startup qemu-pvh
reject_startup 'one --startup' x86_64-exe run 0 --startup linux --object "entry=$entry"
reject_startup 'one --startup' x86_64-exe --export run=0 --startup linux
reject_startup 'one --startup' x86_64-exe run bytes --startup linux
reject_startup 'requires run' x86_64-exe other 0 --startup linux
reject_startup 'requires run' x86_64-exe run 1 --startup qemu-pvh
reject_startup 'requires run' x86_64-exe run '->I32' --startup linux
reject_startup 'needs target-specific IR' x86_64-exe run program
reject_startup 'no objects' x86_64-exe run program --startup linux --object "entry=$entry"
reject_startup 'requires run' x86_64-exe run 0 --startup qemu-pvh --callback-u32 emitByte/1
reject_startup 'requires run' x86_64-exe run 0 --startup linux --import-u32 emitByte
reject_startup 'only supplies' x86_64-exe run 0 --startup linux --call-u32 emitByte/2
reject_startup 'only supplies' x86_64-exe run 0 --startup qemu-pvh --call 'emitByte=I32->U32'
reject_startup 'only supplies' x86_64-exe run 0 --startup linux --call-u32 other/1

PATH=/nonexistent "$cli" x86_64-exe addTwo 1 --object "entry=$entry" < "$source" > "$work/process"
run_image
size=$(wc -c < "$work/process")
"$cli" x86_64-exe addTwo 1 --object "other=$entry" --max-link-bytes "$size" \
    < "$source" > "$work/repeat"
cmp "$work/process" "$work/repeat"
"$cli" x86_64-object addTwo 1 < "$source" > "$work/saved.o"
"$cli" x86_64-exe --link-objects addTwo --object "code=$work/saved.o" --object "entry=$entry" \
    > "$work/repeat"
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

# The host handler fills its buffer with raw Linux read; Sigmal counts and repeats.
line_source=$examples/linux-line-count.sigmal
"$cc" -c "$examples/linux-line-count-entry.S" -o "$work/line-entry.o"
line_ops='U64->U64'
PATH=/nonexistent "$cli" x86_64-exe countLines "$line_ops" \
    --callback 'readChunk=->U32' --fold-u8 scan --repeat again \
    --object "entry=$work/line-entry.o" < "$line_source" > "$work/line-counter"
LC_ALL=C readelf -hlWd "$work/line-counter" > "$work/line-elf"
grep -Eq 'Type: +EXEC' "$work/line-elf"
if grep -E 'INTERP|DYNAMIC|NEEDED|GNU_STACK.*RWE' "$work/line-elf"; then
    echo 'expected a static line counter with a non-executable stack' >&2
    exit 1
fi
chmod +x "$work/line-counter"
printf 'a\nb\n' | timeout 10 "$work/line-counter" > "$work/line-out"
printf '2\n' | cmp - "$work/line-out"
timeout 10 "$work/line-counter" < /dev/null > "$work/line-out"
printf '0\n' | cmp - "$work/line-out"
awk 'BEGIN { for (i = 0; i < 5000; i++) printf "a"; printf "\n" }' |
    timeout 10 "$work/line-counter" > "$work/line-out"
printf '1\n' | cmp - "$work/line-out"
awk 'BEGIN { for (i = 0; i < 5000; i++) print "a" }' > "$work/lines"
timeout 10 "$work/line-counter" < "$work/lines" > "$work/line-out"
printf '5000\n' | cmp - "$work/line-out"
status=0
timeout 10 sh -c 'exec "$1" <&-' test "$work/line-counter" > "$work/line-out" || status=$?
test "$status" -eq 1
test ! -s "$work/line-out"
status=0
timeout 10 sh -c 'exec "$1" >&-' test "$work/line-counter" < /dev/null || status=$?
test "$status" -eq 1

"$cli" x86_64-object countLines "$line_ops" \
    --callback 'readChunk=->U32' --fold-u8 scan --repeat again \
    < "$line_source" > "$work/line-count.o"
"$cc" -std=c11 -Wall -Wextra -Werror \
    "$examples/check-linux-line-count.c" "$work/line-count.o" -o "$work/check-line-count"
"$work/check-line-count"
if "$cli" ir countLines "$line_ops" --callback 'readChunk=->U32' --fold-u8 scan \
    < "$line_source" > "$work/rejected" 2> "$work/diagnostic"; then
    echo 'line counter compiled without its repetition handler' >&2
    exit 1
fi
test ! -s "$work/rejected"
grep -Fq 'exact operation record' "$work/diagnostic"
echo 'An explicit Linux handler counted newlines across reads without libc.'
