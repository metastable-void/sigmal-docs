#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
set -eu

cli=${1:?usage: cli.sh PATH_TO_SIGMALC}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-cli.XXXXXXXX")
trap 'rm -rf "$tmp"' 0 HUP INT TERM

src=book/src/examples
printf '\377\000"' > "$tmp/raw"
printf '%s\n' '&{ ByteString; bytes; } = .std.core;' \
    'Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };' \
    'proof : Eq ByteString (.asset) b"\xff\0\"" = Eq.Refl ByteString (.asset);' \
    'bytes.length (.asset)' | "$cli" check --raw "asset=$tmp/raw"
dd if=/dev/zero of="$tmp/large-raw" bs=1024 count=1 seek=16384 2>/dev/null
printf '0' | "$cli" check --raw "asset=$tmp/large-raw"
if printf '.std.core.bytes.length (.asset)' | "$cli" check \
    --raw "asset=$tmp/large-raw" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'resolver input byte limit exceeded' "$tmp/err"
printf '.std.core.bytes.length (.asset)' | "$cli" check \
    --resolver-bytes 17825792 --raw "asset=$tmp/large-raw"
printf '\001' | dd of="$tmp/compare-a" bs=1 count=1 seek=65536 2>/dev/null
cp "$tmp/compare-a" "$tmp/compare-b"
printf '%s\n' '&{ ByteString; } = .std.core;' \
    'Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };' \
    'proof : Eq ByteString (.left) (.right) = Eq.Refl ByteString (.left);' \
    '0' > "$tmp/compare.sigmal"
"$cli" check --raw "left=$tmp/compare-a" --raw "right=$tmp/compare-b" \
    < "$tmp/compare.sigmal"
printf '\002' | dd of="$tmp/compare-b" bs=1 count=1 seek=65536 conv=notrunc 2>/dev/null
if "$cli" check --raw "left=$tmp/compare-a" --raw "right=$tmp/compare-b" \
    < "$tmp/compare.sigmal" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'expression does not have the expected type' "$tmp/err"
if printf '0' | "$cli" check --resolver-bytes 0 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'resolver byte allowance must be positive' "$tmp/err"
if printf '0' | "$cli" check --resolver-bytes 1 --resolver-bytes 2 \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'duplicate resolver byte allowance' "$tmp/err"
: > "$tmp/empty-raw"
printf '.std.core.bytes.length (.asset)' | "$cli" check --raw "asset=$tmp/empty-raw"
mkfifo "$tmp/raw-fifo"
printf 'abc' > "$tmp/raw-fifo" &
writer=$!
printf '.std.core.bytes.length (.asset)' | "$cli" check --raw "asset=$tmp/raw-fifo"
wait "$writer"
if printf '.asset' | "$cli" check --unit "asset=$tmp/raw" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'invalid UTF-8' "$tmp/err"
if printf '0' | "$cli" check --check-nodes 1 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'term limit exceeded' "$tmp/err"
if printf '0' | "$cli" check --check-steps 1 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'checking step limit exceeded' "$tmp/err"
if printf '0' | "$cli" interface --check-steps 1 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'checking step limit exceeded' "$tmp/err"
printf '0' | "$cli" interface --check-steps 100000 > "$tmp/out" 2> "$tmp/err"
test -s "$tmp/out" && test ! -s "$tmp/err"
if printf '0' | "$cli" check --check-nodes 0 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'check allowance must be positive' "$tmp/err"
if printf '0' | "$cli" check --check-steps 1 --check-steps 2 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'duplicate check allowance' "$tmp/err"
printf 'ab' | "$cli" eval "$src/program-result.sigmal" > "$tmp/out" 2> "$tmp/err"
printf 'ab' | cmp - "$tmp/out"
test ! -s "$tmp/err"
awk 'BEGIN { for (i = 0; i < 60000; i++) printf "a" }' > "$tmp/large-input"
if "$cli" eval "$src/program-list-length.sigmal" < "$tmp/large-input" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'term limit exceeded' "$tmp/err"
if "$cli" eval "$src/program-list-length.sigmal" --check-nodes 500000 \
    < "$tmp/large-input" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'checking step limit exceeded' "$tmp/err"
"$cli" eval "$src/program-list-length.sigmal" --check-nodes 500000 --check-steps 10000000 \
    < "$tmp/large-input" > "$tmp/out" 2> "$tmp/err"
printf '\140\352' | cmp - "$tmp/out"
test ! -s "$tmp/err"
status=0
printf 'a\000b' | "$cli" eval "$src/program-result.sigmal" > "$tmp/out" 2> "$tmp/err" || status=$?
test "$status" -eq 4
test ! -s "$tmp/out"
printf '?' | cmp - "$tmp/err"
printf 'abc' | "$cli" eval "$src/program-free-bind.sigmal" \
    --unit "free=$src/free.sigmal" > "$tmp/out" 2> "$tmp/err"
printf 'aabdc' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf ab | "$cli" eval "$src/program-owned-byte.sigmal" \
    --unit "handles=$src/handles.sigmal" > "$tmp/out" 2> "$tmp/err"
printf bb | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '\001\002\377' | "$cli" eval "$src/program-word-argument.sigmal" \
    --word 1 > "$tmp/out" 2> "$tmp/err"
printf '\002\003\000' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '\170' | "$cli" eval "$src/program-two-words.sigmal" \
    --word 305419896 --word 36984440 > "$tmp/out" 2> "$tmp/err"
printf '\020\170' | cmp - "$tmp/out"
printf '\170' | "$cli" eval "$src/program-two-words.sigmal" \
    --word 36984440 --word 305419896 > "$tmp/out" 2> "$tmp/err"
printf '\360\170' | cmp - "$tmp/out"
printf aaaaaaaaaaaaaaaaaaaa | "$cli" eval "$src/list-byte-keyed.sigmal" \
    --word 98 --word 0 > "$tmp/out" 2> "$tmp/err"
printf 'aaaaaaaaaaaaaaaaaaaa\024' | cmp - "$tmp/out"
test ! -s "$tmp/err"
if printf '\001' | "$cli" eval "$src/program-word-argument.sigmal" \
    --word 1 --word 2 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'a pure program needs the requested U32 arguments' "$tmp/err"
if printf '\001' | "$cli" eval "$src/program-word-argument.sigmal" \
    --word 4294967296 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'word exceeds U32' "$tmp/err"
if printf '\001' | "$cli" eval "$src/program-word-argument.sigmal" \
    --word '' > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'expected a decimal U32 after --word' "$tmp/err"
sed 's/pass moved/pass h/' "$src/program-owned-byte.sigmal" > "$tmp/moved.sigmal"
if printf ab | "$cli" eval "$tmp/moved.sigmal" \
    --unit "handles=$src/handles.sigmal" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'moved handle' "$tmp/err"
"$cli" prove < "$src/program-reverse.sigmal" > "$tmp/reverse-proof"
printf '.p' > "$tmp/import.sigmal"
printf '\007\001\011' | "$cli" eval "$tmp/import.sigmal" \
    --portable "p=$tmp/reverse-proof" > "$tmp/out" 2> "$tmp/err"
printf '\011\001\007' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '&{ List; } = .std.core; &{ U8; } = .machine; List U8 -> List U8' > "$tmp/claim"
printf '\007\001\011' | "$cli" eval "$tmp/import.sigmal" \
    --unit "p=$tmp/claim" --evidence "p=$tmp/reverse-proof" > "$tmp/out" 2> "$tmp/err"
printf '\011\001\007' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '&{ List; Nat; } = .std.core; &{ U8; } = .machine; List U8 -> Nat' > "$tmp/claim"
if "$cli" eval "$tmp/import.sigmal" --unit "p=$tmp/claim" \
    --evidence "p=$tmp/reverse-proof" < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'proof claim differs from the requested type' "$tmp/err"
"$cli" prove < "$src/program-stateful-session.sigmal" > "$tmp/session-proof"
printf '\007' | "$cli" session "$tmp/import.sigmal" \
    --portable "p=$tmp/session-proof" > "$tmp/out" 2> "$tmp/err"
printf '\012\007\007' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '\007\001\011' | "$cli" session "$src/program-stateful-session.sigmal" \
    > "$tmp/out" 2> "$tmp/err"
printf '\012\007\001\011\011' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '\007\001\011' | "$cli" session "$src/program-retained-session.sigmal" \
    > "$tmp/out" 2> "$tmp/err"
printf '\012\007\001\011\011' | cmp - "$tmp/out"
test ! -s "$tmp/err"
"$cli" session "$src/program-retained-session.sigmal" \
    < /dev/null > "$tmp/out" 2> "$tmp/err"
printf '\012\000' | cmp - "$tmp/out"
test ! -s "$tmp/err"
status=0
printf '\377' | "$cli" session "$src/program-retained-session.sigmal" \
    > "$tmp/out" 2> "$tmp/err" || status=$?
test "$status" -eq 4
printf '\012' | cmp - "$tmp/out"
printf '\377' | cmp - "$tmp/err"
sed 's/List.Cons U8 request nil/List.Cons U8 request (List.Cons U8 9 nil)/' \
    "$src/program-retained-session.sigmal" > "$tmp/retained-trailing.sigmal"
if "$cli" session "$tmp/retained-trailing.sigmal" \
    < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'retained session request has trailing bytes' "$tmp/err"
sed 's/Nil => done state;/Nil => ask state 10;/' \
    "$src/program-retained-session.sigmal" > "$tmp/retained-after-eof.sigmal"
if "$cli" session "$tmp/retained-after-eof.sigmal" \
    < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
printf '\012' | cmp - "$tmp/out"
grep -Fq 'session requested input after EOF' "$tmp/err"
printf '\000\377' | "$cli" session "$src/program-stateful-session.sigmal" \
    > "$tmp/out" 2> "$tmp/err"
printf '\012\000\377\377' | cmp - "$tmp/out"
test ! -s "$tmp/err"
printf '\177' | "$cli" session "$src/program-session-wide.sigmal" \
    > "$tmp/out" 2> "$tmp/err"
awk 'BEGIN { for (i = 0; i < 256; i++) printf "%c", 42; printf "%c%c%c", 127, 11, 22 }' |
    cmp - "$tmp/out"
test ! -s "$tmp/err"
mkfifo "$tmp/session-in" "$tmp/session-out"
timeout 10 "$cli" session "$src/program-stateful-session.sigmal" \
    < "$tmp/session-in" > "$tmp/session-out" &
session_pid=$!
exec 3>"$tmp/session-in"
exec 4<"$tmp/session-out"
dd bs=1 count=1 <&4 > "$tmp/byte" 2> /dev/null
printf '\012' | cmp - "$tmp/byte"
printf '\007' >&3
dd bs=1 count=1 <&4 > "$tmp/byte" 2> /dev/null
printf '\007' | cmp - "$tmp/byte"
printf '\001' >&3
dd bs=1 count=1 <&4 > "$tmp/byte" 2> /dev/null
printf '\001' | cmp - "$tmp/byte"
exec 3>&-
dd bs=1 count=1 <&4 > "$tmp/byte" 2> /dev/null
printf '\001' | cmp - "$tmp/byte"
exec 4<&-
wait "$session_pid"
"$cli" session "$src/program-stateful-session.sigmal" \
    < /dev/null > "$tmp/out" 2> "$tmp/err"
printf '\012\000' | cmp - "$tmp/out"
test ! -s "$tmp/err"
for name in program-session-short program-session-length program-session-zero; do
    status=0
    "$cli" session "$src/$name.sigmal" < /dev/null \
        > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" -eq 1
    test ! -s "$tmp/out"
    case "$name" in
        program-session-short) message='session request needs a two-byte length' ;;
        program-session-length) message='session request length exceeds its frame' ;;
        program-session-zero) message='session requested input after EOF' ;;
    esac
    grep -Fq "$message" "$tmp/err"
done
status=0
"$cli" session "$src/program-result.sigmal" < /dev/null > "$tmp/out" 2> "$tmp/err" || status=$?
test "$status" -eq 1
test ! -s "$tmp/out"
grep -Fq 'session program needs a 0 or 1 result tag' "$tmp/err"
status=0
"$cli" session "$src/program-session-error.sigmal" < /dev/null \
    > "$tmp/out" 2> "$tmp/err" || status=$?
test "$status" -eq 4
test ! -s "$tmp/out"
printf '?!' | cmp - "$tmp/err"
if "$cli" session "$src/program-copy.sigmal" < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'a session program needs Result (List U8) (List U8) output' "$tmp/err"
if "$cli" x86_64-ir run session < "$src/program-result.sigmal" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'a session needs x86-64 Linux executable startup' "$tmp/err"
printf '\\ (n : .std.core.Nat) -> .std.core.Nat = n\n' > "$tmp/not-list"
if "$cli" eval "$tmp/not-list" < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq "$tmp/not-list: a pure byte-list program needs List U8 input" "$tmp/err"
if [ -c /dev/full ]; then
    if printf 'ab' | "$cli" eval "$src/program-result.sigmal" > /dev/full 2> "$tmp/err"; then
        exit 1
    fi
    grep -Fq 'sigmalc:' "$tmp/err"
fi
status=0
dd if=/dev/zero bs=65537 count=1 2>/dev/null |
    "$cli" eval "$src/program-copy.sigmal" > "$tmp/out" 2> "$tmp/err" || status=$?
test "$status" -eq 1
test ! -s "$tmp/out"
grep -Fq 'program input exceeds 65536 bytes' "$tmp/err"
for target in x86_64-ir wasm32-ir windows-x86_64-ir; do
    "$cli" "$target" runtimePlus1 'Nat->Nat' \
        < "$src/runtime-nat-plus1.sigmal" > "$tmp/runtime-nat.ll"
    grep -Fq 'define i32 @runtimePlus1(ptr %input' "$tmp/runtime-nat.ll"
    "$cli" "$target" runtimeAdd 'Nat,Nat->Nat' \
        < "$src/runtime-nat-add.sigmal" > "$tmp/runtime-nat-two.ll"
    grep -Fq 'define i32 @runtimeAdd(ptr %a' "$tmp/runtime-nat-two.ll"
done
"$cli" aarch64-ir answer 0 < "$src/answer.sigmal" > "$tmp/answer-aarch64.ll"
grep -Fq 'define i32 @answer()' "$tmp/answer-aarch64.ll"
printf '\\ (x : .machine.U8) -> .machine.U8 = x\n' |
    "$cli" aarch64-ir identity 'U8->U8' > "$tmp/narrow-aarch64.ll"
grep -Fq 'define i8 @identity(i8 %arg0)' "$tmp/narrow-aarch64.ll"
if grep -Eq 'zeroext|signext' "$tmp/narrow-aarch64.ll"; then exit 1; fi
if "$cli" ir runtimePlus1 'Nat->Nat' \
    < "$src/runtime-nat-plus1.sigmal" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
test -s "$tmp/err"
if "$cli" x86_64-ir runtimePlus1 'Nat->Nat' --import-u32 read \
    < "$src/runtime-nat-plus1.sigmal" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
"$cli" ir forward 1 --unit "handles=$src/handles.sigmal" < "$src/forward-handle.sigmal" > "$tmp/forward"
grep -Fq 'ret i32 %arg0' "$tmp/forward"
sed 's/pass moved/pass h/' "$src/forward-handle.sigmal" > "$tmp/moved"
if "$cli" check --unit "handles=$src/handles.sigmal" < "$tmp/moved" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'use of a moved handle' "$tmp/err"
grep -Eq '^sigmalc: <stdin>:[0-9]+:[0-9]+: use of a moved handle' "$tmp/err"
printf 'α = 1;\r\nβ = missing; β\n' > "$tmp/bad-location"
if "$cli" check < "$tmp/bad-location" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq '<stdin>:2:6: unbound name "missing"' "$tmp/err"
printf 'value = missing; value\n' > "$tmp/bad-unit"
printf '.bad\n' > "$tmp/import-bad"
if "$cli" check --unit "bad=$tmp/bad-unit" < "$tmp/import-bad" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq "$tmp/bad-unit:1:9: unbound name \"missing\"" "$tmp/err"

sites=$src/nominal-sites.sigmal
"$cli" interface < "$sites" > "$tmp/sites"
printf '%s\n' 'x : .p.shared.first = &{ value = 42; }; y : .p.shared.second = x; y.value' > "$tmp/use"
"$cli" prove --unit "p=$sites" --interface "p=$tmp/sites" < "$tmp/use" > "$tmp/result"
printf '42' | "$cli" prove | cmp - "$tmp/result"
if "$cli" prove --unit "p=$sites" --interface "p=$tmp/result" \
    < "$tmp/use" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'p (interface):0..' "$tmp/err"

"$cli" prove < "$src/twice.sigmal" > "$tmp/twice.cbor"
"$cli" ir addTwo 1 --evidence "twice=$tmp/twice.cbor" --unit "twice=$src/twice-claim.sigmal" \
    < "$src/twice-client.sigmal" > "$tmp/import"
"$cli" ir addTwo 1 < "$src/add-two.sigmal" > "$tmp/direct"
cmp "$tmp/import" "$tmp/direct"
"$cli" ir addTwo 1 --portable "twice=$tmp/twice.cbor" \
    < "$src/twice-client.sigmal" > "$tmp/portable"
cmp "$tmp/portable" "$tmp/direct"
printf '%s\n' 'Id = &@{} { value : .machine.U32; }; x : Id = &{ value = 1; }; .twice 0 (.machine.U32) (.machine.wrapAdd x.value)' > "$tmp/inc"
set -- --unit "twice=$src/twice-claim.sigmal" --evidence "twice=$tmp/twice.cbor"
"$cli" interface "$@" < "$tmp/inc" > "$tmp/inc.cbor"
printf '.inc' | "$cli" ir addTwo 1 "$@" --unit "inc=$tmp/inc" --interface "inc=$tmp/inc.cbor" > "$tmp/brand"
cmp "$tmp/brand" "$tmp/direct"
if "$cli" check --unit "twice=$src/identity-claim.sigmal" --evidence "twice=$tmp/twice.cbor" \
    < "$src/twice-client.sigmal" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'twice (evidence):0..' "$tmp/err"

digest=2dab2175bff1a4bac440acd006391760a839366394d82ef52455e474f54f87b5
"$cli" prove-library < "$src/twice.sigmal" > "$tmp/library"
"$cli" proof-reference "$src/twice-claim.sigmal" < "$tmp/library" > "$tmp/ref"
"$cli" replay "$src/twice-claim.sigmal" --package "$digest=$tmp/library" < "$tmp/ref"
if "$cli" proof-reference "$src/identity-claim.sigmal" < "$tmp/library" > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
test ! -s "$tmp/out"
grep -Fq 'proof claim differs' "$tmp/err"
grep -Fq '<proof>:0..' "$tmp/err"
printf '42\n' > "$tmp/not-type.sigmal"
if "$cli" proof-reference "$tmp/not-type.sigmal" < "$tmp/library" > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
test ! -s "$tmp/out"
grep -Fq "$tmp/not-type.sigmal: the requested claim must be a type" "$tmp/err"

api=book/src/examples/arithmetic-exports.sigmal
"$cli" ir --export answer=0 --export add=2 --export 'echo=I8->I8' < "$api" > "$tmp/fields"
test "$(grep -c '^define ' "$tmp/fields")" -eq 3
grep -Fq 'ret i32 42' "$tmp/fields"
grep -Fq 'define signext i8 @echo(i8 signext %arg0)' "$tmp/fields"
for target in x86_64-ir wasm32-ir windows-x86_64-ir; do
    "$cli" "$target" --export 'bump=Nat->Nat' --export 'left=Nat,Nat->Nat' \
        < "$src/runtime-nat-record.sigmal" > "$tmp/nat-fields"
    test "$(grep -c '^define i32 @' "$tmp/nat-fields")" -eq 2
done
if "$cli" ir --export 'bump=Nat->Nat' < "$src/runtime-nat-record.sigmal" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'target-specific IR' "$tmp/err"
for bad in answer=0 missing=0 add=1 'echo=U8->I8' 'echo=I8->U8' echo=65 echo=bytes echo; do
    if "$cli" ir --export answer=0 --export "$bad" < "$api" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    test -s "$tmp/err"
done
for bad in --import-u32 --load-u8 --object; do
    if "$cli" ir --export answer=0 "$bad" 'rejected' < "$api" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
done

folds=book/src/examples/checksum-exports.sigmal
if "$cli" ir --export combine=2 --export sum=bytes < "$folds" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -q 'target-specific IR' "$tmp/err"
for bad in update=bytes update=bytes/ update=bytes/63 update=bytes/2 combine=bytes sum=0 sum=bytes memory=bytes main=bytes; do
    if "$cli" wasm32-ir --export sum=bytes --export "$bad" < "$folds" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    test -s "$tmp/err"
done

# Resolve conflicts before reading the source or delivering any IR.
if "$cli" ir --export peek=1 --call-u32 report/1 --export poke=1 --call 'report=U32->I32' \
    < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -q 'conflicting signatures.*report' "$tmp/err"
test ! -s "$tmp/out"
if "$cli" wasm32-ir --export sum=bytes --load-u8 access \
    < "$folds" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -q 'byte fold cannot take operation bindings' "$tmp/err"
test ! -s "$tmp/out"

# Invalid parameter tags must fail even when the source itself is unusable.
(
    for kind in export record call callback; do
        case $kind in
            export) set -- run 'Unit->Unit' ;;
            record) set -- --export 'run=Unit->Unit' ;;
            *) set -- run '->Unit' "--$kind" 'flush=Unit->Unit' ;;
        esac
        if "$cli" ir "$@" < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
        test ! -s "$tmp/out"
        grep -q 'Unit is only valid as a result' "$tmp/err"
    done
)

"$cli" check < book/src/examples/low-bits-proof.sigmal

# Check the trace for an arbitrary foreign reply, including the call count.
(
    src=book/src/examples
    printf 'n : .api.U32 = 100; n' > "$tmp/bias"
    set -- --unit "api=$src/revision-api.sigmal" --unit "bias=$tmp/bias" \
        --unit "trace=$src/revision-trace.sigmal"
    "$cli" prove "$@" --unit "entry=$src/revision-entry.sigmal" < "$src/revision-proof.sigmal" > "$tmp/all"
    "$cli" replay "$src/revision-claim.sigmal" "$@" --unit "entry=$src/revision-entry.sigmal" \
        --unit "answer=$src/revision-answer.sigmal" < "$tmp/all"
    sed 's/combine bias x/combine bias bias/' "$src/revision-entry.sigmal" > "$tmp/ignore"
    if "$cli" check "$@" --unit "entry=$tmp/ignore" < "$src/revision-proof.sigmal" \
        > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    grep -Fq 'expression does not have the expected type' "$tmp/err"
)
"$cli" ir addTwo 1 < book/src/examples/low-bits-add.sigmal > "$tmp/bits"
"$cli" ir addTwo 1 < book/src/examples/add-two.sigmal > "$tmp/add"
cmp "$tmp/bits" "$tmp/add"

"$cli" ir addTwo 1 < book/src/examples/inspected-field.sigmal > "$tmp/step"
cmp "$tmp/step" "$tmp/add"
sample=book/src/examples/inferred-reading.sigmal
"$cli" ir readSample 1 < "$sample" > "$tmp/sample.ll"
sed 's/value = /value : U8 = /; s/keep _/keep U8/g' "$sample" |
    "$cli" ir readSample 1 > "$tmp/explicit.ll"
cmp "$tmp/sample.ll" "$tmp/explicit.ll"
sed 's/keep _ 42/keep _ 256/' "$sample" > "$tmp/bad-sample"
if "$cli" check < "$tmp/bad-sample" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'literal exceeds U8' "$tmp/err"

"$cli" check < book/src/examples/inspected-default.sigmal
sed 's/_ (Bool) = Bool.True/_ (Bool) = Bool.False/' book/src/examples/inspected-default.sigmal > "$tmp/mismatch"
if "$cli" check < "$tmp/mismatch" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'does not have the expected type' "$tmp/err"

"$cli" check --unit add=book/src/examples/narrow-add.sigmal < book/src/examples/narrow-add-proof.sigmal

pack=book/src/examples/closed-identity.cbor
claim=book/src/examples/identity-claim.sigmal
printf 'missing\n' > "$tmp/bad-claim"
if "$cli" replay "$tmp/bad-claim" < "$pack" 2> "$tmp/err"; then exit 1; fi
grep -Fq "$tmp/bad-claim:1:1: unbound name \"missing\"" "$tmp/err"
printf 'garbage' > "$tmp/bad-package"
if "$cli" replay "$claim" < "$tmp/bad-package" 2> "$tmp/err"; then exit 1; fi
grep -Fq '<proof>:0..7:' "$tmp/err"
"$cli" replay "$claim" < "$pack" > "$tmp/out" 2> "$tmp/err"
test ! -s "$tmp/out"
test ! -s "$tmp/err"
printf '.claim\n' > "$tmp/request"
"$cli" replay "$tmp/request" --unit "claim=$claim" < "$pack"
theorem=book/src/examples/closed-identity.sigmal
"$cli" prove < "$theorem" > "$tmp/proof"
printf '.theorem\n' | "$cli" prove --unit "theorem=$theorem" > "$tmp/other"
cmp "$tmp/proof" "$tmp/other"
"$cli" replay "$claim" < "$tmp/proof"

# The byte just past the limit must trigger an error, even if dropping
# it leaves a complete unit. No command may return a partial proof.
printf '%1048576s' '.theorem' > "$tmp/limit"
"$cli" prove --unit "theorem=$theorem" < "$tmp/limit" > "$tmp/other"
cmp "$tmp/proof" "$tmp/other"
printf ' ' >> "$tmp/limit"
reject_large() {
    expected=$1
    shift
    if "$cli" "$@" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    grep -Fq "$expected" "$tmp/err"
}
reject_large 'source byte limit exceeded' prove --unit "theorem=$theorem" < "$tmp/limit"
reject_large 'big:0..0: source byte limit exceeded' check --unit "big=$tmp/limit" < /dev/null
reject_large 'source byte limit exceeded' replay "$tmp/limit" < "$pack"
reject_large '<proof>:0..1048577: package byte limit exceeded' replay "$claim" < "$tmp/limit"
reject_large '<proof>:0..1048577: package byte limit exceeded' proof-reference "$claim" < "$tmp/limit"

printf 'x = 7;%1048576sx' '' > "$tmp/large-unit"
reject_large 'big:0..0: source byte limit exceeded' check --unit "big=$tmp/large-unit" < /dev/null
printf '.big' | "$cli" prove --source-bytes 1100000 --unit "big=$tmp/large-unit" > "$tmp/large-proof"
printf '.std.core.Nat' > "$tmp/large-claim"
"$cli" replay "$tmp/large-claim" --source-bytes 1100000 \
    --unit "big=$tmp/large-unit" < "$tmp/large-proof"
printf '.std.core.Nat%65536s' '' > "$tmp/large-type-unit"
printf '.big%65536s' '' > "$tmp/large-type-claim"
printf '42' | "$cli" prove > "$tmp/nat-proof"
"$cli" replay "$tmp/large-type-claim" --unit "big=$tmp/large-type-unit" \
    < "$tmp/nat-proof"
printf '%65535s\r\nvalue = missing; value\n' '' > "$tmp/large-bad-unit"
if printf '.bad' | "$cli" check --unit "bad=$tmp/large-bad-unit" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq "$tmp/large-bad-unit:2:9: unbound name \"missing\"" "$tmp/err"
if "$cli" eval "$tmp/large-bad-unit" < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq "$tmp/large-bad-unit:2:9: unbound name \"missing\"" "$tmp/err"
if printf '.big' | "$cli" check --source-bytes 1100000 --resolver-bytes 1 \
    --unit "big=$tmp/large-unit" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'resolver input byte limit exceeded' "$tmp/err"
printf '7' | "$cli" check --source-bytes 1100000 --resolver-bytes 1 \
    --unit "big=$tmp/large-unit"
if printf '7' | "$cli" check --unit "big=$theorem" --unit "big=$theorem" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'duplicate resolver key' "$tmp/err"
if printf '7' | "$cli" check --unit "std=$theorem" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'reserved resolver key' "$tmp/err"
if printf '7' | "$cli" check --evidence "missing=$tmp/large-proof" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'unit evidence requires a claim source' "$tmp/err"
if printf '7' | "$cli" check --unit "big=$theorem" --portable "big=$tmp/large-proof" \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'value unit cannot also have producer source' "$tmp/err"
reject_large 'source byte allowance must be positive' check --source-bytes 0 < /dev/null
reject_large 'duplicate source byte allowance' check --source-bytes 100 --source-bytes 200 < /dev/null

pred=book/src/examples/predecessor-claim.sigmal
"$cli" prove < book/src/examples/predecessor-proof.sigmal > "$tmp/pred"
"$cli" replay "$pred" < "$tmp/pred"
sed 's/Next k => k;/Next k => N.Zero;/' "$pred" > "$tmp/all-zero"
if "$cli" replay "$tmp/all-zero" < "$tmp/pred" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"

length=book/src/examples/computed-length-claim.sigmal
"$cli" prove < book/src/examples/computed-length.sigmal > "$tmp/length"
"$cli" replay "$length" < "$tmp/length"
sed 's/-> Vec A (f n)$/-> Vec A (f m)/' "$length" > "$tmp/unchanged"
if "$cli" replay "$tmp/unchanged" < "$tmp/length" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"

lengths=book/src/examples/dependent-lengths-claim.sigmal
"$cli" prove < book/src/examples/dependent-lengths.sigmal > "$tmp/pair"
"$cli" replay "$lengths" < "$tmp/pair"
sed 's/width n first/width m xs/' "$lengths" > "$tmp/old-length"
if "$cli" replay "$tmp/old-length" < "$tmp/pair" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"

carry=book/src/examples/dependent-lengths.sigmal
payload=book/src/examples/dependent-lengths-client.sigmal
"$cli" ir sum 2 --unit "carry=$carry" < "$payload" > "$tmp/sum"
printf '.machine.wrapAdd\n' | "$cli" ir sum 2 > "$tmp/plain"
cmp "$tmp/sum" "$tmp/plain"
sed 's/zero 2 nil/zero 1 nil/' "$payload" > "$tmp/short-header"
if "$cli" check --unit "carry=$carry" < "$tmp/short-header" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'does not have the expected type' "$tmp/err"

repack=book/src/examples/repack.sigmal
request=book/src/examples/repack-claim.sigmal
"$cli" prove < "$repack" > "$tmp/repacked"
"$cli" replay "$request" < "$tmp/repacked"
sed 's/G n first/G m packet.header/' "$request" > "$tmp/old-payload"
if "$cli" replay "$tmp/old-payload" < "$tmp/repacked" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"

lookup=book/src/examples/repack-lookup.sigmal
"$cli" ir read 3 --unit "repack=$repack" < "$lookup" > "$tmp/read"
"$cli" ir read 3 < book/src/examples/vector-lookup-word.sigmal > "$tmp/direct-lookup"
cmp "$tmp/read" "$tmp/direct-lookup"
sed 's/payload = i;/payload = Fin.First 2;/' "$lookup" > "$tmp/wrong-position"
if "$cli" check --unit "repack=$repack" < "$tmp/wrong-position" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'does not have the expected type' "$tmp/err"

copy=book/src/examples/captured-list.sigmal
"$cli" prove < "$copy" > "$tmp/copy"
"$cli" replay book/src/examples/captured-list-claim.sigmal < "$tmp/copy"
if "$cli" replay "$claim" < "$tmp/copy" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"
"$cli" ir addTwo 1 --unit "copy=$copy" < book/src/examples/captured-list-client.sigmal > "$tmp/copied"
"$cli" ir addTwo 1 < book/src/examples/add-two.sigmal > "$tmp/direct"
cmp "$tmp/copied" "$tmp/direct"

law=book/src/examples/captured-list-law-claim.sigmal
"$cli" prove --unit "copy=$copy" < book/src/examples/captured-list-law.sigmal > "$tmp/law"
"$cli" replay "$law" --unit "copy=$copy" < "$tmp/law"
# Keeping just the first element passes the type check but changes the claim.
sed 's/(copy A rest)/((make A).Empty)/' "$copy" > "$tmp/drop"
printf 'copy : .signature = .drop; copy\n' | "$cli" check \
    --unit signature=book/src/examples/captured-list-claim.sigmal --unit "drop=$tmp/drop"
if "$cli" replay "$law" --unit "copy=$tmp/drop" < "$tmp/law" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"

"$cli" prove < book/src/examples/zero-left.sigmal > "$tmp/zero"
"$cli" replay book/src/examples/zero-left-claim.sigmal < "$tmp/zero"
printf '42\n' | "$cli" prove > "$tmp/nat"
printf '.std.core.Nat\n' > "$tmp/type"
"$cli" replay "$tmp/type" < "$tmp/nat"
printf 'n : .machine.U32 = 42; n\n' | "$cli" prove > "$tmp/word"
printf '.machine.U32\n' > "$tmp/type"
"$cli" replay "$tmp/type" < "$tmp/word"
if "$cli" replay "$tmp/type" < "$tmp/nat" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs' "$tmp/err"
printf '.machine.U32 -> .machine.U32' > "$tmp/word-type"
"$cli" prove-library < book/src/examples/add-two.sigmal > "$tmp/add"
printf '.add' | "$cli" ir addTwo 1 --unit "add=$tmp/word-type" --evidence "add=$tmp/add" > "$tmp/added"
"$cli" ir addTwo 1 < book/src/examples/add-two.sigmal > "$tmp/direct"
cmp "$tmp/added" "$tmp/direct"
if printf '.machine.foldBytes\n' |
    "$cli" prove > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'proof export needs a checked profile expansion' "$tmp/err"
client=book/src/examples/identity-client.cbor
library=book/src/examples/identity-library.cbor
digest=1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18
"$cli" replay "$tmp/request" --unit "claim=$claim" --package "$digest=$library" < "$client"
consumer=book/src/examples/imported-identity.sigmal
"$cli" ir addTwo 1 --unit "theorem=$theorem" < "$consumer" > "$tmp/plain"
"$cli" ir addTwo 1 --unit "theorem=$claim" --evidence "theorem=$client" \
    --package "$digest=$library" < "$consumer" > "$tmp/split"
cmp "$tmp/plain" "$tmp/split"
printf '.theorem\n' | "$cli" prove --unit "theorem=$claim" --evidence "theorem=$client" \
    --package "$digest=$library" > "$tmp/closed"
cmp "$tmp/proof" "$tmp/closed"
if "$cli" check --unit "theorem=$claim" --evidence "theorem=$client" \
    < "$consumer" 2> "$tmp/err"; then exit 1; fi
grep -Fq "missing proof import $digest" "$tmp/err"
if "$cli" check --package "$digest=$library" < "$consumer" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'requires replay, --evidence or --portable' "$tmp/err"
if "$cli" ir addTwo 1 --unit "theorem=$claim" --evidence "theorem=$client" \
    --package "$digest=$pack" < "$consumer" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'theorem (evidence)' "$tmp/err"
grep -Fq 'digest differs' "$tmp/err"
"$cli" check --unit "theorem=$claim" --evidence "theorem=$client" \
    --package "$digest=$tmp/no-such-file" < /dev/null
if "$cli" replay "$claim" < "$client" 2> "$tmp/err"; then exit 1; fi
grep -Fq "missing proof import $digest" "$tmp/err"
if "$cli" replay "$claim" --package "$digest=$pack" < "$client" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'digest differs' "$tmp/err"
if "$cli" replay "$claim" --package "$digest=$library" --package "$digest=$library" < "$client" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'duplicate proof package digest' "$tmp/err"
if "$cli" replay "$claim" --package "aa=$library" < "$client" 2> "$tmp/err"; then exit 1; fi
grep -Fq '64 hex digits' "$tmp/err"
sed 's/^Same Unary Unary.Zero Unary.Zero$/Same Unary Unary.Zero (Unary.Next Unary.Zero)/' "$claim" > "$tmp/wrong"
if "$cli" replay "$tmp/wrong" < "$pack" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq '<proof>:0..195: proof claim differs from the requested type' "$tmp/err"
if "$cli" replay "$tmp/wrong" < "$tmp/proof" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'proof claim differs from the requested type' "$tmp/err"

"$cli" check --unit id=book/src/examples/level-identity.sigmal \
    --unit api=book/src/examples/level-api.sigmal \
    < book/src/examples/level-client.sigmal > "$tmp/out" 2> "$tmp/err"
test ! -s "$tmp/out"
test ! -s "$tmp/err"

"$cli" ir answer 0 < book/src/examples/answer.sigmal > "$tmp/out" 2> "$tmp/err"
grep -q 'define .*@answer(' "$tmp/out"
"$cli" ir answer 0 --unit numbers=book/src/examples/nat-profile.sigmal \
    --unit flags=book/src/examples/bool-unit-profile.sigmal \
    < book/src/examples/base-profile-client.sigmal > "$tmp/base.ll"
cmp "$tmp/out" "$tmp/base.ll"
test ! -s "$tmp/err"

wire=book/src/examples/c-string.sigmal
"$cli" check --unit "wire=$wire" < book/src/examples/c-string-proof.sigmal
"$cli" ir chooseByte 1 --unit "wire=$wire" < book/src/examples/c-string-choice.sigmal > "$tmp/c-choice.ll"
"$cli" ir chooseByte 1 < book/src/examples/byte-choice.sigmal > "$tmp/choice.ll"
cmp "$tmp/c-choice.ll" "$tmp/choice.ll"
"$cli" check < book/src/examples/text-proof.sigmal
"$cli" ir chooseByte 1 < book/src/examples/text-choice.sigmal > "$tmp/text-choice.ll"
cmp "$tmp/text-choice.ll" "$tmp/choice.ll"
"$cli" check < book/src/examples/symbol-proof.sigmal
"$cli" ir chooseByte 1 < book/src/examples/symbol-choice.sigmal > "$tmp/symbol-choice.ll"
cmp "$tmp/symbol-choice.ll" "$tmp/choice.ll"
"$cli" check < book/src/examples/byte-string-proof.sigmal
"$cli" check < book/src/examples/byte-tag.sigmal
"$cli" ir answer 0 < book/src/examples/byte-packet.sigmal > "$tmp/packet-answer.ll"
cmp "$tmp/out" "$tmp/packet-answer.ll"
for reader in constructor-default inferred-subject adjacent-lengths; do
    "$cli" ir answer 0 < "book/src/examples/$reader.sigmal" > "$tmp/reader.ll"
    cmp "$tmp/out" "$tmp/reader.ll"
done

sed 's/receive xs ys/receive ys xs/' book/src/examples/adjacent-lengths.sigmal > "$tmp/swapped"
if "$cli" check < "$tmp/swapped" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'does not have the expected type' "$tmp/err"

sed '/^pair = /,$d' book/src/examples/inferred-subject.sigmal > "$tmp/second.sigmal"
cat >> "$tmp/second.sigmal" <<'EOF'
\ (first : U32) (second : U32) -> U32 = {
    pair = Vec.Cons U32 1 first (Vec.Cons U32 0 second (Vec.Nil U32));
    ^ read U32 1 pair { Cons _ x _ => x; }
}
EOF
"$cli" ir second 2 < "$tmp/second.sigmal" > "$tmp/second.ll"
printf '%s\n' '\ (x : .machine.U32) (y : .machine.U32) -> .machine.U32 = y' |
    "$cli" ir second 2 > "$tmp/direct.ll"
cmp "$tmp/direct.ll" "$tmp/second.ll"

pair=book/src/examples/add-pair.sigmal
"$cli" ir addPair 'U16,U8,U8->U16' < "$pair" > "$tmp/out"
grep -Fq 'define zeroext i16 @addPair(i16 zeroext %arg0, i8 zeroext %arg1, i8 zeroext %arg2)' "$tmp/out"
if "$cli" ir addPair 'U8,U16,U8->U16' < "$pair" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'parameter 1 must have type U8' "$tmp/err"

signed=book/src/examples/saturating-add-i8.sigmal
"$cli" ir satAddI8 'I8,I8->I8' < "$signed" > "$tmp/out"
grep -Fq 'define signext i8 @satAddI8(i8 signext %arg0, i8 signext %arg1)' "$tmp/out"
for bad in 'I8,I8->U8' 'I8,U8->I8' 'I16,I8->I8'; do
    if "$cli" ir satAddI8 "$bad" < "$signed" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    test -s "$tmp/err"
done

byte=book/src/examples/saturating-add8.sigmal
"$cli" ir satAdd8 'U8,U8->U8' < "$byte" > "$tmp/out"
grep -Fq 'define zeroext i8 @satAdd8(i8 zeroext %arg0, i8 zeroext %arg1)' "$tmp/out"
for bad in 'U8,U8->U32' 'U32,U8->U8' 'U8,U32->U8' 2; do
    if "$cli" ir satAdd8 "$bad" < "$byte" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    test -s "$tmp/err"
done

greeting=book/src/examples/greeting.sigmal
proof=book/src/examples/greeting-proof.sigmal
"$cli" prove --unit "greeting=$greeting" < "$proof" > "$tmp/greeting"
test -s "$tmp/greeting"
sed 's/False => done 1/False => done 42/' "$greeting" > "$tmp/ignore-error"
if "$cli" check --unit "greeting=$tmp/ignore-error" < "$proof" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'expression does not have the expected type' "$tmp/err"

console=book/src/examples/firmware-console.sigmal
proof=book/src/examples/firmware-console-proof.sigmal
"$cli" prove --unit "program=$console" < "$proof" > "$tmp/console"
test -s "$tmp/console"
sed 's/False => done status/False => done 0/' "$console" > "$tmp/ignore-status"
if "$cli" check --unit "program=$tmp/ignore-status" < "$proof" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'expression does not have the expected type' "$tmp/err"

log=book/src/examples/log-sample.sigmal
set -- ir logSample 'U32,I8,U16->I16' --call 'readSample=I8,U16->Float64' \
    --call 'lastSample=I8->Float64'
"$cli" "$@" --callback 'record=U16,Float64->I16' < "$log" > "$tmp/out"
grep -Fq 'call signext i16 %ptr0(ptr %ptr1, i16 zeroext' "$tmp/out"
for bad in 'record=U16,Float64->U16' 'record=I16,Float64->I16' 'record=U16,U64->I16' \
           'lastSample=I8->Float64' 'record=2' 'record=->' 'record=U16,,Float64->I16'; do
    if "$cli" "$@" --callback "$bad" < "$log" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    test -s "$tmp/err"
done

sample=book/src/examples/sample-or.sigmal
"$cli" ir sampleOr 'U32,U64,Float64->Float64' < "$sample" > "$tmp/out"
grep -Fq 'define double @sampleOr(i32 %arg0, i64 %arg1, double %arg2)' "$tmp/out"
for bad in 'U32,U64,Float64->U64' 'U32,Float64,U64->Float64' 'U32,,Float64->U64' \
           'U64->' 'U64->U64->U64' 'Nat->U64' '->Float64'; do
    if "$cli" ir sampleOr "$bad" < "$sample" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    test -s "$tmp/err"
done
if "$cli" ir sampleOr 'U32,U64,Float64->Float64' --import-u32 getWord \
        < "$sample" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -q 'scalar signature' "$tmp/err"
for option in --call-u32 --call --callback; do
    if "$cli" ir sampleOr 'U32,U64,Float64->Float64' "$option" getWord \
            < "$sample" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
done
printf '%s\n' 'x : .machine.U64 = 18446744073709551615; x' | \
    "$cli" ir top '->U64' > "$tmp/out"
grep -Fq 'ret i64 18446744073709551615' "$tmp/out"

if printf '%s\n' 'unknown' | "$cli" check > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
test ! -s "$tmp/out"
test -s "$tmp/err"

if "$cli" ir > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
test ! -s "$tmp/out"
grep -q 'Usage:' "$tmp/err"

if printf '%s\n' 'missing' | "$cli" ir answer 65 > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
test ! -s "$tmp/out"
grep -q 'export arity exceeds 64' "$tmp/err"

"$cli" check \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit id=book/src/examples/level-identity.sigmal \
    --unit context=book/src/examples/refined-defaults-context.sigmal \
    --unit choose=book/src/examples/refined-defaults.sigmal \
    --unit expanded=book/src/examples/refined-defaults-explicit.sigmal \
    < book/src/examples/refined-defaults-proof.sigmal > "$tmp/out" 2> "$tmp/err"
test ! -s "$tmp/out"
test ! -s "$tmp/err"

closed=book/src/examples/closed-identity.sigmal
"$cli" check < "$closed" > "$tmp/out" 2> "$tmp/err"
test ! -s "$tmp/out"
test ! -s "$tmp/err"

# Match the complete annotation so the edit cannot change another endpoint.
test "$(grep -Fxc 'proof : Same Unary (identity Unary Unary.Zero) Unary.Zero =' "$closed")" -eq 1
sed 's/^proof : Same Unary (identity Unary Unary\.Zero) Unary\.Zero =$/proof : Same Unary (identity Unary Unary.Zero) (Unary.Next Unary.Zero) =/' "$closed" > "$tmp/changed.sigmal"
test "$(grep -Fxc 'proof : Same Unary (identity Unary Unary.Zero) (Unary.Next Unary.Zero) =' "$tmp/changed.sigmal")" -eq 1
if "$cli" prove < "$tmp/changed.sigmal" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
test -s "$tmp/err"
if "$cli" check < "$tmp/changed.sigmal" > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
test ! -s "$tmp/out"
test -s "$tmp/err"

"$cli" check < book/src/examples/zero-left.sigmal
"$cli" ir addTwo 1 \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit left=book/src/examples/fold-left.sigmal \
    --unit map=book/src/examples/vector-map.sigmal \
    < book/src/examples/map-add-two.sigmal > "$tmp/map.ll"
"$cli" ir addTwo 1 < book/src/examples/add-two.sigmal > "$tmp/direct.ll"
if "$cli" ir addTwo 1 --check-steps 1 < book/src/examples/add-two.sigmal \
    > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'checking step limit exceeded' "$tmp/err"
"$cli" ir addTwo 1 --check-steps 2000000 < book/src/examples/add-two.sigmal > "$tmp/out"
cmp "$tmp/direct.ll" "$tmp/out"
cmp "$tmp/map.ll" "$tmp/direct.ll"
"$cli" check < book/src/examples/list-proof.sigmal
"$cli" check < book/src/examples/keyed-list.sigmal
"$cli" ir addTwo 1 < book/src/examples/list-add-two.sigmal > "$tmp/list.ll"
cmp "$tmp/list.ll" "$tmp/direct.ll"
"$cli" check < book/src/examples/pair-tree.sigmal
"$cli" ir addTwo 1 < book/src/examples/left-branch.sigmal > "$tmp/left.ll"
cmp "$tmp/left.ll" "$tmp/direct.ll"
"$cli" check < book/src/examples/function-children.sigmal
"$cli" ir addTwo 1 --unit free=book/src/examples/free.sigmal \
    < book/src/examples/two-offers.sigmal > "$tmp/handled.ll"
cmp "$tmp/handled.ll" "$tmp/direct.ll"
"$cli" check < book/src/examples/accessibility-clause.sigmal
"$cli" check < book/src/examples/decrease-equivalence.sigmal
"$cli" check < book/src/examples/proved-euclid.sigmal
"$cli" ir addTwo 1 < book/src/examples/decrease-two.sigmal > "$tmp/decrease.ll"
cmp "$tmp/decrease.ll" "$tmp/direct.ll"
"$cli" check --unit io=book/src/examples/write-types.sigmal \
    --unit writes=book/src/examples/short-writes.sigmal < book/src/examples/write-suffix.sigmal

"$cli" ir answer 0 --import-u32 other < book/src/examples/return-word.sigmal > "$tmp/out"
test "$(grep -c 'call i32 @other()' "$tmp/out")" -eq 1
for name in other answer; do
    if "$cli" ir answer 0 --import-u32 other --import-u32 "$name" \
            < book/src/examples/return-word.sigmal > "$tmp/out" 2> "$tmp/err"; then
        exit 1
    fi
    test ! -s "$tmp/out"
done

src=book/src/examples/countdown.sigmal
proof=book/src/examples/countdown-proof.sigmal
"$cli" check --unit "countdown=$src" < "$proof"
# Combining both subtractions gives the right number but the wrong trace.
sed 's/False => ops.mix .*/False => ops.mix n 3 k;/' "$src" > "$tmp/combined.sigmal"
"$cli" check < "$tmp/combined.sigmal"
if "$cli" check --unit "countdown=$tmp/combined.sigmal" < "$proof" > "$tmp/out" 2> "$tmp/err"; then
    exit 1
fi
grep -Fq 'expression does not have the expected type' "$tmp/err"

src=book/src/examples/saturating-countdown.sigmal
edges=book/src/examples/saturating-countdown-proof.sigmal
"$cli" check --unit "countdown=$src" --unit "counts=$proof" < "$edges"
# Subtracting zero also leaves zero, but the extra call is observable.
sed 's/True => k 0;/True => ops.mix 0 0 k;/' "$src" > "$tmp/extra.sigmal"
"$cli" check --unit "countdown=$tmp/extra.sigmal" < "$proof"
if "$cli" check --unit "countdown=$tmp/extra.sigmal" --unit "counts=$proof" < "$edges" \
        > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'expression does not have the expected type' "$tmp/err"

src=book/src/examples/port-transfer.sigmal
"$cli" check --unit "transfer=$src" < book/src/examples/port-proof.sigmal
set -- ir transfer 2 --call-u32 finishTransfer/0 --call-u32 sendWord/2 --call-u32 samplePort/1
"$cli" "$@" < "$src" > "$tmp/out"
test "$(grep -c 'call i32 @sendWord(' "$tmp/out")" -eq 1
grep -q 'br i1' "$tmp/out"
for name in samplePort/1 transfer/1 extra/65 extra/+1 missing /2 x/; do
    if "$cli" "$@" --call-u32 "$name" < "$src" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
done
if "$cli" "$@" --import-u32 other < "$src" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"

"$cli" check --unit delta=book/src/examples/store-delta.sigmal \
    --unit second=book/src/examples/read-second.sigmal < book/src/examples/machine-proof.sigmal
"$cli" ir store_delta 0 --store-u8 store --load-u8 load < book/src/examples/store-delta.sigmal > "$tmp/out"
grep -Fq 'getelementptr i8, ptr %ptr1' "$tmp/out"
test "$(grep -c 'load i8' "$tmp/out")" -eq 2
test "$(grep -c 'store i8' "$tmp/out")" -eq 1
src=book/src/examples/register-u32.sigmal
"$cli" ir registerU32 0 --read-register-u32 read --write-register-u32 write < "$src" > "$tmp/out"
test "$(grep -c 'load volatile i32.*align 4' "$tmp/out")" -eq 1
test "$(grep -c 'store volatile i32.*align 4' "$tmp/out")" -eq 1
if "$cli" ir registerU32 0 --load-u8 read --write-register-u32 write < "$src" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
src=book/src/examples/fold-patch.sigmal
"$cli" ir patchDelta 3 --fold-u8 scan --store-u8 store < "$src" > "$tmp/out"
test "$(grep -c 'load i8' "$tmp/out")" -eq 2
test "$(grep -c 'store i8' "$tmp/out")" -eq 1
if "$cli" ir patchDelta 3 --load-u8 scan --store-u8 store < "$src" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
src=book/src/examples/serve.sigmal
"$cli" check --unit "serve=$src" < book/src/examples/serve-proof.sigmal
set -- ir serve 1 --callback 'acceptOne=->U32' --callback 'handleOne=U32,U32->U32' --callback 'closeOne=U32->Unit'
"$cli" "$@" --repeat again < "$src" > "$tmp/out"
test "$(grep -c ' = phi i32 ' "$tmp/out")" -eq 1
if "$cli" "$@" --repeat again --repeat more < "$src" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -Fq 'one repeat field' "$tmp/err"
src=book/src/examples/read-second.sigmal
"$cli" ir read_second 0 --callback-u32 read/0 < "$src" > "$tmp/out"
test "$(grep -c 'call i32 %ptr0(ptr %ptr1)' "$tmp/out")" -eq 2
for bad in read read/ read/1 read/64 read/-1; do
    if "$cli" ir read_second 0 --callback-u32 "$bad" < "$src" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
done

src=book/src/examples/checksum.sigmal
inputs=checksumInputs=book/src/examples/checksum-inputs.sigmal
for target in wasm32 x86_64; do
    "$cli" "$target-ir" sum bytes --unit "$inputs" < "$src" > "$tmp/out"
    case $target in wasm32) width=32 ;; x86_64) width=64 ;; esac
    grep -Fq "define i32 @sum(ptr %data, i$width %len)" "$tmp/out"
    "$cli" "$target-ir" sum bytes/0 --unit "$inputs" < "$src" > "$tmp/zero"
    cmp "$tmp/zero" "$tmp/out"
    update=book/src/examples/crc32-update.sigmal
    "$cli" "$target-ir" crcUpdate bytes/1 < "$update" > "$tmp/out"
    grep -Fq "define i32 @crcUpdate(ptr %data, i$width %len, i32 %arg0)" "$tmp/out"
    "$cli" "$target-ir" crcUpdate bytes/01 < "$update" > "$tmp/one"
    cmp "$tmp/one" "$tmp/out"
    if "$cli" "$target-ir" crcUpdate bytes/63 < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    grep -Fq 'export arity including the slice exceeds 64' "$tmp/err"
    for kind in "$target-ir" "$target-object" "$target"; do
        if "$cli" "$kind" crcUpdate bytes/1 --load-u8 load < "$update" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
        test ! -s "$tmp/out"
    done
    for bad in bytes bytes/ bytes/2 bytes/-1 bytes/+1 bytes/1/1 bytes/999999999999999999999; do
        if "$cli" "$target-ir" crcUpdate "$bad" < "$update" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
        test ! -s "$tmp/out"
    done
    for option in --object --import-u32 --call-u32 --callback-u32 --load-u8 --store-u8 --fold-u8 --repeat; do
        if "$cli" "$target" sum bytes --unit "$inputs" "$option" "$inputs" < "$src" > "$tmp/out" 2> "$tmp/err"; then
            exit 1
        fi
        test ! -s "$tmp/out"
        grep -q 'Usage:' "$tmp/err"
    done
done

for target in wasm32 x86_64; do
    case $target in wasm32) width=32 ;; x86_64) width=64 ;; esac
    keyed=book/src/examples/list-byte-keyed.sigmal
    "$cli" "$target-ir" keyed list/2 < "$keyed" > "$tmp/list-words"
    grep -Fq "define i32 @keyed(ptr %input, i$width %input_len, i32 %arg0, i32 %arg1, ptr %output" "$tmp/list-words"
    "$cli" "$target-ir" keyed list/02 < "$keyed" > "$tmp/list-words-zero"
    cmp "$tmp/list-words" "$tmp/list-words-zero"
    "$cli" "$target-ir" copyBytes list < book/src/examples/list-byte-identity.sigmal > "$tmp/list-zero"
    "$cli" "$target-ir" copyBytes list/0 < book/src/examples/list-byte-identity.sigmal > "$tmp/list-zero-explicit"
    cmp "$tmp/list-zero" "$tmp/list-zero-explicit"
    if "$cli" "$target-ir" keyed list/60 < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    grep -Fq 'at most 59 U32 arguments' "$tmp/err"
    for bad in list/ list/-1 list/+1 list/1/1 list/999999999999999999999; do
        if "$cli" "$target-ir" keyed "$bad" < "$keyed" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
        test ! -s "$tmp/out"
    done
    if "$cli" "$target" keyed list/2 < "$keyed" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
done

for target in wasm32 x86_64; do
    case $target in wasm32) width=32 ;; x86_64) width=64 ;; esac
    "$cli" "$target-ir" addKey program/1 \
        < book/src/examples/program-word-argument.sigmal > "$tmp/program-word"
    grep -Fq "define i32 @addKey(ptr %input, i$width %input_len, i32 %arg0, ptr %output" \
        "$tmp/program-word"
    "$cli" "$target-ir" reverseBytes program \
        < book/src/examples/program-reverse.sigmal > "$tmp/program-zero"
    "$cli" "$target-ir" reverseBytes program/0 \
        < book/src/examples/program-reverse.sigmal > "$tmp/program-zero-explicit"
    cmp "$tmp/program-zero" "$tmp/program-zero-explicit"
    if "$cli" "$target-ir" addKey program/58 < /dev/null > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
    grep -Fq 'at most 57 U32 arguments' "$tmp/err"
    for bad in program/ program/-1 program/+1 program/1/1; do
        if "$cli" "$target-ir" addKey "$bad" \
            < book/src/examples/program-word-argument.sigmal > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
        test ! -s "$tmp/out"
    done
done
if "$cli" x86_64-exe run program/1 --startup linux \
    < book/src/examples/program-word-argument.sigmal > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq 'startup takes no U32 arguments' "$tmp/err"

for value in 256.0 4294967551 18446744073709551871; do
    if printf '.machine.widen %s\n' "$value" | "$cli" check > "$tmp/out" 2> "$tmp/err"; then
        exit 1
    fi
    test ! -s "$tmp/out"
    grep -Fq 'literal exceeds U8' "$tmp/err"
done
