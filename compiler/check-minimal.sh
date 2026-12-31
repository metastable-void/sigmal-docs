#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run from the workspace root. Keep the bare rlib separate from LLVM builds.
set -eu

bare=x86_64-unknown-none
build=${CARGO_TARGET_DIR:-target}/minimal
out=$build/$bare/release
image=$out/sigmal-kernel
cargo build --locked --offline --release --target "$bare" --target-dir "$build" -p sigmal --lib
rustc --edition=2024 --target "$bare" -Dwarnings -O -Clto -Cpanic=abort \
    -Crelocation-model=static -Clink-arg=--entry=pvh_entry -Cstrip=symbols \
    --extern "sigmal=$out/libsigmal.rlib" compiler/tests/guest/minimal.rs -o "$image"

readelf -ld "$image" > "$image.headers"
if grep -E 'INTERP|NEEDED' "$image.headers"; then
    echo "unexpected dynamic dependency in $image" >&2
    exit 1
fi
wc -c "$image"
status=0
timeout 30 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$image" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio > "$image.log" || status=$?
cat "$image.log"
test "$status" -eq 85
grep -Fxq 'Checked 8192 bindings twice' "$image.log"
grep -Fxq 'Evaluated byte reversal' "$image.log"
grep -Fxq 'Evaluated caller word' "$image.log"
grep -Fxq 'Vector proof replayed' "$image.log"
grep -Fq 'add i32 %arg0, %arg1' "$image.log"
grep -Fxq 'Payload sum is 42' "$image.log"

SIGMAL_GUEST_RAM_MIB=16 sh compiler/tests/guest/check-proofs.sh "$image"

sh compiler/run-guest.sh ir --export answer=0 --export add=2 --export 'echo=I8->I8' \
    < book/src/examples/arithmetic-exports.sigmal > "$image.fields.ll"
test "$(grep -c '^define ' "$image.fields.ll")" -eq 3
grep -Fq 'ret i32 42' "$image.fields.ll"
if sh compiler/run-guest.sh ir --export answer=0 --export missing=0 \
    < book/src/examples/arithmetic-exports.sigmal > "$image.bad" 2> "$image.err"; then exit 1; fi
test ! -s "$image.bad"
grep -q 'export missing' "$image.err"

sh compiler/run-guest.sh ir --export peek=1 --load-u8 access --call-u32 report/1 \
    --export 'poke=U32,U8->U32' --call 'report=U32->U32' --store-u8 access \
    < book/src/examples/byte-access.sigmal > "$image.access.ll"
test "$(grep -c '^declare hidden i32 @report(i32)' "$image.access.ll")" -eq 1
test "$(grep -c 'call i32 @report' "$image.access.ll")" -eq 2

sh compiler/run-guest.sh ir --export 'from_bool=Bool->U32' --export 'invert=Bool->Bool' \
    < book/src/examples/flag-bindings.sigmal > "$image.flags.ll"
grep -Fq 'define i32 @from_bool(i1 zeroext %arg0)' "$image.flags.ll"
grep -Fq 'define zeroext i1 @invert(i1 zeroext %arg0)' "$image.flags.ll"

sh compiler/run-guest.sh ir route 'Bool,U8->Unit' --call 'sendByte=U8->Unit' \
    --callback 'alternate=U8->Unit' --call 'flush=->Unit' \
    < book/src/examples/route-byte.sigmal > "$image.route.ll"
test "$(grep -c 'call void @flush()' "$image.route.ll")" -eq 1
grep -Fq 'ret void' "$image.route.ll"

sh compiler/run-guest.sh ir serve 1 --callback 'acceptOne=->U32' \
    --callback 'handleOne=U32,U32->U32' --callback 'closeOne=U32->Unit' --repeat again \
    < book/src/examples/serve.sigmal > "$image.serve.ll"
grep -Fq 'phi i32' "$image.serve.ll"
test "$(grep -c 'call ' "$image.serve.ll")" -eq 3

sh compiler/run-guest.sh check --unit logSample=book/src/examples/log-sample.sigmal \
    < book/src/examples/log-sample-proof.sigmal
sh compiler/run-guest.sh ir logSample 'U32,I8,U16->I16' --call 'readSample=I8,U16->Float64' \
    --call 'lastSample=I8->Float64' --callback 'record=U16,Float64->I16' \
    < book/src/examples/log-sample.sigmal > "$image.log-sample.ll"
grep -q 'phi i64' "$image.log-sample.ll"
grep -q 'call signext i16 %ptr0(ptr %ptr1, i16 zeroext' "$image.log-sample.ll"

# Pick both ends of a 4 KiB packet, once by constructor and once by a checked offset.
{
    printf '%s\n' '&{ Vec; Fin; bytes; lookup; checkIndex; } = .std.core;' \
        '&{ U8; widen; wrapAdd; } = .machine;'
    printf 'xs : Vec U8 4096 = bytes.toVec b"\\x11%4091s\\x01\\x02\\x04\\x19";\n' ''
    printf '%s\n' 'first = Fin.First 4095;' \
        'last = ^ checkIndex 4096 4095 { Ok i => i; Err _ => first; };' \
        'wrapAdd (widen (lookup U8 _ xs first)) (widen (lookup U8 _ xs last))'
} > "$image.packet"
sh compiler/run-guest.sh ir answer 0 < "$image.packet" > "$image.packet.ll"
grep -Fq 'ret i32 42' "$image.packet.ll"
sed 's/checkIndex 4096 4095/checkIndex 4096 4096/' "$image.packet" |
    sh compiler/run-guest.sh ir answer 0 > "$image.past.ll"
grep -Fq 'ret i32 34' "$image.past.ll"
# Reading several late offsets must not expand each Fin into thousands of terms.
{
    sed '/^last = /,$d' "$image.packet"
    for n in 4092 4093 4094 4095; do
        printf 'i%s = ^ checkIndex 4096 %s { Ok i => i; Err _ => first; };\n' "$n" "$n"
        printf 'b%s = widen (lookup U8 _ xs i%s);\n' "$n" "$n"
    done
    printf '%s\n' 'wrapAdd (wrapAdd b4092 b4093) (wrapAdd b4094 b4095)'
} > "$image.trailer"
sh compiler/run-guest.sh ir answer 0 < "$image.trailer" > "$image.trailer.ll"
grep -Fq 'ret i32 32' "$image.trailer.ll"
# Save a reader before the four positions arrive. Compare with the direct calls.
for reader in 'lookup U8 _ xs' '\ (i : Fin 4096) -> U8 = lookup U8 _ xs i'; do
    {
        sed '/^i4092 = /,$d' "$image.trailer"
        printf 'read = %s;\n' "$reader"
        sed -n '/^i4092 = /,$ { s/lookup U8 _ xs i/read i/; p; }' "$image.trailer"
    } > "$image.reader"
    test "$(grep -Fc 'read i' "$image.reader")" -eq 4
    sh compiler/run-guest.sh ir answer 0 < "$image.reader" > "$image.reader.ll"
    cmp "$image.trailer.ll" "$image.reader.ll"
done
printf '%s\n' '.std.core.lookup' | sh compiler/run-guest.sh prove > "$image.lookup"
printf '%s\n' '&{ Nat; Vec; Fin; } = .std.core; \ (A : $ { 0 }) (n : Nat) -> Vec A n -> Fin n -> A' > "$image.claim"
sed 's/lookup U8/.read U8/g' "$image.trailer" > "$image.imported"
test "$(grep -Fc '.read U8' "$image.imported")" -eq 4
sh compiler/run-guest.sh ir answer 0 --unit "read=$image.claim" --evidence "read=$image.lookup" \
    < "$image.imported" > "$image.imported.ll"
cmp "$image.trailer.ll" "$image.imported.ll"
echo 'Direct, partial, wrapped and imported readers agreed on the 4 KiB packet in 16 MiB.'

# Check both sides of a 2^4096 bound at compile time in the 16 MiB guest.
range=book/src/examples/range-status.sigmal
sh compiler/run-guest.sh ir rangeStatus 0 < "$range" > "$image.range.ll"
grep -Fxq '  ret i32 42' "$image.range.ll"
sed 's/checkIndex size last/checkIndex size size/' "$range" |
    sh compiler/run-guest.sh ir rangeStatus 0 > "$image.range-first.ll"
grep -Fxq '  ret i32 1' "$image.range-first.ll"
sed 's/checkIndex size size/checkIndex size last/' "$range" |
    sh compiler/run-guest.sh ir rangeStatus 0 > "$image.range-second.ll"
grep -Fxq '  ret i32 2' "$image.range-second.ll"

# The host can supply another program without rebuilding this image.
sh compiler/run-guest.sh ir < book/src/examples/inspected-field.sigmal > "$image.ll"
sh compiler/run-guest.sh ir < book/src/examples/packet-tag.sigmal > "$image.tagged.ll"
cmp "$image.ll" "$image.tagged.ll"
grep -Fq 'define i32 @apply(i32 %arg0)' "$image.ll"
grep -Fq 'add i32 1, %arg0' "$image.ll"
sh compiler/run-guest.sh ir --unit naturals=book/src/examples/naturals.sigmal \
    --unit gcd=book/src/examples/bounded-euclid.sigmal \
    < book/src/examples/counted-add.sigmal > "$image.units.ll"
cmp "$image.ll" "$image.units.ll"
sh compiler/run-guest.sh ir < book/src/examples/left-branch.sigmal > "$image.left.ll"
cmp "$image.ll" "$image.left.ll"
sh compiler/run-guest.sh ir readSample 1 < book/src/examples/inferred-reading.sigmal > "$image.sample.ll"
grep -Fq 'trunc i32 %arg0 to i8' "$image.sample.ll"
grep -Fq 'select i1 ' "$image.sample.ll"
sh compiler/run-guest.sh ir readMode 2 < book/src/examples/nested-reading.sigmal > "$image.mode.ll"
test "$(grep -c 'select i1 .*i8 ' "$image.mode.ll")" -eq 2
grep -Fq 'zext i8 ' "$image.mode.ll"
sh compiler/run-guest.sh ir sumTree 1 < book/src/examples/shared-tree.sigmal > "$image.tree.ll"
test "$(grep -c ' = add i32 ' "$image.tree.ll")" -eq 30
sh compiler/run-guest.sh ir < book/src/examples/guarded-call.sigmal > "$image.ll"
grep -Fq 'add i32 2, %arg0' "$image.ll"
sh compiler/run-guest.sh ir < book/src/examples/partial-call.sigmal > "$image.partial.ll"
cmp "$image.ll" "$image.partial.ll"
sh compiler/run-guest.sh ir < book/src/examples/grid-level.sigmal > "$image.grid.ll"
cmp "$image.ll" "$image.grid.ll"
sh compiler/run-guest.sh prove-library < book/src/examples/packet-read.sigmal > "$image.read"
sh compiler/run-guest.sh ir --unit read=book/src/examples/packet-read-claim.sigmal \
    --evidence "read=$image.read" < book/src/examples/packet-client.sigmal > "$image.packet.ll"
cmp "$image.ll" "$image.packet.ll"
# The expression takes 26 bytes outside the literal. Its closing quote
# is the final byte of a 1 MiB entry supplied through a pipe.
printf '.std.core.bytes.length b"%1048550s"' '' | sh compiler/run-guest.sh prove > "$image.length"
printf '1048550' | sh compiler/run-guest.sh prove | cmp - "$image.length"
printf '%4096s' '.machine.wrapAdd 7' | sh compiler/run-guest.sh ir > "$image.ll"
grep -Fq 'add i32 7, %arg0' "$image.ll"
reject_boot() {
    expected=$1
    shift
    if sh compiler/run-guest.sh ir "$@" > "$image.bad" 2> "$image.error"; then
        exit 1
    fi
    test ! -s "$image.bad"
    grep -Fq "$expected" "$image.error" || { cat "$image.error" >&2; exit 1; }
}

sed 's/keep _ 42/keep _ 256/' book/src/examples/nested-reading.sigmal |
    reject_boot 'literal exceeds U8' readMode 2
printf '%1048576s' '.machine.wrapAdd 7' > "$image.unit"
printf '%1048577s' '.machine.wrapAdd 7' > "$image.big"
# An empty unit is valid. The resolver must leave the oversized one unread.
mkdir -p "$out/boot, inputs"
printf '_ = .empty; .@{ .std.core.TextSym "plus,七" }' | \
    TMPDIR="$out/boot, inputs" sh compiler/run-guest.sh ir --unit empty=/dev/null \
        --unit "plus,七=$image.unit" --unit "big=$image.big" > "$image.units.ll"
cmp "$image.ll" "$image.units.ll"

# Each discarded binding has 128 tokens, including 62 pairs of parentheses.
awk 'BEGIN {
    value = "1"
    for (i = 0; i < 62; i++) value = "(" value ")"
    for (i = 0; i < 256; i++) print "_ = " value ";"
}' > "$image.tokens"
sh compiler/run-guest.sh check < "$image.tokens"
printf 7 >> "$image.tokens"
if sh compiler/run-guest.sh check < "$image.tokens" > "$image.bad" 2> "$image.error"; then exit 1; fi
test ! -s "$image.bad"
grep -Fq '<input>:33536..33537: cannot allocate tokens' "$image.error"
# Keep the same count with nearly 1 MiB of spelling. The parser should
# see the long application even when EOF follows a full token buffer.
awk 'BEGIN { for (i = 0; i < 32768; i++) printf "abcdefghijklmnopqrstuvwxyzABCD " }' > "$image.tokens"
reject_boot 'expression nesting limit exceeded' < "$image.tokens"
# Reach the last initializer after checking 8191 text literals.
awk 'BEGIN {
    for (i = 0; i < 8191; i++) print "_ = \"abcdefghijklmnopqrstuvwxyzABCD\";"
    print "_ = missing;"
}' | reject_boot '<input>:311262..311269: unbound name "missing"'
# Fill both the source and token budgets. A larger arena could accept this.
awk 'BEGIN { for (i = 0; i < 8192; i++) printf "_ = \"%120s\";\n", "" }' > "$image.tokens"
test "$(wc -c < "$image.tokens")" -eq 1048576
if ! sh compiler/run-guest.sh check < "$image.tokens" > "$image.bad" 2> "$image.error"; then
    test ! -s "$image.bad"
    grep -Fqx '<input>:524288..524415: cannot allocate block bindings' "$image.error"
fi
echo 'Checked 32768 tokens in 16 MiB and rejected the next token allocation.'

# Half a million small integers fit on the wire but exceed the 8 MiB heap.
{
    printf '\232\000\007\241\040'
    dd if=/dev/zero bs=1000 count=500 2>/dev/null
} > "$image.wide"
if sh compiler/run-guest.sh proof-reference book/src/examples/twice-claim.sigmal \
    < "$image.wide" > "$image.bad" 2> "$image.error"; then exit 1; fi
test ! -s "$image.bad"
grep -Fq 'cannot allocate CBOR array' "$image.error"
if grep -Fq 'kernel panic' "$image.error"; then exit 1; fi

# A 4096-byte key and its terminator fill the key buffer.
key=$(printf '%4096s' '' | tr ' ' k)
printf '.%s' "$key" | sh compiler/run-guest.sh ir --unit "$key=$image.unit" > "$image.units.ll"
cmp "$image.ll" "$image.units.ll"

# Sixteen three-byte IDs and their sources fill the 16 MiB resolver budget.
# Keep each expression small so this tests the lifetime of the raw bytes.
(
    chain=$(mktemp -d "$out/chain.XXXXXXXX")
    trap 'rm -rf "$chain"' 0
    trap 'exit 1' HUP INT TERM
    set --
    i=0
    while [ "$i" -lt 16 ]; do
        key=$(printf 'u%02d' "$i")
        set -- "$@" --unit "$key=$chain/$key"
        i=$((i + 1))
        if [ "$i" -lt 16 ]; then
            printf '%1048576s' "$(printf '.u%02d' "$i")" > "$chain/$key"
        else
            printf '%1048528s' '.machine.wrapAdd 7' > "$chain/$key" # 1 MiB minus 48 ID bytes
        fi
    done
    printf .u00 | sh compiler/run-guest.sh ir "$@" > "$image.units.ll"
    cmp "$image.ll" "$image.units.ll"
    printf ' ' >> "$chain/u15"
    printf .u00 | reject_boot 'u14:1048573..1048576: resolver input byte limit exceeded' "$@"
    echo 'Read a 16 MiB import chain in the 8 MiB arena and rejected one extra byte.'
    # These units keep large tokens live while the next unit loads.
    for token in bytes numeral; do
        i=0
        while [ "$i" -lt 15 ]; do
            key=$(printf 'u%02d' "$i")
            i=$((i + 1))
            if [ "$token" = bytes ]; then
                printf '_ = .u%02d; b"%1048500s"' "$i" '' > "$chain/$key"
            else
                printf '_ = .u%02d; %01048500d' "$i" 1 > "$chain/$key"
            fi
        done
        printf '1' > "$chain/u15"
        printf .u14 | sh compiler/run-guest.sh check "$@"
        if [ "$token" = bytes ]; then
            printf .u00 | reject_boot 'cannot allocate quoted token' "$@"
        else
            printf .u00 | reject_boot ':10..1048510: cannot allocate token spelling' "$@"
        fi
        grep -Eq '^u(0[1-9]|1[0-4]):10\.\.[0-9]+: cannot allocate ' "$image.error"
    done
)
# The first byte of the identifier ends the first 4096-byte chunk.
printf '%4095s七 = .machine.wrapAdd 7; 七' '' > "$image.unit"
printf '.split' | sh compiler/run-guest.sh ir --unit "split=$image.unit" > "$image.units.ll"
cmp "$image.ll" "$image.units.ll"
printf '%4095s\303(' '' > "$image.other"
printf '.bad' | reject_boot 'bad:4095..4096: invalid UTF-8' --unit "bad=$image.other"
sh compiler/run-guest.sh ir answer 0 --import-u32 other \
    < book/src/examples/return-word.sigmal > "$image.import.ll"
grep -Fq 'define i32 @answer()' "$image.import.ll"
grep -Fq 'call i32 @other()' "$image.import.ll"
reject_boot 'import and export names must differ' irx 0 --import-u32 irx < "$image.unit"
reject_boot 'export arity exceeds 64' foo 65 < "$image.unit"
reject_boot 'the exact operation record' foo 'I64->U16' --load-u8 load < "$image.unit"
reject_boot 'a scalar signature cannot use --import-u32' foo 'I64->U16' --import-u32 other < "$image.unit"
reject_boot 'expected NAME/ARITY' foo 0 --callback-u32 fail < "$image.unit"
reject_boot 'invalid boot export binding' foo bytes --store-u8 store < "$image.unit"
reject_boot 'cannot mix operations and import_u32' foo 0 --import-u32 other --load-u8 load < "$image.unit"
reject_boot 'boot binding exceeds 4096 bytes' foo 0 --load-u8 "$(printf '%4096s' x)" < "$image.unit"
reject_boot 'source byte limit exceeded' < "$image.big"
printf '.big' | reject_boot 'big: source byte limit exceeded' --unit "big=$image.big"
printf 'missing' | reject_boot 'unbound name "missing"'
printf '.b' > "$image.unit"
printf '.a' | reject_boot 'a:1..2: missing compile unit "b"' --unit "a=$image.unit"
printf '.a' > "$image.other"
printf '.a' | reject_boot 'dependency cycle: a -> b -> a' --unit "a=$image.unit" --unit "b=$image.other"
printf '.a' | reject_boot 'duplicate resolver key' --unit "a=$image.unit" --unit "a=$image.other"
printf '.a' | reject_boot 'reserved resolver key' --unit "std=$image.unit"
echo 'Boot units resolved on demand. Invalid requests and cycles returned no IR.'

# These requests all use the original 8 MiB heap. Checking the integer
# conversion library needs space released by earlier temporary values.
sh compiler/run-guest.sh ir checkedByte 'I64->U16' \
    < book/src/examples/checked-byte.sigmal > "$image.ll"
grep -Fq 'define zeroext i16 @checkedByte(i64 %arg0)' "$image.ll"
grep -Fq 'icmp slt i64 %arg0, 0' "$image.ll"
sh compiler/run-guest.sh ir sampleOr 'U32,U64,Float64->Float64' \
    < book/src/examples/sample-or.sigmal > "$image.ll"
grep -Fq 'define double @sampleOr(i32 %arg0, i64 %arg1, double %arg2)' "$image.ll"
sh compiler/run-guest.sh ir readWord 4 --load-u8 load --callback-u32 fail/1 \
    < book/src/examples/read-word.sigmal > "$image.ll"
grep -Fq 'call i32 %ptr1(ptr %ptr2, i32 1)' "$image.ll"
for format in wasm32 x86_64; do
    width=i32
    if [ "$format" = x86_64 ]; then width=i64; fi
    sh compiler/run-guest.sh "$format-ir" sum bytes \
        --unit checksumInputs=book/src/examples/checksum-inputs.sigmal \
        < book/src/examples/checksum.sigmal > "$image.ll"
    grep -Fq "define i32 @sum(ptr %data, $width %len)" "$image.ll"
    sh compiler/run-guest.sh "$format-ir" --export sum=bytes --export update=bytes/1 --export combine=2 \
        < book/src/examples/checksum-exports.sigmal > "$image.ll"
    test "$(grep -c '^define ' "$image.ll")" -eq 3
    grep -Fq "define i32 @update(ptr %data, $width %len, i32 %arg0)" "$image.ll"
done
echo 'Typed exports, callbacks and both slice lengths compiled in 16 MiB.'
