#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Compare a bare 32-bit compiler with the native CLI.
set -eu

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-wasm.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
case $work in /*) ;; *) work=$PWD/$work ;; esac
build=${CARGO_TARGET_DIR:-target}/minimal
target=wasm32-unknown-unknown
out=$build/$target/release
examples=book/src/examples

cargo build --locked --offline --release --target-dir "$build" -p sigmal --features cli --bin sigmalc
cli=$build/release/sigmalc
printf '.machine.fromBits64' | "$cli" prove-library > "$work/from-bits.cbor"
claim=$examples/wide-offset-claim.sigmal
"$cli" prove --unit "claim=$claim" < "$examples/wide-offset-proof.sigmal" > "$work/offset.cbor"
sed 's/_0002;/_0003;/' "$claim" > "$work/wrong.sigmal"
"$cli" prove < "$examples/page-advance-proof.sigmal" > "$work/page.cbor"
"$cli" prove < "$examples/last-byte-proof.sigmal" > "$work/last.cbor"
"$cli" prove < "$examples/last-position-proof.sigmal" > "$work/top.cbor"
"$cli" prove < "$examples/index-range-proof.sigmal" > "$work/range.cbor"
"$cli" prove < "$examples/page-index-proof.sigmal" > "$work/page-index.cbor"
"$cli" prove --unit "laws=$examples/vector-lookup-proof.sigmal" \
    < "$examples/index-laws-proof.sigmal" > "$work/index-laws.cbor"
"$cli" prove --unit "wire=$examples/c-string.sigmal" < "$examples/label-proof.sigmal" > "$work/label.cbor"
"$cli" prove --unit "wire=$examples/c-string.sigmal" --unit "contract=$examples/encoder-claim.sigmal" \
    < "$examples/encoder-proof.sigmal" > "$work/encoder.cbor"
for format in wasm32 x86_64; do
    width=i32
    if [ "$format" = x86_64 ]; then width=i64; fi
    "$cli" "$format-ir" sum bytes --unit "checksumInputs=$examples/checksum-inputs.sigmal" \
        < "$examples/checksum.sigmal" > "$work/$format.ll"
    grep -Fq "define i32 @sum(ptr %data, $width %len)" "$work/$format.ll"
done

"$cli" ir route 'Bool,U8->Unit' --call 'sendByte=U8->Unit' \
    --callback 'alternate=U8->Unit' --call 'flush=->Unit' \
    < "$examples/route-byte.sigmal" > "$work/route.ll"

cargo build --locked --offline --release --target-dir "$build" --target "$target" -p sigmal --lib
image=$work/sigmal-guest.wasm
SIGMAL_FIXTURES="$work" rustc --edition=2024 --target "$target" -Dwarnings --crate-type=cdylib \
    -Cpanic=abort -Clto -Copt-level=2 -Cstrip=symbols -Clink-arg=--max-memory=16777216 \
    --extern "sigmal=$out/libsigmal.rlib" compiler/tests/guest/wasm.rs -o "$image"

wasm-validate "$image"
wasm-objdump -h "$image" > "$work/sections"
if grep -Eq '^[[:space:]]*Import[[:space:]]' "$work/sections"; then
    echo "unexpected host imports in $image" >&2
    exit 1
fi
wasm-objdump -x -j Memory "$image" > "$work/memory"
grep -Eq 'memory\[0\].* max=256$' "$work/memory"

# Reuse one instance and its allocator. A trap can still exit with status zero.
actual=$(wasm-interp "$image" -r verify -r verify)
printf '%s\n' "$actual"
test "$actual" = 'verify() => i32:42
verify() => i32:42'
mv "$image" "$out/"
echo "Verified the proof and both IR targets in $out/sigmal-guest.wasm"
