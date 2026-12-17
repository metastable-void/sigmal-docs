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
grep -Fxq 'Vector proof replayed' "$image.log"
grep -Fq 'add i32 %arg0, %arg1' "$image.log"
grep -Fxq 'Payload sum is 42' "$image.log"

# The host can supply another program without rebuilding this image.
sh compiler/run-guest.sh ir < book/src/examples/inspected-field.sigmal > "$image.ll"
grep -Fq 'define i32 @apply(i32 %arg0)' "$image.ll"
grep -Fq 'add i32 1, %arg0' "$image.ll"
sh compiler/run-guest.sh ir < book/src/examples/guarded-call.sigmal > "$image.ll"
grep -Fq 'add i32 2, %arg0' "$image.ll"
sh compiler/run-guest.sh ir < book/src/examples/partial-call.sigmal > "$image.partial.ll"
cmp "$image.ll" "$image.partial.ll"
printf '%4096s' '.machine.wrapAdd 7' | sh compiler/run-guest.sh ir > "$image.ll"
grep -Fq 'add i32 7, %arg0' "$image.ll"
if printf '%4097s' '.machine.wrapAdd 7' | sh compiler/run-guest.sh ir > "$image.bad" 2> "$image.error"; then
    exit 1
fi
test ! -s "$image.bad"
grep -Fq 'boot source exceeds 4096 bytes' "$image.error"
if printf 'missing' | sh compiler/run-guest.sh ir > "$image.bad" 2> "$image.error"; then
    exit 1
fi
test ! -s "$image.bad"
grep -Fq 'unbound name "missing"' "$image.error"
echo 'Boot source compiled at the size limit. Oversized and invalid input returned no IR.'
