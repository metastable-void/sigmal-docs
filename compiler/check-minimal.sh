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
