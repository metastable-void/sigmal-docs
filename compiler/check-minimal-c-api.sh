#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Link and boot the freestanding C API on x86-64 Linux without LLVM or libc.
set -eu

bare=x86_64-unknown-none
build=${CARGO_TARGET_DIR:-target}/minimal-c-api
image=$build/$bare/release/sigmal-c-kernel
mkdir -p "$(dirname "$image")"
cargo build --locked --offline --release --target "$bare" --target-dir "$build" -p sigmal-c-api
raw=$build/$bare/release/libsigmal_c_api.a
cksum "$raw" > "$image.raw-before"
LLVM_CONFIG=/nonexistent sh compiler/prepare-bare-c-api.sh "$raw"
cksum "$raw" > "$image.raw-after"
cmp "$image.raw-before" "$image.raw-after"
prepared=${raw%.a}-prepared.a
test "$(ar t "$prepared")" = private.o
cc=${CC:-cc}
# A missing backend member must not make an unresolved archive look prepared.
cp "$raw" "$image.broken.a"
printf '%s\n' 'extern void missing_backend(void); void sigmal_fake(void) { missing_backend(); }' |
    "$cc" -x c -c -o "$image.broken.o" -
ar r "$image.broken.a" "$image.broken.o"
if LLVM_CONFIG=/nonexistent sh compiler/prepare-bare-c-api.sh "$image.broken.a" \
    > "$image.broken.log" 2>&1; then
    echo 'archive preparation accepted an unresolved symbol' >&2
    exit 1
fi
test ! -e "$image.broken-prepared.a"
grep -Fq missing_backend "$image.broken.log"
"$cc" -c -ffreestanding -fno-stack-protector -fno-pie -std=c11 \
    -Wall -Wextra -Werror -O2 -Icompiler/c-api \
    compiler/tests/guest/c-eval.c -o "$image.c.o"
"$cc" -c -fno-pie compiler/native/boot.S -o "$image.boot.o"
"$cc" -c -fno-pie compiler/tests/guest/c-eval-start.S -o "$image.start.o"
ld -static -e pvh_entry -o "$image" "$image.boot.o" "$image.start.o" "$image.c.o" \
    "$prepared"
readelf -ld "$image" > "$image.headers"
if grep -E 'INTERP|NEEDED' "$image.headers"; then
    echo "unexpected dynamic dependency in $image" >&2
    exit 1
fi
status=0
timeout 30 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 64M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$image" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio \
    < /dev/null > "$image.log" || status=$?
cat "$image.log"
test "$status" -eq 85
grep -Fxq 'Evaluated byte reversal' "$image.log"
grep -Fxq 'Evaluated caller word' "$image.log"
grep -Fxq 'Evaluated retained session' "$image.log"
