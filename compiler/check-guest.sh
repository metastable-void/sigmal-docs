#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run from the workspace root on x86-64 GNU/Linux.
set -efu
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-guest.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cc=${CC:-cc}
tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
target=${CARGO_TARGET_DIR:-target}
guest=compiler/tests/guest
host=x86_64-unknown-linux-gnu
bare=x86_64-unknown-none

# Build the static CLI separately so the two hosts can compare results.
RUSTFLAGS="${RUSTFLAGS-} -Ctarget-feature=+crt-static -Crelocation-model=static" \
    cargo build --locked --offline --release --target "$host" -p sigmal --features cli,llvm --bin sigmalc
cli=$target/$host/release/sigmalc
cargo build --locked --offline --release --target "$bare" --workspace --features llvm --lib
rustc --edition=2024 -Dwarnings --target "$bare" --crate-type staticlib -Clto -Copt-level=2 \
    -Cpanic=abort -L "dependency=$target/$bare/release" \
    --extern "sigmal=$target/$bare/release/libsigmal.rlib" \
    --extern "sigmal_c_api=$target/$bare/release/libsigmal_c_api.rlib" \
    "$guest/kernel.rs" -o "$work/kernel.a"

# Resolve Rust's soft-float helpers privately. The GNU backend uses the
# hard-float ABI and must resolve its own math calls against the GNU runtime.
"$tools/llvm-ar" p "$work/kernel.a" backend.o > "$work/backend.o"
"$tools/llvm-ar" d "$work/kernel.a" backend.o
ld -r --force-group-allocation -u main -u host_call -u start_runtime -u sigmal_compile \
    -o "$work/rust.o" "$work/kernel.a"
"$tools/llvm-objcopy" --keep-global-symbol=main --keep-global-symbol=host_call \
    --keep-global-symbol=start_runtime --keep-global-symbol=sigmal_compile \
    "$work/rust.o" "$work/private.o"
"$cc" -c "$guest/boot.S" -o "$work/boot.o"
"$cc" -ffreestanding -Wall -Wextra -Werror -std=c11 -Icompiler/c-api \
    -c "$guest/caller.c" -o "$work/caller.o"
"$cc" -static -no-pie -s -Wl,--gc-sections -o "$work/kernel" \
    "$work/boot.o" "$work/caller.o" "$work/private.o" "$work/backend.o" -lm
for image in "$work/kernel" "$cli"; do
    readelf -ld "$image" > "$work/headers"
    if grep -E 'INTERP|NEEDED' "$work/headers"; then
        echo "unexpected dynamic dependency in $image" >&2
        exit 1
    fi
done
wc -c "$work/kernel"

status=0
timeout 60 qemu-system-x86_64 -accel tcg -cpu max -m 192M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$work/kernel" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon "file:$work/log" \
    -chardev "file,id=wasm,path=$work/add.wasm" -device isa-debugcon,iobase=0xe8,chardev=wasm \
    -chardev "file,id=elf,path=$work/libadd.so" -device isa-debugcon,iobase=0xe7,chardev=elf || status=$?
cat "$work/log"
# isa-debug-exit returns twice the guest's exit code plus one.
test "$status" -eq 85
grep -Fxq 'Rust and C agree on Wasm and ELF' "$work/log"

src=book/src/examples/add-two.sigmal
"$cli" wasm32 addTwo 1 < "$src" > "$work/reference.wasm"
"$cli" x86_64 addTwo 1 < "$src" > "$work/reference.so"
cmp "$work/reference.wasm" "$work/add.wasm"
cmp "$work/reference.so" "$work/libadd.so"
wasm-validate "$work/add.wasm"
result=$(wasm-interp "$work/add.wasm" -r addTwo -a i32:40)
test "$result" = 'addTwo(i32:40) => i32:42'
"$cc" -std=c11 -Wall -Wextra -Werror -x c - -L"$work" -ladd -o "$work/observe" <<'EOF'
#include <stdint.h>
extern uint32_t addTwo(uint32_t);
int main(void) { return addTwo(40) != 42 || addTwo(UINT32_MAX) != 1; }
EOF
LD_LIBRARY_PATH=$work "$work/observe"
echo 'Both guest outputs match the static CLI and return 42 for addTwo(40).'
