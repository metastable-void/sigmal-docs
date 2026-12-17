#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Boot a C caller of the bare compiler directly as an x86-64 EFI application.
set -eu
. ./compiler/tests/guest/ovmf.sh

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-firmware.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
ovmf_images

target=x86_64-unknown-uefi
build=${CARGO_TARGET_DIR:-target}
archive=$build/$target/release/libsigmal_c_api.a
image=$work/boot/EFI/BOOT/BOOTX64.EFI
tools=$("${LLVM_CONFIG:-llvm-config}" --bindir)
lld=${RUST_LLD:-$(rustc --print target-libdir)/../bin/rust-lld}

cargo build --locked --offline --release --target "$target" -p sigmal-c-api
"$tools/llvm-ar" t "$archive" > "$work/members"
if grep -q '^std-' "$work/members"; then
    echo 'unexpected Rust standard library in firmware archive' >&2
    exit 1
fi

"${CLANG:-clang}" --target=x86_64-pc-windows-msvc -std=c11 -ffreestanding \
    -mno-red-zone -fno-stack-protector -Os -Wall -Wextra -Werror -Icompiler/c-api \
    -c compiler/tests/guest/firmware.c -o "$work/main.obj"
"$lld" -flavor link /subsystem:efi_application /entry:efi_main /nodefaultlib \
    /opt:ref "/out:$image" "$work/main.obj" "$archive"
"$tools/llvm-readobj" --file-headers --coff-imports "$image" > "$work/headers"
grep -Fq 'IMAGE_SUBSYSTEM_EFI_APPLICATION' "$work/headers"
if grep -Eq '^[[:space:]]*(Delay)?Import \{' "$work/headers"; then
    echo 'unexpected import in firmware application' >&2
    exit 1
fi

status=0
ovmf_boot 128 || status=$?
cat "$work/log"
test "$status" -eq 85
grep -Fxq 'Firmware accepted Eq 42 42 and rejected Eq 42 43' "$work/log"
grep -Fq 'define i32 @plusTwo(i32 %arg0)' "$work/log"
grep -Fq 'add i32 2, %arg0' "$work/log"
sed -n '/^define i32 @plusTwo(/,$p' "$work/log" > "$work/plus.ll"
"$tools/llvm-as" "$work/plus.ll" -o "$work/plus.bc"
