#!/bin/sh
# Lets Clang evaluate the layout check for targets the host may not run.
# Each line names a description and a Clang target that must fold the check to zero.
set -eu

examples=$(CDPATH='' cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-layouts.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd "$work"
rustc --edition=2021 -Dwarnings "$examples/layout-description.rs" -o layout-description

# Prints the value Clang leaves in check_layouts, or nothing if it did not fold.
fold() {
    ./layout-description "$1" ${3:+"$3"} > check.c
    # Removing `volatile` changes no placement and lets the stores fold.
    clang --target="$2" -ffreestanding -std=c11 -O3 -Dvolatile= \
        -mllvm -unroll-threshold=100000 -mllvm -unroll-full-max-count=128 \
        -mllvm -unroll-max-iteration-count-to-analyze=128 -S -emit-llvm check.c -o check.ll 2>/dev/null || return 0
    sed -n '/@check_layouts()/{n;s/^ *ret i32 //p;}' check.ll
}

while read -r description target; do
    [ "$(fold "$description" "$target")" = 0 ] || { printf 'failed: %s on %s\n' "$description" "$target" >&2; exit 1; }
    # A field moved by one bit must change the folded result.
    [ "$(fold "$description" "$target" shifted)" = 2004 ]
done <<'TARGETS'
x86_64 x86_64-unknown-linux-gnu
x86_64 x86_64-unknown-freebsd
x86_64 x86_64-apple-darwin
arm64-macos arm64-apple-macos
aarch64 aarch64-unknown-linux-gnu
aarch64 riscv64-unknown-linux-gnu
wasm32 wasm32-unknown-unknown
win64 x86_64-pc-windows-msvc
win64 aarch64-pc-windows-msvc
ppc64 powerpc64-unknown-linux-gnu
ppc64 mips64-unknown-linux-gnuabi64
s390x s390x-unknown-linux-gnu
ppc64 aarch64_be-unknown-linux-gnu
TARGETS

# A description for another data model or byte order must not fold to zero.
[ "$(fold x86_64 x86_64-pc-windows-msvc)" != 0 ]
[ "$(fold win64 x86_64-unknown-linux-gnu)" != 0 ]
[ "$(fold x86_64 powerpc64-unknown-linux-gnu)" = 2002 ]

# `long double` alone separates these descriptions.
[ "$(fold x86_64 aarch64-unknown-linux-gnu)" = 10004 ]
[ "$(fold aarch64 x86_64-unknown-linux-gnu)" = 10004 ]
[ -z "$(fold arm64-macos x86_64-apple-darwin)" ]
[ -z "$(fold ppc64 s390x-unknown-linux-gnu)" ]

# A complex member as an array of two, and a 16-byte vector as an array at its alignment.
wave() {
    clang --target="$1" -ffreestanding -std=c11 -O3 -DV_ALIGN="$2" -S -emit-llvm \
        "$examples/complex-vector-layout.c" -o wave.ll 2>/dev/null || return 0
    sed -n '/@check_wave()/{n;s/^ *ret i32 //p;}' wave.ll
}
for target in x86_64-unknown-linux-gnu x86_64-apple-darwin arm64-apple-macos aarch64-unknown-linux-gnu \
    riscv64-unknown-linux-gnu wasm32-unknown-unknown x86_64-pc-windows-msvc aarch64-pc-windows-msvc \
    powerpc64-unknown-linux-gnu aarch64_be-unknown-linux-gnu; do
    [ "$(wave "$target" 16)" = 0 ] || { printf 'failed: vector on %s\n' "$target" >&2; exit 1; }
    [ -z "$(wave "$target" 8)" ]
done
[ "$(wave s390x-unknown-linux-gnu 8)" = 0 ]
[ -z "$(wave s390x-unknown-linux-gnu 16)" ]
for compiler in gcc clang; do
    "$compiler" -std=c11 -O1 -DV_ALIGN=16 -DNATIVE_CALLER "$examples/complex-vector-layout.c" -o wave
    ./wave
done

# The same member declarations have different offsets under the two packing rules.
pragma_pack() {
    clang --target="$1" -ffreestanding -std=c11 -Wall -Wextra -Werror -fsyntax-only \
        ${2:+"$2"} "$examples/pragma-pack.c"
}
gcc -std=c11 -Wall -Wextra -Werror -fsyntax-only "$examples/pragma-pack.c"
pragma_pack x86_64-unknown-linux-gnu
pragma_pack wasm32-unknown-unknown
for target in x86_64-pc-windows-msvc aarch64-pc-windows-msvc; do
    pragma_pack "$target" -DEXPECT_MS_LAYOUT
    if pragma_pack "$target" 2>/dev/null; then
        printf 'wrong packing rule accepted on %s\n' "$target" >&2
        exit 1
    fi
done

# The bit-field placement rules, on 600 generated structs for each mode.
rustc --edition=2024 -Dwarnings "$examples/bit-field-layout.rs" -o bit-field-layout
fold_fields() {
    ./bit-field-layout 600 "$1" > fields.c
    clang --target="$2" -ffreestanding -std=c11 -O3 \
        -mllvm -unroll-threshold=100000 -mllvm -unroll-full-max-count=128 \
        -mllvm -unroll-max-iteration-count-to-analyze=128 -S -emit-llvm fields.c -o fields.ll 2>/dev/null || return 0
    sed -n '/@check_bit_fields()/{n;s/^ *ret i32 //p;}' fields.ll
}
while read -r mode target; do
    [ "$(fold_fields "$mode" "$target")" = 0 ] || { printf 'failed: %s fields on %s\n' "$mode" "$target" >&2; exit 1; }
done <<'TARGETS'
plain x86_64-apple-darwin
plain arm64-apple-macos
packed arm64-apple-macos
big powerpc64-unknown-linux-gnu
big s390x-unknown-linux-gnu
big mips64-unknown-linux-gnuabi64
packed-big powerpc64-unknown-linux-gnu
packed-big s390x-unknown-linux-gnu
ms x86_64-pc-windows-msvc
ms aarch64-pc-windows-msvc
packed-ms x86_64-pc-windows-msvc
packed-ms aarch64-pc-windows-msvc
TARGETS
[ "$(fold_fields plain powerpc64-unknown-linux-gnu)" != 0 ]
[ "$(fold_fields plain x86_64-pc-windows-msvc)" != 0 ]
[ "$(fold_fields ms x86_64-unknown-linux-gnu)" != 0 ]
[ "$(fold_fields packed x86_64-pc-windows-msvc)" != 0 ]
[ "$(fold_fields ms x86_64-pc-windows-msvc)" = 0 ]

# GCC and Clang apply the Microsoft rule on this host under -mms-bitfields, so that check runs.
./bit-field-layout 600 ms > fields.c
for compiler in gcc clang; do
    "$compiler" -std=c11 -O1 -mms-bitfields -DNATIVE_CALLER fields.c -o fields
    ./fields
done
# GCC applies the packed Microsoft rule under a packing pragma. The attribute gives it another layout.
{ printf '%s\n' '#pragma pack(push, 1)'; ./bit-field-layout 600 packed-ms | sed 's/__attribute__((packed)) //'; } > fields.c
gcc -std=c11 -O1 -mms-bitfields -DNATIVE_CALLER fields.c -o fields
./fields
printf '%s\n' 'Clang folds the layout check to zero for thirteen targets and the bit-field check for seven.'
