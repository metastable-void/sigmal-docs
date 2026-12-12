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
x86_64 arm64-apple-macos
x86_64 aarch64-unknown-linux-gnu
x86_64 riscv64-unknown-linux-gnu
wasm32 wasm32-unknown-unknown
win64 x86_64-pc-windows-msvc
win64 aarch64-pc-windows-msvc
ppc64 powerpc64-unknown-linux-gnu
ppc64 mips64-unknown-linux-gnuabi64
ppc64 s390x-unknown-linux-gnu
ppc64 aarch64_be-unknown-linux-gnu
TARGETS

# A description for another data model or byte order must not fold to zero.
[ "$(fold x86_64 x86_64-pc-windows-msvc)" != 0 ]
[ "$(fold win64 x86_64-unknown-linux-gnu)" != 0 ]
[ "$(fold x86_64 powerpc64-unknown-linux-gnu)" = 2002 ]
printf '%s\n' 'Clang folds the layout check to zero for thirteen targets.'
