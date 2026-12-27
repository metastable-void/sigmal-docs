#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# DECISION(2026-12-28): Hide bare Rust internals from C. Why: soft-float helpers use a different ABI.
set -eu

if [ "$#" -ne 1 ] || [ ! -f "$1" ]; then
    echo 'usage: sh compiler/prepare-bare-c-api.sh PATH-TO-BARE-STATICLIB' >&2
    exit 2
fi
archive=$1
case $archive in
    *.a) prepared=${archive%.a}-prepared.a ;;
    *) echo 'bare C archive path must end in .a' >&2; exit 2 ;;
esac
rm -f "$prepared"
bin=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
work=$(mktemp -d "$(dirname "$archive")/.sigmal-c-api.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' 1 2 15

# Keep the LLVM backend separate. Link reachable Rust sections into one member,
# then expose only the C API. C callers must use their own float ABI helpers.
"$bin/llvm-ar" p "$archive" backend.o > "$work/backend.o"
cp "$archive" "$work/rust.a"
"$bin/llvm-ar" d "$work/rust.a" backend.o
"$bin/llvm-nm" --defined-only --extern-only --just-symbol-name \
    "$work/rust.a" > "$work/defined"
awk '/^sigmal_/ && $0 !~ /:$/ { print }' "$work/defined" |
    LC_ALL=C sort -u > "$work/globals"
if ! grep -Fxq sigmal_compile "$work/globals"; then
    echo 'bare C archive has no sigmal_compile export' >&2
    exit 1
fi
set --
while IFS= read -r name; do
    set -- "$@" -u "$name"
done < "$work/globals"
ld -r --gc-sections --force-group-allocation "$@" -o "$work/rust.o" \
    --whole-archive "$work/rust.a" --no-whole-archive
"$bin/llvm-objcopy" --keep-global-symbols="$work/globals" \
    "$work/rust.o" "$work/private.o"
"$bin/llvm-ar" rcs "$work/ready.a" "$work/private.o" "$work/backend.o"
"$bin/llvm-nm" --defined-only --extern-only --just-symbol-name \
    "$work/ready.a" > "$work/exported"
awk 'NF && $0 !~ /:$/ && $0 !~ /^sigmal_/ { print; bad = 1 } END { exit bad }' \
    "$work/exported"
awk '/^sigmal_/ && $0 !~ /:$/ { print }' "$work/exported" |
    LC_ALL=C sort -u > "$work/ready-globals"
comm -23 "$work/globals" "$work/ready-globals" > "$work/missing"
if [ -s "$work/missing" ]; then
    echo 'bare C archive lost a C API export' >&2
    cat "$work/missing" >&2
    exit 1
fi
mv "$work/ready.a" "$prepared"
