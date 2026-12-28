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
work=$(mktemp -d "$(dirname "$archive")/.sigmal-c-api.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' 1 2 15

# Keep the optional LLVM backend separate. Link reachable Rust sections into
# one member, expose only the C API, and leave the host hooks unresolved.
ar t "$archive" > "$work/members"
cp "$archive" "$work/rust.a"
if grep -Fxq backend.o "$work/members"; then
    bin=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    archive_tool=$bin/llvm-ar
    names_tool=$bin/llvm-nm
    copy_tool=$bin/llvm-objcopy
    "$archive_tool" p "$archive" backend.o > "$work/backend.o"
    "$archive_tool" d "$work/rust.a" backend.o
else
    archive_tool=ar
    names_tool=nm
    copy_tool=objcopy
fi
"$names_tool" --defined-only --extern-only -P \
    "$work/rust.a" > "$work/defined"
awk '$1 ~ /^sigmal_/ && $1 !~ /:$/ { print $1 }' "$work/defined" |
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
"$copy_tool" --keep-global-symbols="$work/globals" \
    "$work/rust.o" "$work/private.o"
if [ -f "$work/backend.o" ]; then
    "$archive_tool" rcs "$work/ready.a" "$work/private.o" "$work/backend.o"
else
    # A missing backend must not leave unresolved compiler or linker calls.
    "$names_tool" --undefined-only -P "$work/private.o" > "$work/undefined"
    if awk 'NF && $1 !~ /:$/ && $1 != "sigmal_alloc" && $1 != "sigmal_free" && $1 != "sigmal_abort" { print $1; bad = 1 } END { exit bad }' \
        "$work/undefined"; then :; else
        echo 'bare C archive has unresolved non-host symbols' >&2
        exit 1
    fi
    "$archive_tool" rcs "$work/ready.a" "$work/private.o"
fi
"$names_tool" --defined-only --extern-only -P \
    "$work/ready.a" > "$work/exported"
awk 'NF && $1 !~ /:$/ && $1 !~ /^sigmal_/ { print $1; bad = 1 } END { exit bad }' \
    "$work/exported"
awk '$1 ~ /^sigmal_/ && $1 !~ /:$/ { print $1 }' "$work/exported" |
    LC_ALL=C sort -u > "$work/ready-globals"
LC_ALL=C comm -23 "$work/globals" "$work/ready-globals" > "$work/missing"
if [ -s "$work/missing" ]; then
    echo 'bare C archive lost a C API export' >&2
    cat "$work/missing" >&2
    exit 1
fi
mv "$work/ready.a" "$prepared"
