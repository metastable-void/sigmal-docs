#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run from the workspace root. Pass --llvm to exercise both backends.
set -eu
case ${1-} in
    ''|--llvm) ;;
    *) echo 'usage: sh compiler/check.sh [--llvm]' >&2; exit 2 ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd)
cc=${CC:-cc}
case $(uname -s) in
    Darwin|FreeBSD|NetBSD|OpenBSD) host_libs="-lm -lpthread" ;;
    *) host_libs="-ldl -lm -lpthread" ;;
esac
bin=${CARGO_TARGET_DIR:-target}/debug
cli=$bin/sigmalc

check_c() {
    # LDFLAGS and the remaining arguments supply the host link libraries.
    "$cc" -std=c11 -Wall -Wextra -Werror compiler/c-api/test.c \
        "$bin/libsigmal_c_api.a" ${LDFLAGS-} "$@" $host_libs -o "$work/client"
    (
        cd "$work"
        printf '%s\n' 'unrelated host file' > sentinel
        cp sentinel sigmal.o
        cp sentinel sigmal-output
        LLD_REPRODUCE=unwanted.tar "$work/client"
        cmp sentinel sigmal.o
        cmp sentinel sigmal-output
        test ! -e unwanted.tar
    )
}

cargo test --locked --offline --workspace --features cli
cargo build --locked --offline --workspace --features cli
sh compiler/tests/cli.sh "$cli"
check_c
if [ "${1-}" != --llvm ]; then
    exit 0
fi

cargo test --locked --offline --workspace --all-features
cargo build --locked --offline --workspace --all-features
libdir=$("${LLVM_CONFIG:-llvm-config-20}" --libdir)
check_c -DTEST_LLVM "-L$libdir" -lLLVM-20 -lstdc++ -lz -lzstd
src=book/src/examples/add-two.sigmal
"$cli" wasm32 addTwo 1 < "$src" > "$work/add.wasm"
wasm-validate "$work/add.wasm"
for pair in 40:42 41:43 4294967295:1; do
    input=${pair%:*}
    output=${pair#*:}
    result=$(wasm-interp "$work/add.wasm" -r addTwo -a "i32:$input")
    test "$result" = "addTwo(i32:$input) => i32:$output"
done
"$cli" x86_64 addTwo 1 < "$src" > "$work/libadd.so"
src=book/src/examples/compare-words.sigmal
"$cli" wasm32 compare 2 < "$src" > "$work/compare.wasm"
wasm-validate "$work/compare.wasm"
words='0 1 2147483647 2147483648 4294967295'
for x in $words; do
    for y in $words; do
        if [ "$x" -lt "$y" ]; then expected=0
        elif [ "$x" -eq "$y" ]; then expected=1
        else expected=2
        fi
        result=$(wasm-interp "$work/compare.wasm" -r compare -a "i32:$x" -a "i32:$y")
        test "$result" = "compare(i32:$x, i32:$y) => i32:$expected"
    done
done
"$cli" x86_64 compare 2 < "$src" > "$work/libcompare.so"
"$cc" -std=c11 -Wall -Wextra -Werror compiler/tests/call.c -L"$work" -ladd -lcompare -o "$work/call"
LD_LIBRARY_PATH=$work${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH} "$work/call"
echo 'Rust, C, Wasm and x86-64 ELF checks passed.'
