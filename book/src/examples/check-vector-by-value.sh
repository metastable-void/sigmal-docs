#!/bin/sh
# Passes a vector by value between objects built by GCC and Clang on x86-64, with and
# without AVX. Every pairing must agree on 16 bytes, and some pairing must disagree on 32.
set -eu

examples=$(CDPATH='' cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-vector.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd "$work"

wide_failures=0
for callee in gcc clang 'gcc -mavx' 'clang -mavx'; do
    $callee -O1 -w -DCALLEE -c "$examples/vector-by-value.c" -o callee.o
    for caller in gcc clang 'gcc -mavx' 'clang -mavx'; do
        $caller -O1 -w -DCALLER -c "$examples/vector-by-value.c" -o caller.o
        cc callee.o caller.o -o narrow
        ./narrow || { echo "16 bytes: $callee and $caller disagree" >&2; exit 1; }
        $caller -O1 -w -DCALLER -DWIDE -c "$examples/vector-by-value.c" -o caller.o
        cc callee.o caller.o -o wide
        ./wide 2> /dev/null || wide_failures=$((wide_failures + 1))
    done
done
echo "16 bytes: 16 of 16 pairings agree; 32 bytes: $wide_failures of 16 disagree"
[ "$wide_failures" -gt 0 ]
