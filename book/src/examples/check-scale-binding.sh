#!/bin/sh
# Checks a serialized import with floating-point parameters against a C
# implementation on x86-64 and against the import a Wasm module declares.
set -eu

examples=$(CDPATH='' cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-scale.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd "$work"

rustc --edition=2021 -Dwarnings "$examples/binding-description.rs" -o binding-description
printf '%s\n' 'double scale(double value, float factor) { return value * factor; }' > scale.c
printf '%s\n' 'extern double scale(double, float);' \
    'double twice(double value) { return scale(value, 2.0f); }' > user.c

# The caller's prototype comes from the description. It passes 1.5 and 2 and expects 3.
./binding-description native-scale > caller.c
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror caller.c scale.c -o caller
./caller
# A description that claims a float result reads the wrong register width.
./binding-description native-scale single > single.c
"${CC:-cc}" -std=c11 -O2 -c single.c -o single.o
"${CC:-cc}" -std=c11 -O2 -c scale.c -o scale.o
"${CC:-cc}" single.o scale.o -o single
if ./single; then exit 1; fi

clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -c user.c -o user.o
wasm-ld --no-entry --export=twice --allow-undefined user.o -o user.wasm
wasm-objdump -x user.wasm > user.txt
./binding-description wasm-scale user.txt
if ./binding-description wasm-scale user.txt single 2>/dev/null; then exit 1; fi
printf '%s\n' 'The native caller and the Wasm import agree with the binding.'
