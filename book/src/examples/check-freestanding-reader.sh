#!/bin/sh
set -eu

examples=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-reader.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd "$work"

rustc --edition=2021 -Dwarnings "$examples/read-identity.rs" -o hosted
./hosted < "$examples/closed-identity.sigmal" > expected.txt

build_reader() {
    rustc --edition=2021 -Dwarnings --cfg identity_reader_no_std --crate-name sigmal_reader \
        --crate-type=rlib --target "$1" -C opt-level=s -C panic=abort \
        "$examples/read-identity.rs" -o "$2"
}
build_reader x86_64-unknown-none libreader_x86.rlib
build_reader wasm32-unknown-unknown libsigmal_reader.rlib

"${CLANG:-clang}" --target=wasm32-unknown-unknown -std=c11 -Oz -ffreestanding \
    -Wall -Wextra -Werror -c "$examples/check-reader-location.c" -o caller.o
SIGMAL_READER_ORACLE="$PWD/expected.txt" rustc --edition=2021 -Dwarnings \
    --target wasm32-unknown-unknown --crate-type=cdylib -C opt-level=s -C panic=abort \
    --extern sigmal_reader=libsigmal_reader.rlib -C link-arg=caller.o \
    "$examples/check-freestanding-reader.rs" -o reader.wasm

wasm-objdump -h reader.wasm > sections
if grep -Eq '^[[:space:]]*Import[[:space:]]' sections; then
    printf '%s\n' 'The reader requested a host import' >&2
    exit 1
fi

# Each run starts a fresh instance. Match the returned value so a trap fails the test.
check() {
    actual=$(wasm-interp reader.wasm --run-export=check_reader --argument="i32:$1" --argument="i32:$2")
    expected="check_reader(i32:$1, i32:$2) => i32:$3"
    if [ "$actual" != "$expected" ]; then
        printf 'Expected %s\nReceived %s\n' "$expected" "$actual" >&2
        exit 1
    fi
}
# API 0 calls Rust directly. API 1 enters through C.
# Unchanged input and expected term.
check 0 0 0
check 1 0 0
# Invalid first UTF-8 byte.
check 0 1 2
check 1 1 1
# Changed first byte in the expected term.
check 0 2 1
check 1 2 1
printf '%s\n' 'Bare Wasm reader passed both interfaces and their negative controls.'
