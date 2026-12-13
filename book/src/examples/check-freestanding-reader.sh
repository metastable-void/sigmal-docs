#!/bin/sh
set -eu

examples=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-reader.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd "$work"

rustc --edition=2021 -Dwarnings "$examples/read-identity.rs" -o hosted
./hosted < "$examples/closed-identity.sigmal" > expected.txt

# A combined replay supplies the exact translation inserted into LevelReplay.agda.
if [ "$#" -eq 0 ]; then
    rustc --edition=2021 -Dwarnings "$examples/read-levels.rs" -o levels
    ./levels --finite "$examples/level-identity.sigmal" "$examples/level-api.sigmal" \
        "$examples/level-client.sigmal" > levels.txt
    set -- "$PWD/levels.txt"
fi

build_reader() {
    rustc --edition=2021 -Dwarnings --cfg identity_reader_no_std --crate-name "$1" \
        --crate-type=rlib --target "$3" -C opt-level=s -C panic=abort \
        "$examples/$2.rs" -o "lib$1-$3.rlib"
}
for target in x86_64-unknown-none wasm32-unknown-unknown; do
    build_reader sigmal_reader read-identity "$target"
    build_reader levels read-levels "$target"
done

"${CLANG:-clang}" --target=wasm32-unknown-unknown -std=c11 -Oz -ffreestanding \
    -Wall -Wextra -Werror -c "$examples/check-reader-location.c" -o caller.o
SIGMAL_READER_ORACLE="$PWD/expected.txt" SIGMAL_LEVEL_ORACLE="$1" \
    rustc --edition=2021 -Dwarnings \
    --target wasm32-unknown-unknown --crate-type=cdylib -C opt-level=s -C panic=abort \
    --extern sigmal_reader=libsigmal_reader-wasm32-unknown-unknown.rlib \
    --extern levels=liblevels-wasm32-unknown-unknown.rlib -C link-arg=caller.o \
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

# All five resolver requests share one instance.
actual=$(wasm-interp reader.wasm --run-export=check_units)
if [ "$actual" != 'check_units() => i32:0' ]; then
    printf '%s\n' "$actual" >&2
    exit 1
fi
printf '%s\n' 'Bare Wasm passed the Rust and C proof tests and the three-unit resolver tests.'
