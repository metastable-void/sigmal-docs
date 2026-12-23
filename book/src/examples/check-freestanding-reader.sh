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

sh "$examples/extract-row-fixture.sh" "$examples/hosted-memory-link.txt" parts
build_c() {
    "${CLANG:-clang}" --target=wasm32-unknown-unknown -std=c11 -Oz -ffreestanding \
        -Wall -Wextra -Werror -c "$1" -o "$2"
}
build_c "$examples/check-reader-location.c" caller.o
build_c parts/row.c row.o
build_reader delivery borrowed-delivery wasm32-unknown-unknown
SIGMAL_READER_ORACLE="$PWD/expected.txt" SIGMAL_LEVEL_ORACLE="$1" \
    rustc --edition=2021 -Dwarnings \
    --target wasm32-unknown-unknown --crate-type=cdylib -C opt-level=s -C panic=abort \
    --extern sigmal_reader=libsigmal_reader-wasm32-unknown-unknown.rlib \
    --extern levels=liblevels-wasm32-unknown-unknown.rlib -C link-arg=caller.o \
    --extern delivery=libdelivery-wasm32-unknown-unknown.rlib -C link-arg=row.o \
    "$examples/check-freestanding-reader.rs" -o reader.wasm

# Exercise 32-bit positions, references under a lambda and deep package terms.
rustc --edition=2021 -Dwarnings --cfg proof_positions_wasm --target wasm32-unknown-unknown \
    -C opt-level=s -C panic=abort "$examples/proof-package.rs" -o package.wasm
for module in reader.wasm package.wasm; do
    wasm-objdump -h "$module" > sections
    if grep -Eq '^[[:space:]]*Import[[:space:]]' sections; then
        printf '%s requested a host import\n' "$module" >&2
        exit 1
    fi
done

# Each run starts a fresh instance. Match the returned value so a trap fails the test.
check_run() {
    expected=$1
    shift
    actual=$(wasm-interp "$@")
    if [ "$actual" != "$expected" ]; then
        printf 'Expected %s\nReceived %s\n' "$expected" "$actual" >&2
        exit 1
    fi
}
check() {
    check_run "check_reader(i32:$1, i32:$2) => i32:$3" reader.wasm \
        --run-export=check_reader --argument="i32:$1" --argument="i32:$2"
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

# Keep requests in each series on the same instance.
check_run 'check_proof() =>' reader.wasm --run-export=check_proof
check_run 'check_levels() =>' reader.wasm --run-export=check_levels
check_run 'check_calls() =>' reader.wasm --run-export=check_calls
check_run 'check_records() =>' reader.wasm --run-export=check_records
check_run 'check_units() => i32:0' reader.wasm --run-export=check_units
check_run 'check_rows() =>' reader.wasm --run-export=check_rows
check_run 'check_resume() =>' reader.wasm --run-export=check_resume
check_run 'nested_package() =>' package.wasm --run-export=nested_package
check_run 'profile_and_import_positions() =>' package.wasm --run-export=profile_and_import_positions
check_run 'direct_evidence_under_a_binder() =>' package.wasm --run-export=direct_evidence_under_a_binder
printf '%s\n' 'Bare Wasm passed the Rust and C proof tests, three-unit resolver tests, C input tests and package checks.'
