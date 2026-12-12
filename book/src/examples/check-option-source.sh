#!/bin/sh
set -eu

examples=$(CDPATH='' cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-option.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
lld=${LLD:-$(rustc --print target-libdir)/../bin/rust-lld}
cd "$work"

rustc --edition=2021 -Dwarnings --test "$examples/read-option-codec.rs" -o check-source
./check-source
rustc --edition=2021 -Dwarnings "$examples/read-option-codec.rs" -o translate

# With an opaque comparison the proof must fail before any code is emitted.
if ./translate --opaque < "$examples/option-codec.sigmal" > opaque.rs 2> opaque.error; then exit 1; fi
grep -q 'roundTrip: arm None does not prove its claim' opaque.error

# This decoder accepts any padding after tag zero. The round-trip proof still holds.
sed 's/False => invalid;/False => ok none;/' "$examples/option-codec.sigmal" > padded.sigmal
if cmp -s "$examples/option-codec.sigmal" padded.sigmal; then exit 1; fi

# build UNIT EXPECTED: run the C caller on both targets and compare its result.
build() (
    mkdir "$2"
    cd "$2"
    "$work/translate" < "$1" > unit.rs
    object() {
        rustc --crate-name codec --edition=2021 -Dwarnings --crate-type=lib --emit=obj \
            --target "$1" -C opt-level=2 -C panic=abort unit.rs -o "$2"
    }
    object x86_64-unknown-linux-gnu codec.o
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$examples/check-option-wire.c" codec.o -o check-wire
    status=0
    ./check-wire || status=$?
    [ "$status" -eq "$3" ]

    object wasm32-unknown-unknown codec-wasm.o
    "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 \
        -Wall -Wextra -Werror -c "$examples/check-option-wire.c" -o caller.o
    "$lld" -flavor wasm --no-entry --export=check_option_wire caller.o codec-wasm.o -o wire.wasm
    if wasm-objdump -x wire.wasm | grep -Eq '^Import(\[|:)'; then exit 1; fi
    actual=$(wasm-interp wire.wasm --run-all-exports)
    [ "$actual" = "check_option_wire() => i32:$3" ]
)

build "$examples/option-codec.sigmal" checked 0
# The caller's first check fails at the pair 00 01.
build "$work/padded.sigmal" padded 1
printf '%s\n' 'The proof, both target callers, and the padding control passed.'
