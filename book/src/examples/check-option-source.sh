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

# Change only the padding check. Keep the rejection of unknown tags.
padding_arm() {
    expr=$(printf '%s\n' "$1" | sed 's|[\\&/]|\\&|g')
    sed "/sameByte w\\.payload 0/,/^[[:space:]]*};/s/False => invalid;/False => $expr;/" \
        "$examples/option-codec.sigmal" > "$2.sigmal"
    if cmp -s "$examples/option-codec.sigmal" "$2.sigmal"; then exit 1; fi
}

# The round trip cannot reach these ill-typed error branches.
reject_padding() {
    padding_arm "$1" wrong
    if ./translate < wrong.sigmal > wrong.rs 2> wrong.error; then exit 1; fi
    test ! -s wrong.rs
    grep -Fq "$2" wrong.error
}
reject_padding 'Result.Err U8 Unit unit' 'decode: inconsistent result types'
reject_padding '(^ (sameByte 0 0) { True => ok; False => 7; }) none' 'decode: inconsistent result types in Bool match'
reject_padding '(^ (sameByte 0 0) { True => &{ f = ok; }; False => &{ f = 7; }; }).f none' 'decode: inconsistent result types in Bool match'
reject_padding 'Result.Err MaybeByte (^ (sameByte 0 0) { True => Unit; False => 7; }) unit' 'decode: inconsistent result types in Bool match'
reject_padding 'Result.Err MaybeByte ((^ (sameByte 0 0) { True => &{ A = Unit; }; False => &{ A = 7; }; }).A) unit' 'decode: inconsistent result types in Bool match'

# Neither None carries a payload from which Rust could infer its element type.
padding_arm '^ (^ (sameByte w.payload 0) { True => Option.None U8; False => Option.None U8; }) { None => invalid; Some(_b) => invalid; }' typed
padding_arm 'ok none' padded
padding_arm '(^ (some 3) { Some(b) => &{ f = Result.Err MaybeByte Unit; tag = b; }; None => &{ tag = 0; f = Result.Err MaybeByte Unit; }; }).f unit' projected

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
./translate < projected.sigmal > projected.rs
cmp checked/unit.rs projected.rs
build "$work/typed.sigmal" typed 0
# The caller's first check fails at the pair 00 01.
build "$work/padded.sigmal" padded 1
printf '%s\n' 'The proof, both target callers, and the type and padding controls passed.'
