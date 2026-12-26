#!/bin/sh
set -eu

examples=$(CDPATH='' cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-checksum.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cli=
if [ "$#" -ne 0 ]; then
    if [ "$1" != --compiler ] || { [ "$#" -ne 2 ] && [ "$#" -ne 4 ]; }; then
        echo 'usage: check-checksum.sh [--compiler PATH [GUEST_WASM GUEST_ELF]]' >&2
        exit 2
    fi
    case $2 in /*) cli=$2 ;; *) cli=$PWD/$2 ;; esac
    if [ "$#" -eq 4 ]; then
        cp "$3" "$work/guest.wasm"
        cp "$4" "$work/guest.so"
    fi
fi
cd "$work"

rustc --edition=2021 -Dwarnings --test "$examples/binding-description.rs" -o check-binding
./check-binding

rustc --edition=2021 -Dwarnings "$examples/binding-description.rs" -o binding-description
cp "$examples/checksum.sigmal" sum.sigmal
sed 's/wrapAdd acc (widen byte)/wrapAdd (wrapAdd acc acc) (widen byte)/; s/step 0 input/step 1 input/' sum.sigmal > twice.sigmal
cp "$examples/list-byte-fold.sigmal" list.sigmal
if cmp -s sum.sigmal twice.sigmal; then exit 1; fi

if [ -z "$cli" ]; then
    lld=${LLD:-$(rustc --print target-libdir)/../bin/rust-lld}
    rustc --edition=2021 -Dwarnings --test "$examples/read-checksum.rs" -o check-source
    ./check-source
    rustc --edition=2021 -Dwarnings "$examples/read-checksum.rs" -o translate

    # A 32-bit reader must reject grant positions whose low bits name valid parameters.
    rustc --edition=2021 -Dwarnings --cfg binding_positions_wasm --target wasm32-unknown-unknown \
        -C opt-level=s -C panic=abort "$examples/binding-description.rs" -o binding.wasm
    [ "$(wasm-interp binding.wasm --run-export=grant_positions)" = 'grant_positions() =>' ]

    # Inspect the pending action and run it twice with an instrumented reader.
    # This reader uses a logical key as its base. The foreign entry uses an address.
    ./translate < sum.sigmal > instrumented.rs
    cat >> instrumented.rs <<'RUST'
#[test]
fn run_in_order() {
    let data = [17u8, 42, 255];
    let pending = make(Bytes { base: "packet", len: data.len() });
    let mut reads = 0;
    for _ in 0..2 {
        let result = pending.run(|p, i| {
            assert_eq!(*p, "packet");
            assert_eq!(i, reads % 3);
            reads += 1;
            data[i]
        });
        assert_eq!(result, 314);
    }
    assert_eq!(reads, 6);
    assert_eq!(make(Bytes { base: (), len: 0 }).run(|_, _| panic!()), 0);
}
RUST
    rustc --edition=2021 -Dwarnings --test instrumented.rs -o instrumented
    ./instrumented
fi

# The native grant can be large enough for the original sum to wrap.
cat > wrap.c <<'C'
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern uint32_t checksum(const uint8_t *, size_t);
static uint8_t data[UINT32_MAX / UINT8_MAX + 1];

int main(void) {
    memset(data, UINT8_MAX, sizeof data);
    return checksum(data, sizeof data - 1) != UINT32_MAX
        || checksum(data, sizeof data) != 254;
}
C

# Independent expected answers for acc := 2*acc + byte (modulo 2^32).
# With seed 1, the exact result for 32 bytes of 255 is 2^32 + 255*(2^32-1).
sed 's/!= 314/!= 415/; s/!= 297/!= 343/; s/!= 0;/!= 1;/; /return checksum/i\
    uint8_t ff[32];\
    for (size_t i = 0; i < sizeof ff; ++i) ff[i] = 255;\
    if (checksum(ff, sizeof ff) != UINT32_C(0xffffff01)) return 1;
' "$examples/check-checksum.c" > twice.c
sed 's/i32.const 314/i32.const 415/; s/i32.const 297/i32.const 343/; s/(i32.const 0))$/(i32.const 1))/' \
    "$examples/check-checksum.wast" > twice.wast
cat >> twice.wast <<'WAST'
(module (import "subject" "memory" (memory 1 1))
  (data (i32.const 32768) "\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff"))
(assert_return (invoke $caller "call" (i32.const 32768) (i32.const 32)) (i32.const 0xffffff01))
WAST

build() (
    dir=$1
    unit=$2
    mkdir "$dir"
    cd "$dir"
    if [ "$dir" = first ] && [ -f "$work/guest.wasm" ]; then
        cp "$work/guest.so" libsubject.so
        cp "$work/guest.wasm" subject.wasm
    elif [ -n "$cli" ]; then
        compile() {
            PATH=/nonexistent "$cli" "$1" checksum bytes \
                --unit "checksumInputs=$examples/checksum-inputs.sigmal" < "$work/$unit.sigmal"
        }
        compile x86_64 > libsubject.so
        compile wasm32 > subject.wasm
    else
        "$work/translate" < "$work/$unit.sigmal" > unit.rs
        object() {
            rustc --crate-name subject --edition=2021 --crate-type=lib --emit=obj \
                --remap-path-prefix "$PWD=/sigmal" --target "$1" -C opt-level=2 \
                -C panic=abort -C overflow-checks=yes "$2" unit.rs -o "$3"
        }
        object x86_64-unknown-linux-gnu -Crelocation-model=pic elf.o
        "$lld" -flavor gnu -shared --no-undefined --build-id=sha1 elf.o -o libsubject.so
        object wasm32-unknown-unknown -Crelocation-model=static wasm.o
        "$lld" -flavor wasm --no-entry --export=checksum --export-memory -z stack-size=16384 \
            --initial-memory=65536 --max-memory=65536 wasm.o -o subject.wasm
    fi
    readelf -Wd --dyn-syms libsubject.so > elf.txt
    if grep -q '(NEEDED)' elf.txt; then exit 1; fi
    awk '$1 ~ /^[1-9][0-9]*:$/ {
        if ($4 == "FUNC" && $5 == "GLOBAL" && $7 != "UND" && $8 == "checksum") ok++;
        else exit 1
    } END { if (ok != 1) exit 1 }' elf.txt
    "${CC:-cc}" -std=c11 -Wall -Wextra -Werror "$3" ./libsubject.so -o caller
    ./caller
    # A caller declared from the serialized binding alone links and gets the same sum.
    if [ "$unit" = sum ]; then
        "$work/binding-description" native > described.c
        "${CC:-cc}" -std=c11 -Wall -Wextra -Werror described.c ./libsubject.so -o described
        ./described
        # Diagnose an incompatible prototype before a call can use it.
        sed -n '/^extern .* checksum(/p' "$examples/check-checksum.c" > expected.h
        test -s expected.h
        cat described.c expected.h > matching.c
        "${CC:-cc}" -std=c11 -pedantic-errors -c matching.c
        "$work/binding-description" native swapped > swapped.c
        "${CC:-cc}" -std=c11 -pedantic-errors -c swapped.c
        cat swapped.c expected.h > conflicting.c
        if "${CC:-cc}" -std=c11 -pedantic-errors -c conflicting.c 2> conflict.log; then
            echo 'accepted reversed parameters for checksum' >&2
            exit 1
        fi
        "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$work/wrap.c" ./libsubject.so -o wrap
        ./wrap
    fi

    wasm-objdump -x subject.wasm > wasm.txt
    if grep -Eq '^(Import|Start)(\[|:)' wasm.txt; then exit 1; fi
    if [ -n "$cli" ]; then
        if grep -Eq '^Data\[' wasm.txt; then exit 1; fi
        awk '/<__stack_pointer> - init i32=/ {
            sub(/^.*i32=/, ""); if ($0 + 0 <= 32768) ok = 1
        } END { if (!ok) exit 1 }' wasm.txt
    fi
    grep -Fx 'Memory[1]:' wasm.txt >/dev/null
    grep -F 'pages: initial=1 max=1' wasm.txt >/dev/null
    grep -Fx 'Export[2]:' wasm.txt >/dev/null
    "$work/binding-description" wasm wasm.txt
    if "$work/binding-description" wasm wasm.txt wide 2>/dev/null; then exit 1; fi
    # Pass the linked bytes to the test runner, including all custom sections.
    {
        printf '(module binary "'
        od -A n -v -t x1 subject.wasm | awk '{for(i=1;i<=NF;i++) printf "\\%s", $i}'
        printf '")\n'
        cat "$4"
        if [ "$unit" = sum ]; then
            # Check both the last byte and the entire exchange buffer.
            cat <<'WAST'
(module (import "subject" "memory" (memory 1 1))
  (data (i32.const 65535) "\80"))
(assert_return (invoke $caller "call" (i32.const 65535) (i32.const 1)) (i32.const 128))
(assert_return (invoke $caller "call" (i32.const 32768) (i32.const 32768)) (i32.const 442))
WAST
        fi
        if [ "$unit" = list ]; then
            cat <<'WAST'
(module (import "subject" "memory" (memory 1 1))
  (data (i32.const 65535) "\80"))
(assert_return (invoke $caller "call" (i32.const 65535) (i32.const 1)) (i32.const 130))
WAST
        fi
    } > call.wast
    wast2json call.wast -o call.json
    cmp subject.wasm call.0.wasm
    spectest-interp call.json
)

for dir in first second; do
    build "$dir" sum "$examples/check-checksum.c" "$examples/check-checksum.wast"
done
cmp first/libsubject.so second/libsubject.so
cmp first/subject.wasm second/subject.wasm
build changed twice "$work/twice.c" "$work/twice.wast"
if [ -n "$cli" ]; then
    build list list "$work/twice.c" "$work/twice.wast"
fi
printf '%s\n' 'Source, both linked targets, and the order and overflow controls passed.'
