#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Sourced by both backend checks. The guest embeds the same C objects.
option_objects() (
    examples=book/src/examples
    sed 's/tag = 1;/tag = 2;/' "$examples/option-codec.sigmal" > "$work/bad-tag.sigmal"
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    "$cc" -std=c11 -ffreestanding -fPIC -O2 -Wall -Wextra -Werror \
        -c "$examples/option-adapter.c" -o "$work/adapter.elf.o"
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -O2 -std=c11 \
        -Wall -Wextra -Werror -c "$examples/option-adapter.c" -o "$work/adapter.wasm.o"
    # The Sigmal entry imports an unsigned word. Preserve the caller's exit code.
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -O2 -std=c11 \
        -Wall -Wextra -Werror -I"$examples" -c -x c - -o "$work/caller.wasm.o" <<'EOF'
#include "check-option-wire.c"
uint32_t runCaller(void) { return (uint32_t)check_option_wire(); }
EOF
)

check_option() (
    examples=book/src/examples
    src=$examples/option-codec.sigmal
    sed '/sameByte w\.payload 0/,/^[[:space:]]*};/s/False => invalid;/False => ok none;/' "$src" > "$work/padded.sigmal"

    pair() {
        printf '.words.%s\n' "$2" | PATH=/nonexistent "$cli" "$@" \
            --unit "wireInputs=$examples/option-inputs.sigmal" --unit "codec=$codec" \
            --unit "words=$examples/option-words.sigmal"
    }
    codec=$work/bad-tag.sigmal
    if pair wasm32-object decodePair 2 > "$work/rejected.o" 2> "$work/err"; then exit 1; fi
    test ! -s "$work/rejected.o"
    grep -q 'codec:.*expression does not have the expected type' "$work/err"

    # The pointer adapter always supplies bytes. Exercise oversized words directly.
    codec=$src
    pair wasm32 decodePair 2 > "$work/decode.wasm"
    pair wasm32 encodePair 1 > "$work/encode.wasm"
    test "$(wasm-interp "$work/decode.wasm" -r decodePair -a i32:257 -a i32:0)" = 'decodePair(i32:257, i32:0) => i32:257'
    test "$(wasm-interp "$work/decode.wasm" -r decodePair -a i32:1 -a i32:256)" = 'decodePair(i32:1, i32:256) => i32:257'
    test "$(wasm-interp "$work/encode.wasm" -r encodePair -a i32:300)" = 'encodePair(i32:300) => i32:65536'

    observe() {
        "$cc" -std=c11 -O2 -Wall -Wextra -Werror "$examples/check-option-wire.c" "$1" -o "$work/wire"
        result=0
        "$work/wire" || result=$?
        test "$result" -eq "$3"
        wasm-validate "$2"
        wasm-objdump -x "$2" > "$work/module"
        if grep -Eq '^(Import|Start)(\[|:)' "$work/module"; then exit 1; fi
        test "$(wasm-interp "$2" -r runWire)" = "runWire() => i32:$3"
    }
    for codec in "$src" "$work/padded.sigmal"; do
        pair x86_64-object decodePair 2 > "$work/decode.o"
        pair x86_64 encodePair 1 --object "decode=$work/decode.o" \
            --object "adapter=$work/adapter.elf.o" > "$work/option.so"
        pair wasm32-object decodePair 2 > "$work/decode.o"
        pair wasm32-object encodePair 1 > "$work/encode.o"
        PATH=/nonexistent "$cli" wasm32 runWire 0 --import-u32 runCaller \
            --object "decode=$work/decode.o" --object "encode=$work/encode.o" \
            --object "adapter=$work/adapter.wasm.o" --object "caller=$work/caller.wasm.o" \
            < "$examples/return-word.sigmal" > "$work/option.wasm"
        if [ "$codec" = "$src" ]; then
            observe "$work/option.so" "$work/option.wasm" 0
            if [ "$#" -eq 2 ]; then
                observe "$1" "$2" 0
                cmp "$1" "$work/option.so"
                cmp "$2" "$work/option.wasm"
            fi
        else
            # This modification preserves the proof but accepts 00 01.
            observe "$work/option.so" "$work/option.wasm" 1
        fi
    done
    echo 'Option round trip checked. C and Wasm agreed on 65536 pairs and rejected the padded decoder.'
)
