# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Build the existing 64-bit C oracle with a caller for the two Sigmal functions.
division_objects() (
    examples=book/src/examples
    awk '/^\/\/--- / { copy = ($2 == "check.c"); next } copy' \
        "$examples/wasm-i32-operations.txt" > "$work/check.c"
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    set -- -std=c11 -ffreestanding -O2 -Wall -Wextra -Werror -I"$work" -c "$examples/check-division.c"
    "$cc" -fPIC "$@" -o "$work/division.elf.o"
    "$clang" --target=wasm32-unknown-unknown "$@" -o "$work/division.wasm.o"
)

check_division() (
    prefix=${1-}
    examples=book/src/examples
    set -- --unit "types=$examples/option-inputs.sigmal" --unit "division=$examples/word-division.sigmal" \
        --unit "entry=$examples/division-entry.sigmal"
    "$cli" check "$@" < "$examples/division-proof.sigmal"
    for t in x86_64 wasm32; do
        printf '.entry (.division.quotient)\n' |
            "$cli" "$t-object" wordQuotient 2 --callback-u32 fail/1 "$@" > "$work/quot.o"
        printf '.entry (.division.remainder)\n' |
            "$cli" "$t-object" wordRemainder 2 --callback-u32 fail/1 "$@" > "$work/rem.o"
        printf '.machine.shiftLeft\n' | "$cli" "$t-object" shiftLeft 2 > "$work/shl.o"
        case $t in
            x86_64) tag=elf; suffix=so ;;
            wasm32) tag=wasm; suffix=wasm ;;
        esac
        "$cli" "$t" checkSigned 0 --import-u32 runWords \
            --object "quotient=$work/quot.o" --object "remainder=$work/rem.o" \
            --object "shift=$work/shl.o" --object "caller=$work/division.$tag.o" \
            < "$examples/return-word.sigmal" > "$work/signed.$suffix"
    done
    if [ -n "$prefix" ]; then
        cmp "$work/signed.so" "$work/${prefix}signed.so"
        cmp "$work/signed.wasm" "$work/${prefix}signed.wasm"
    fi
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$work/${prefix}signed.so" -o "$work/check-signed" <<'EOF'
#include <stdint.h>
extern uint32_t checkSigned(void);
int main(void) { return (int)checkSigned(); }
EOF
    "$work/check-signed"
    test "$(wasm-interp "$work/${prefix}signed.wasm" -r checkSigned)" = 'checkSigned() => i32:0'
    echo 'Signed quotient, remainder, fault callbacks and shifts passed on Wasm and x86-64.'
)
