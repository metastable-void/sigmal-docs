# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# The guest and the CLI link the same stateful C provider.
port_objects() (
    src=book/src/examples/port-provider.c
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    set -- -std=c11 -O2 -ffreestanding -Wall -Wextra -Werror -c "$src"
    "$cc" -fPIC "$@" -o "$work/ports.elf.o"
    "$clang" --target=wasm32-unknown-unknown "$@" -o "$work/ports.wasm.o"
    sed -e 's/uint32_t sendWord/void sendWord/' -e 's/    return 1;/    return;/' \
        "$src" > "$work/wrong-ports.c"
    "$clang" --target=wasm32-unknown-unknown -std=c11 -O2 -ffreestanding \
        -c "$work/wrong-ports.c" -o "$work/wrong-ports.o"
)

check_ports() (
    src=book/src/examples/port-transfer.sigmal
    "$cli" check --unit "transfer=$src" < book/src/examples/port-proof.sigmal
    guest_elf=${1-}
    guest_wasm=${2-}
    set -- transfer 2 --call-u32 samplePort/1 --call-u32 sendWord/2 --call-u32 finishTransfer/0
    if "$cli" wasm32 "$@" --object "ports=$work/wrong-ports.o" < "$src" \
            > "$work/unexpected.wasm" 2> "$work/err"; then exit 1; fi
    test ! -s "$work/unexpected.wasm"
    grep -q 'signature mismatch: sendWord' "$work/err"
    PATH=/nonexistent "$cli" x86_64 "$@" --object "ports=$work/ports.elf.o" < "$src" > "$work/transfer.so"
    PATH=/nonexistent "$cli" wasm32 "$@" --object "ports=$work/ports.wasm.o" < "$src" > "$work/transfer.wasm"
    if [ -n "$guest_elf" ]; then
        cmp "$guest_elf" "$work/transfer.so"
        cmp "$guest_wasm" "$work/transfer.wasm"
    else
        guest_elf=$work/transfer.so
        guest_wasm=$work/transfer.wasm
    fi
    wasm-validate "$guest_wasm"
    for pair in 0:0 1:0 3:4 40:42 4294967295:0; do
        port=${pair%:*}
        expected=${pair#*:}
        got=$(wasm-interp "$guest_wasm" -r transfer -a "i32:$port" -a i32:2)
        test "$got" = "transfer(i32:$port, i32:2) => i32:$expected"
    done
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$guest_elf" -o "$work/test-transfer" <<'EOF'
#include <stdint.h>
extern uint32_t transfer(uint32_t, uint32_t);
int main(void) {
    return transfer(0, 2) != 0 || transfer(40, 2) != 42 ||
           transfer(1, 99) != 42 || transfer(3, 7) != 9 ||
           transfer(0, 3) != 9 || transfer(UINT32_MAX, 2) != 0;
}
EOF
    "$work/test-transfer"
    echo 'Conditional calls preserved the order and arguments on Wasm and ELF.'
)

# Both branches pass a word to the same continuation. A second entry
# re-tests the original condition after the merge.
check_word_steps() (
    src=book/src/examples/word-steps.sigmal
    sed 's/eight (eight (eight done)) x/step (\\ (_ : U32) -> R = ^ (eqWord x 0) { True => done 1; False => done 2; }) x/' \
        "$src" > "$work/retest.sigmal"
    "$cli" ir retest 1 --call-u32 nextWord/0 --call-u32 mix/2 < "$work/retest.sigmal" > "$work/retest.ll"
    test "$(grep -c ' = phi i32' "$work/retest.ll")" -eq 1
    for t in wasm32 x86_64; do
        printf '%s\n' 'n : .machine.U32 = 7; n' | "$cli" "$t-object" nextWord 0 > "$work/next.o"
        printf '%s\n' '.machine.wrapSub' | "$cli" "$t-object" mix 2 > "$work/mix.o"
        set -- 1 --call-u32 nextWord/0 --call-u32 mix/2 \
            --object "next=$work/next.o" --object "mix=$work/mix.o"
        "$cli" "$t" probe "$@" < "$src" > "$work/probe.$t"
        "$cli" "$t" retest "$@" < "$work/retest.sigmal" > "$work/retest.$t"
    done
    for entry in probe retest; do
        wasm-validate "$work/$entry.wasm32"
        for n in 0 1 7 40; do
            case $entry:$n in
                probe:0) expected=4294967289 ;;
                probe:*) expected=7 ;;
                retest:0) expected=1 ;;
                retest:*) expected=2 ;;
            esac
            got=$(wasm-interp "$work/$entry.wasm32" -r "$entry" -a "i32:$n")
            test "$got" = "$entry(i32:$n) => i32:$expected"
        done
    done
    # Compare every step with the C model, even when two answers coincide.
    "$cc" -std=c11 -ffreestanding -fPIC -Wall -Wextra -Werror -x c -c - -o "$work/state.o" <<'EOF'
#include <stdint.h>
static uint32_t count, bits;
uint32_t nextWord(void) { ++count; bits <<= 1; return 7; }
uint32_t mix(uint32_t x, uint32_t v) { ++count; bits = (bits << 1) | 1; return x - v; }
uint32_t trace(void) { uint32_t result = (count << 24) | bits; count = bits = 0; return result; }
EOF
    "$cli" x86_64 recorded 1 --call-u32 nextWord/0 --call-u32 mix/2 \
        --object "provider=$work/state.o" < "$src" > "$work/recorded.so"
    "$cc" -std=c11 -ffreestanding -fPIC -Wall -Wextra -Werror -x c -c - -o "$work/special.o" <<'EOF'
#include <stdint.h>
static uint32_t last;
uint32_t abs(uint32_t x) { last = x; return 0; }
uint32_t observed(void) { return last; }
EOF
    "$cli" x86_64 ignored 1 --call-u32 abs/1 --object "provider=$work/special.o" > "$work/ignored.so" <<'EOF'
&{ U32; } = .machine;
\ (R : $ { 0 }) (done : U32 -> R) (ops : &{ abs : U32 -> (U32 -> R) -> R; }) (n : U32) -> R =
    ops.abs n \ (_ : U32) -> R = done 7
EOF
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$work/probe.x86_64" \
        "$work/retest.x86_64" "$work/recorded.so" "$work/ignored.so" -o "$work/test-steps" <<'EOF'
#include <stdint.h>
extern uint32_t probe(uint32_t), retest(uint32_t), recorded(uint32_t), trace(void);
extern uint32_t ignored(uint32_t), observed(void);
int main(void) {
    for (uint32_t x = 0; x < 256; ++x) {
        uint32_t n = x, bits = 0;
        for (int i = 0; i < 24; ++i) {
            bits = (bits << 1) | (n != 0);
            n = n == 0 ? 7 : x - n;
        }
        if (recorded(x) != n || trace() != ((24u << 24) | bits)) return 1;
        if (ignored(x) != 7 || observed() != x) return 1;
        if (probe(x) != n || retest(x) != (x == 0 ? 1u : 2u)) return 1;
    }
    return 0;
}
EOF
    "$work/test-steps"
    echo 'Shared call continuations and branch conditions passed on Wasm and ELF.'
)
