# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Shared by the hosted and freestanding compiler checks.
scalar_pair() {
    elf=$work/$1.so
    wasm=$work/$1.wasm
    "$cli" x86_64 "$1" "$2" < "$3" > "$elf"
    "$cli" wasm32 "$1" "$2" < "$3" > "$wasm"
    shift 3
    if [ "$#" -eq 2 ]; then
        cmp "$elf" "$1"
        cmp "$wasm" "$2"
        elf=$1
        wasm=$2
    fi
    wasm-validate "$wasm"
}

check_sat_add8() (
    scalar_pair satAdd8 'U8,U8->U8' book/src/examples/saturating-add8.sigmal "$@"
    for triple in '0 0 0' '40 2 42' '127 1 128' '128 127 255' '128 128 255' '255 255 255'; do
        set -- $triple
        actual=$(wasm-interp "$wasm" -r satAdd8 -a "i32:$1" -a "i32:$2")
        test "$actual" = "satAdd8(i32:$1, i32:$2) => i32:$3"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -x c - -x none "$elf" -o "$work/test-sat8" <<'EOF'
#include <stdint.h>
extern uint8_t satAdd8(uint8_t, uint8_t);
int main(void) {
    for (unsigned a = 0; a <= UINT8_MAX; ++a)
        for (unsigned b = 0; b <= UINT8_MAX; ++b)
            if (satAdd8(a, b) != (a + b > UINT8_MAX ? UINT8_MAX : a + b)) return 1;
    return 0;
}
EOF
    "$work/test-sat8"
)

check_sat_add() (
    scalar_pair satAdd64 'U64,U64->U64' book/src/examples/saturating-add64.sigmal "$@"
    for triple in '40 2 42' '4294967295 1 4294967296' \
        '9223372036854775807 1 9223372036854775808' \
        '9223372036854775808 9223372036854775808 18446744073709551615' \
        '18446744073709551615 1 18446744073709551615'; do
        set -- $triple
        actual=$(wasm-interp "$wasm" -r satAdd64 -a "i64:$1" -a "i64:$2")
        test "$actual" = "satAdd64(i64:$1, i64:$2) => i64:$3"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -x c - -x none "$elf" -o "$work/test-sat" <<'EOF'
#include <stdint.h>
extern uint64_t satAdd64(uint64_t, uint64_t);
int main(void) {
    return satAdd64(40, 2) != 42 || satAdd64(UINT32_MAX, 1) != (UINT64_C(1) << 32) ||
           satAdd64(INT64_MAX, 1) != (UINT64_C(1) << 63) || satAdd64(UINT64_MAX, 1) != UINT64_MAX;
}
EOF
    "$work/test-sat"
)

check_sample() (
    scalar_pair sampleOr 'U32,U64,Float64->Float64' book/src/examples/sample-or.sigmal "$@"
    for pair in 0:0.250000 1:1.000000 4294967295:1.000000; do
        flag=${pair%:*}
        expected=${pair#*:}
        actual=$(wasm-interp "$wasm" -r sampleOr -a "i32:$flag" -a i64:4607182418800017408 -a f64:0.25)
        test "$actual" = "sampleOr(i32:$flag, i64:4607182418800017408, f64:0.250000) => f64:$expected"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -x c - -x none "$elf" -o "$work/test-sample" <<'EOF'
#include <stdint.h>
#include <string.h>
extern double sampleOr(uint32_t, uint64_t, double);
int main(void) {
    uint64_t bits = 0xfff0000000000123ULL, got;
    double sample = sampleOr(UINT32_MAX, bits, 0.25);
    memcpy(&got, &sample, sizeof got);
    return got != bits || sampleOr(0, bits, 0.25) != 0.25;
}
EOF
    "$work/test-sample"
)

check_scalar_bits() (
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    set -- -std=c11 -O2 -ffreestanding -Wall -Wextra -Werror -c book/src/examples/scalar-client.c
    "$cc" -fPIC "$@" -o "$work/scalar-x86_64.o"
    "$clang" --target=wasm32-unknown-unknown "$@" -o "$work/scalar-wasm32.o"
    for t in x86_64 wasm32; do
        printf '%s\n' .machine.toBits | "$cli" "$t-object" binary32_bits 'Float32->U32' > "$work/a32.o"
        printf '%s\n' .machine.fromBits | "$cli" "$t-object" binary32_from_bits 'U32->Float32' > "$work/b32.o"
        printf '%s\n' .machine.toBits64 | "$cli" "$t-object" binary64_bits 'Float64->U64' > "$work/a64.o"
        printf '%s\n' .machine.fromBits64 | "$cli" "$t-object" binary64_from_bits 'U64->Float64' > "$work/b64.o"
        "$cli" "$t-object" satAdd8 'U8,U8->U8' < book/src/examples/saturating-add8.sigmal > "$work/sat8.o"
        set -- --object "sat8=$work/sat8.o"
        for op in wrapAdd64 wrapSub64 wrapMul64 bitAnd64 bitOr64 bitXor64 shiftLeft64 shiftRight64 \
            widenWord lowWord compare64; do
            src=.machine.$op
            signature='U64,U64->U64'
            case $op in
                widenWord) signature='U32->U64' ;;
                lowWord) signature='U64->U32' ;;
                compare64)
                    signature='U64,U64->U32'
                    src='&{ ... } = .machine; \ (a : U64) (b : U64) -> U32 =
                        ^ ltWord64 a b {
                            True => 0;
                            False => ^ eqWord64 a b { True => 1; False => 2; };
                        }'
                    ;;
            esac
            printf '%s\n' "$src" | "$cli" "$t-object" "$op" "$signature" > "$work/$op.o"
            set -- "$@" --object "$op=$work/$op.o"
        done
        "$cli" "$t" runScalars 0 --import-u32 checkScalars "$@" \
            --object "caller=$work/scalar-$t.o" \
            --object "get32=$work/a32.o" --object "set32=$work/b32.o" \
            --object "get64=$work/a64.o" --object "set64=$work/b64.o" \
            < book/src/examples/return-word.sigmal > "$work/scalars.$t"
    done
    wasm-validate "$work/scalars.wasm32"
    test "$(wasm-interp "$work/scalars.wasm32" -r runScalars)" = 'runScalars() => i32:42'
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$work/scalars.x86_64" -o "$work/test-scalars" <<'EOF'
#include <stdint.h>
extern uint32_t runScalars(void);
int main(void) {
    return runScalars() != 42;
}
EOF
    "$work/test-scalars"
)
