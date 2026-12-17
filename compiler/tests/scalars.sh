# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Shared by the hosted and freestanding compiler checks.
check_sample() (
    src=book/src/examples/sample-or.sigmal
    signature='U32,U64,Float64->Float64'
    "$cli" x86_64 sampleOr "$signature" < "$src" > "$work/sample.so"
    "$cli" wasm32 sampleOr "$signature" < "$src" > "$work/sample.wasm"
    elf=$work/sample.so
    wasm=$work/sample.wasm
    if [ "$#" -eq 2 ]; then
        cmp "$elf" "$1"
        cmp "$wasm" "$2"
        elf=$1
        wasm=$2
    fi
    wasm-validate "$wasm"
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
        "$cli" "$t" runScalars 0 --import-u32 checkScalars \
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
