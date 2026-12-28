# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# The guest and CLI use the same source units and operation descriptors.
check_machine() (
    examples=book/src/examples
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    prefix=${1-}
    machine_entry() {
        case $2 in
            ram) "$cli" "$1" store_delta 0 --load-u8 load --store-u8 store < "$examples/store-delta.sigmal" ;;
            bounded) "$cli" "$1" saturatingCountdown 1 --callback-u32 nextWord/0 --callback-u32 mix/2 < "$examples/saturating-countdown.sigmal" ;;
            countdown) "$cli" "$1" countdown 1 --callback-u32 nextWord/0 --callback-u32 mix/2 < "$examples/countdown.sigmal" ;;
            device) "$cli" "$1" read_second 0 --callback-u32 read/0 < "$examples/read-second.sigmal" ;;
            join) "$cli" "$1" joinBlock 2 --unit "vector=$examples/vector-family.sigmal" \
                --unit "right=$examples/fold-right.sigmal" < "$examples/join-block.sigmal" ;;
            crc) "$cli" "$1" crc32Words 2 < "$examples/crc32.sigmal" ;;
            patch) "$cli" "$1" patchDelta 3 --fold-u8 scan --store-u8 store < "$examples/fold-patch.sigmal" ;;
            update) "$cli" "$1" crcUpdate bytes/1 < "$examples/crc32-update.sigmal" ;;
            terminated) "$cli" "$1" cStringStatus bytes < "$examples/c-string-status.sigmal" ;;
            choice) "$cli" "$1" chooseByte 1 < "$examples/byte-choice.sigmal" ;;
            index) "$cli" "$1" readWordAt 4 < "$examples/vector-read-word.sigmal" ;;
            digest) "$cli" "$1" byteDigest bytes/2 < "$examples/byte-digest.sigmal" ;;
            shifts) "$cli" "$1" shiftWord 3 --unit "bits=$examples/word-shifts.sigmal" < "$examples/shift-word.sigmal" ;;
            reader) "$cli" "$1" readWord 4 --load-u8 load --callback-u32 fail/1 < "$examples/read-word.sigmal" ;;
            scan) "$cli" "$1" scanZero 2 --load-u8 load --repeat again < "$examples/bounded-zero-scan.sigmal" ;;
        esac
    }
    for module in ram device reader shifts crc update patch join digest index choice terminated countdown bounded scan; do
        machine_entry x86_64 "$module" > "$work/$module.so"
        machine_entry wasm32 "$module" > "$work/$module.wasm"
        if [ -n "$prefix" ]; then
            cmp "$work/$module.so" "$work/$prefix$module.so"
            cmp "$work/$module.wasm" "$work/$prefix$module.wasm"
        fi
    done

    "$cli" x86_64-object registerU32 0 --read-register-u32 read --write-register-u32 write \
        < "$examples/register-u32.sigmal" > "$work/register.o"
    "$cli" ir registerU32 0 --read-register-u32 read --write-register-u32 write \
        < "$examples/register-u32.sigmal" > "$work/register.ll"
    "$tools/opt" -S -passes='default<O3>' -verify-each "$work/register.ll" -o "$work/register-opt.ll"
    test "$(grep -c 'load volatile i32.*align 4' "$work/register-opt.ll")" -eq 1
    test "$(grep -c 'store volatile i32.*align 4' "$work/register-opt.ll")" -eq 1
    sed -e 's/(wrapAdd value 1)/0/' -e 's/done value/done 0/' \
        "$examples/register-u32.sigmal" > "$work/register-unused.sigmal"
    "$cli" ir registerU32 0 --read-register-u32 read --write-register-u32 write \
        < "$work/register-unused.sigmal" > "$work/register-unused.ll"
    "$tools/opt" -S -passes='default<O3>' -verify-each "$work/register-unused.ll" -o "$work/register-unused-opt.ll"
    test "$(grep -c 'load volatile i32.*align 4' "$work/register-unused-opt.ll")" -eq 1
    "$tools/llc" -O=3 -relocation-model=pic -filetype=obj "$work/register-opt.ll" -o "$work/register-opt.o"
    cat > "$work/register.c" <<'EOF'
#include <stdint.h>
extern uint32_t registerU32(const volatile uint32_t *, volatile uint32_t *);
int main(void) {
    volatile uint32_t words[] = { 11, 0xffffffffu, 33 };
    volatile uint32_t output[] = { 91, 92, 93 };
    if (registerU32(words, output) != 0xffffffffu || output[2] != 0 || words[2] != 33) return 1;
    words[1] = 41;
    if (registerU32(words, words) != 41 || words[2] != 42) return 2;
    return words[0] != 11 || output[0] != 91 || output[1] != 92;
}
EOF
    for object in register.o register-opt.o; do
        "$cc" -std=c11 -Wall -Wextra -Werror "$work/register.c" "$work/$object" -o "$work/register"
        "$work/register"
    done

    # Check each request before updating the state shared by both callbacks.
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$work/${prefix}countdown.so" \
        "$work/${prefix}bounded.so" -o "$work/countdown" <<'EOF'
#include <stdint.h>
#include <assert.h>
struct state { uint32_t n, steps, pending, bounded; };
typedef uint32_t (*next_fn)(struct state *);
typedef uint32_t (*mix_fn)(struct state *, uint32_t, uint32_t);
extern uint32_t countdown(next_fn, struct state *, mix_fn, struct state *, uint32_t);
extern uint32_t saturatingCountdown(next_fn, struct state *, mix_fn, struct state *, uint32_t);
static uint32_t next_word(struct state *s) {
    assert(!s->n && !s->pending);
    ++s->steps;
    return s->n = 7;
}
static uint32_t mix(struct state *s, uint32_t v, uint32_t sub) {
    assert(v == s->n && (v || s->pending));
    uint32_t expected = s->pending ? 2u : 1u;
    if (s->bounded && v < expected) expected = v;
    assert(sub == expected);
    s->n -= sub;
    s->pending = !s->pending && !(s->bounded && !s->n);
    if (!s->pending) ++s->steps;
    return s->n;
}
int main(void) {
    for (uint32_t x = 0; x < 256; ++x) {
        struct state s = {x, 0, 0, 0};
        uint32_t result = countdown(next_word, &s, mix, &s, x);
        assert(s.steps == 24 && !s.pending && s.n == result);
        s = (struct state){x, 0, 0, 1};
        result = saturatingCountdown(next_word, &s, mix, &s, x);
        assert(s.steps == 24 && !s.pending && s.n == result);
    }
    return 0;
}
EOF
    "$work/countdown"

    cat > "$work/scan.c" <<'EOF'
#define _GNU_SOURCE
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>
extern uint32_t scanZero(const uint8_t *, uint32_t, uint32_t);
int main(void) {
    uint8_t bytes[] = {17, 0, 99, 0, 42};
    if (scanZero(bytes, 5, 0) != 1) return 1;
    if (scanZero(bytes, 3, 2) != 3) return 2;
    if (scanZero(bytes, 5, 4) != 5) return 3;
    if (scanZero(0, 0, 0) != 0 || scanZero(0, 7, 7) != 7) return 4;
    if (scanZero(bytes, 5, UINT32_MAX) != 5) return 5;
    long size = sysconf(_SC_PAGESIZE);
    if (size < 2) return 6;
    uint8_t *pages = mmap(0, (size_t)size * 2, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pages == MAP_FAILED || mprotect(pages + size, (size_t)size, PROT_NONE)) return 7;
    uint8_t *edge = pages + size - 2;
    edge[0] = 255;
    edge[1] = 0;
    if (scanZero(edge, UINT32_MAX, 0) != 1) return 8;
    if (scanZero(edge, 0x80000000u, 1) != 1) return 9;
    edge[1] = 66;
    if (scanZero(edge, 2, 0) != 2) return 10;
    if (scanZero(pages + size, 0, 0) != 0) return 11;
    if (munmap(pages, (size_t)size * 2)) return 12;
    return 0;
}
EOF
    "$cc" -std=c11 -Wall -Wextra -Werror "$work/scan.c" "$work/${prefix}scan.so" -o "$work/scan"
    "$work/scan"
    machine_entry ir scan > "$work/scan.ll"
    "$tools/opt" -passes='default<O3>' -verify-each "$work/scan.ll" -o "$work/scan.bc"
    "$tools/llc" -O=3 -relocation-model=pic -filetype=obj "$work/scan.bc" -o "$work/scan.o"
    "$cc" -std=c11 -Wall -Wextra -Werror "$work/scan.c" "$work/scan.o" -o "$work/scan-optimized"
    "$work/scan-optimized"

    # Replace just the two handwritten functions in the LLVM example.
    "$tools/llvm-extract" --delete --func=store_delta --func=read_second \
        "$examples/lowering.ll" -o "$work/base.bc"
    "$tools/llc" -O=2 -relocation-model=pic -filetype=obj "$work/base.bc" -o "$work/base.o"
    check_lowering() {
        rustc --edition=2021 "$examples/check-lowering.rs" -o "$work/lowering" \
            -C "link-arg=$work/base.o" "$@"
        "$work/lowering"
    }
    check_lowering -C "link-arg=$work/${prefix}ram.so" -C "link-arg=$work/${prefix}device.so"
    machine_entry ir ram > "$work/check.ll"
    machine_entry ir device >> "$work/check.ll"
    "$tools/opt" -passes='default<O2>' -verify-each "$work/check.ll" -o "$work/check.bc"
    "$tools/llc" -O=2 -relocation-model=pic -filetype=obj "$work/check.bc" -o "$work/machine.o"
    check_lowering -C "link-arg=$work/machine.o"

    # Give the callback the same bytes that the Sigmal entry can read.
    "$cli" x86_64 observe 2 --callback-u32 visit/2 --load-u8 load \
        < "$examples/visit-byte.sigmal" > "$work/observe.so"
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$work/observe.so" -o "$work/visit" <<'EOF'
#include <stdint.h>
typedef uint32_t (*visitor)(void *, uint32_t, uint32_t);
extern uint32_t observe(visitor, void *, const uint8_t *, uint32_t, uint32_t);
static uint32_t calls;
static uint32_t visit(void *ctx, uint32_t i, uint32_t byte) {
    ++calls;
    if (i != 1 || byte != 255) return 0;
    ((uint8_t *)ctx)[i] = 42;
    return byte;
}
int main(void) {
    uint8_t bytes[] = {17, 255};
    if (observe(visit, bytes, bytes, 1, 2) != 297 || bytes[1] != 42 || calls != 1) return 1;
    if (observe(visit, bytes, bytes, 2, 2) != UINT32_MAX || calls != 1) return 2;
    if (observe(0, 0, 0, UINT32_MAX, 0) != UINT32_MAX) return 3;
    return bytes[0] != 17;
}
EOF
    "$work/visit"

    "$cli" wasm32 observe 2 --callback-u32 visit/2 --load-u8 load \
        < "$examples/visit-byte.sigmal" > "$work/visit.wasm"

    # The ABI still takes the callback when the body never calls it.
    sed 's/take \\ (_ : U32) -> R = take done/done 7/' "$examples/read-second.sigmal" > "$work/unused.sigmal"
    grep -Fq 'done 7' "$work/unused.sigmal"
    "$cli" wasm32 unused 0 --callback-u32 read/0 < "$work/unused.sigmal" > "$work/unused.wasm"
    wasm-objdump -x "$work/unused.wasm" > "$work/unused.txt"
    grep -Fq ' -> "__indirect_function_table"' "$work/unused.txt"

    "$cli" check --unit "bits=$examples/word-shifts.sigmal" --unit "reader=$examples/read-word.sigmal" \
        < "$examples/word-proof.sigmal"
    "$cli" check --unit "patch=$examples/fold-patch.sigmal" < "$examples/fold-patch-proof.sigmal"
    word_cases() {
        rustc --edition=2024 -Dwarnings "$examples/check-word.rs" "$@" -o "$work/check-word"
        "$work/check-word"
    }
    word_cases -C "link-arg=$work/${prefix}reader.so" -C "link-arg=$work/${prefix}shifts.so" \
        -C "link-arg=$work/${prefix}crc.so" -C "link-arg=$work/${prefix}update.so" \
        -C "link-arg=$work/${prefix}patch.so" -C "link-arg=$work/${prefix}join.so" \
        -C "link-arg=$work/${prefix}digest.so" -C "link-arg=$work/${prefix}index.so" \
        -C "link-arg=$work/${prefix}choice.so" -C "link-arg=$work/${prefix}terminated.so" > "$work/cases.wast"
    machine_entry ir reader > "$work/word.ll"
    machine_entry ir shifts >> "$work/word.ll"
    machine_entry ir crc >> "$work/word.ll"
    machine_entry ir patch >> "$work/word.ll"
    machine_entry ir join >> "$work/word.ll"
    machine_entry ir index >> "$work/word.ll"
    machine_entry ir choice >> "$work/word.ll"
    machine_entry x86_64-ir update >> "$work/word.ll"
    machine_entry x86_64-ir digest >> "$work/word.ll"
    machine_entry x86_64-ir terminated >> "$work/word.ll"
    "$tools/opt" -passes='default<O3>' -verify-each "$work/word.ll" -o "$work/word.bc"
    "$tools/llc" -O=3 -relocation-model=pic -filetype=obj "$work/word.bc" -o "$work/word.o"
    word_cases -C "link-arg=$work/word.o" > "$work/optimized.wast"
    cmp "$work/cases.wast" "$work/optimized.wast"

    # Exercise the actual linked bytes with a second Wasm instance.
    {
        for module in ram device visit reader shifts crc update patch join digest index choice terminated countdown bounded scan; do
            case $module in
                ram|device|reader|shifts|crc|update|patch|join|digest|index|choice|terminated|countdown|bounded|scan) input=$work/$prefix$module.wasm ;;
                *) input=$work/$module.wasm ;;
            esac
            printf '(module $%s binary "' "$module"
            od -A n -v -t x1 "$input" | awk '{for(i=1;i<=NF;i++) printf "\\%s", $i}'
            printf '")\n(register "%s")\n' "$module"
        done
        cat "$examples/check-machine.wast" "$work/cases.wast"
    } > "$work/machine.wast"
    cd "$work"
    wast2json machine.wast -o machine.json
    cmp "${prefix}ram.wasm" machine.0.wasm
    cmp "${prefix}device.wasm" machine.1.wasm
    cmp visit.wasm machine.2.wasm
    cmp "${prefix}reader.wasm" machine.3.wasm
    cmp "${prefix}shifts.wasm" machine.4.wasm
    cmp "${prefix}crc.wasm" machine.5.wasm
    cmp "${prefix}update.wasm" machine.6.wasm
    cmp "${prefix}patch.wasm" machine.7.wasm
    cmp "${prefix}join.wasm" machine.8.wasm
    cmp "${prefix}digest.wasm" machine.9.wasm
    cmp "${prefix}index.wasm" machine.10.wasm
    cmp "${prefix}choice.wasm" machine.11.wasm
    cmp "${prefix}terminated.wasm" machine.12.wasm
    cmp "${prefix}countdown.wasm" machine.13.wasm
    cmp "${prefix}bounded.wasm" machine.14.wasm
    cmp "${prefix}scan.wasm" machine.15.wasm
    spectest-interp machine.json
    echo 'Byte views, bounded scans, folds across stores, callbacks, word decoding, shifts, block hashes and CRC-32 passed on x86-64 and Wasm.'
)

# The three fields occupy four ABI slots. Every order runs the same program
# with five amounts of overlap between the read and write windows.
check_machine_order() (
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    src=book/src/examples/byte-views.sigmal
    for order in 'r w c' 'r c w' 'c r w' 'c w r' 'w r c' 'w c r'; do
        params= args=
        set -- simulate 1
        for op in $order; do
            case $op in
                r) set -- "$@" --load-u8 get
                   params="$params const uint8_t *,"; args="$args actual.ram," ;;
                w) set -- "$@" --store-u8 put
                   params="$params uint8_t *,"; args="$args actual.ram+base," ;;
                c) set -- "$@" --callback-u32 send/2
                   params="$params notify, void *,"; args="$args advance, &actual," ;;
            esac
        done
        "$cli" x86_64 "$@" < "$src" > "$work/order.so"
        "$cli" wasm32-object "$@" < "$src" > "$work/order.o"
        set -- -O2 -std=c11 -Wall -Wextra -Werror "-DPARAMS=$params" "-DARGS=$args" book/src/examples/check-byte-views.c
        "$cc" "$@" "$work/order.so" -o "$work/order"
        "$work/order"
        "$clang" --target=wasm32-unknown-unknown -ffreestanding -c "$@" -o "$work/driver.o"
        "$cli" wasm32 checkOrder 0 --import-u32 run_case --object "test=$work/order.o" \
            --object "caller=$work/driver.o" < book/src/examples/return-word.sigmal > "$work/order.wasm"
        # A dependency's callback stays private to the linked module.
        wasm-objdump -x "$work/order.wasm" > "$work/order.txt"
        if grep -Fq ' -> "__indirect_function_table"' "$work/order.txt"; then exit 1; fi
        test "$(wasm-interp "$work/order.wasm" -r checkOrder)" = 'checkOrder() => i32:0'
    done
    echo 'Six ABI orders agreed with the C model on Wasm and x86-64.'

    # At the ABI limit, the seed and step use the first and last word.
    # The intervening parameters must keep their slots even when unused.
    params= args= i=0
    while [ "$i" -lt 60 ]; do
        params="$params, uint32_t"
        args="$args, $i"
        i=$((i + 1))
    done
    cat > "$work/wide.c" <<EOF
#include <stdint.h>
#include <stddef.h>
extern uint32_t wide(const uint8_t *, size_t, uint32_t$params, uint32_t);
uint32_t run_case(void) {
    static const uint8_t data[] = {0, 128, 255};
    if (wide(NULL, 0, 42$args, 2) != 40) return 1;
    if (wide(NULL, 0, 42$args, 0) != 49) return 2;
    if (wide(data, sizeof data, 42$args, 2) != 831) return 3;
    if (wide(data, sizeof data, 42$args, 0) != 432) return 4;
    if (wide(data, sizeof data, 0$args, UINT32_MAX) != 126) return 5;
    return 0;
}
#ifndef __wasm__
int main(void) { return (int)run_case(); }
#endif
EOF
    for t in x86_64 wasm32; do
        "$cli" "$t-object" wide bytes/62 < book/src/examples/fold-arguments.sigmal > "$work/$t-wide.o"
    done
    for t in x86_64 wasm32; do
        "$cli" "$t-object" mix 3 --fold-u8 read --callback-u32 fetch/1 \
            < book/src/examples/fold-choice.sigmal > "$work/$t-mix.o"
        "$cli" "$t-object" collectBytes 'U8,U32->U32' --callback 'refill=U8->Unit' \
            --load-u8 load --store-u8 store --fold-u8 scan --repeat again \
            < book/src/examples/refill.sigmal > "$work/$t-refill.o"
    done
    check_fold() {
        name=$1
        set -- -O2 -std=c11 -Wall -Wextra -Werror "$2"
        "$cc" "$@" "$work/x86_64-$name.o" -o "$work/$name"
        "$work/$name"
        "$clang" --target=wasm32-unknown-unknown -ffreestanding -c "$@" -o "$work/$name-caller.o"
        "$cli" wasm32 checkFold 0 --import-u32 run_case --object "fold=$work/wasm32-$name.o" \
            --object "caller=$work/$name-caller.o" < book/src/examples/return-word.sigmal > "$work/$name.wasm"
        test "$(wasm-interp "$work/$name.wasm" -r checkFold)" = 'checkFold() => i32:0'
    }
    check_fold wide "$work/wide.c"
    check_fold mix book/src/examples/check-fold-choice.c
    check_fold refill book/src/examples/check-refill.c
    echo 'Both targets passed the 62-word slice test and folded a suffix after a branch.'
)

check_byte_successor() (
    src=book/src/examples/byte-successor.sigmal
    caller=book/src/examples/check-byte-successor.c
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    for target in x86_64 wasm32; do
        "$cli" "$target-object" byteSuccessor 5 --load-u8 load --store-u8 store \
            --repeat again < "$src" > "$work/$target-byte-successor.o"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror "$caller" \
        "$work/x86_64-byte-successor.o" -o "$work/byte-successor"
    "$work/byte-successor"
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -O2 -std=c11 \
        -Wall -Wextra -Werror -c "$caller" -o "$work/byte-successor-caller.o"
    "$cli" wasm32 checkByteSuccessor 0 --import-u32 run_case \
        --object "successor=$work/wasm32-byte-successor.o" \
        --object "caller=$work/byte-successor-caller.o" \
        < book/src/examples/return-word.sigmal > "$work/byte-successor.wasm"
    test "$(wasm-interp "$work/byte-successor.wasm" -r checkByteSuccessor)" = \
        'checkByteSuccessor() => i32:0'
    echo 'In-place byte successor matched its C model on x86-64 and Wasm.'
)

check_word_nat() (
    src=book/src/examples/word-nat-power.sigmal
    caller=book/src/examples/check-word-nat.c
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
    fi
    for target in x86_64 wasm32; do
        "$cli" "$target-object" wordPower 2 < "$src" > "$work/$target-word-nat.o"
        "$cli" "$target-object" wordAcc 2 \
            < book/src/examples/word-nat-accumulator.sigmal > "$work/$target-word-nat-accumulator.o"
        "$cli" "$target-object" fixedPair 'U32,U32,U32->U32' \
            < book/src/examples/word-nat-fixed-pair.sigmal > "$work/$target-word-nat-fixed-pair.o"
        "$cli" "$target-object" wordIndex 2 \
            < book/src/examples/word-nat-index.sigmal > "$work/$target-word-nat-index.o"
        "$cli" "$target-object" wordLast 2 \
            < book/src/examples/word-nat-last.sigmal > "$work/$target-word-nat-last.o"
        "$cli" "$target-object" wordParity 'U32->Bool' \
            < book/src/examples/word-nat-bool-result.sigmal > "$work/$target-word-nat-bool-result.o"
        "$cli" "$target-object" wordByte 'U32->U8' \
            < book/src/examples/word-nat-byte-result.sigmal > "$work/$target-word-nat-byte-result.o"
        "$cli" "$target-object" wordAfter 2 \
            < book/src/examples/word-nat-after.sigmal > "$work/$target-word-nat-after.o"
        "$cli" "$target-object" wordNested 1 \
            < book/src/examples/word-nat-nested.sigmal > "$work/$target-word-nat-nested.o"
        "$cli" "$target-object" wordTest 2 \
            < book/src/examples/word-nat-test.sigmal > "$work/$target-word-nat-test.o"
        "$cli" "$target-object" wordBool 'U32,U32->Bool' \
            < book/src/examples/word-nat-bool.sigmal > "$work/$target-word-nat-bool.o"
        "$cli" "$target-object" wordPower64 'U64,U64->U64' \
            < book/src/examples/word-nat-power64.sigmal > "$work/$target-word-nat64.o"
        "$cli" "$target-object" wordConstant64 'U64->U64' \
            < book/src/examples/word-nat-constant64.sigmal > "$work/$target-word-nat-constant64.o"
        "$cli" "$target-object" wordWalk64 'U64,U64->U64' \
            < book/src/examples/word-nat-walk64.sigmal > "$work/$target-word-nat-walk64.o"
        "$cli" "$target-object" choicePower64 'U64,U64->U64' \
            < book/src/examples/word-nat-choice64.sigmal > "$work/$target-word-nat-choice64.o"
        "$cli" "$target-object" choiceAfter64 'U64,U64->U64' \
            < book/src/examples/word-nat-after-choice64.sigmal > "$work/$target-word-nat-after-choice64.o"
        "$cli" "$target-object" matchOperand 'U64,U64,U64->U64' \
            < book/src/examples/word-nat-match-operand.sigmal > "$work/$target-word-nat-match-operand.o"
        "$cli" "$target-object" foldArg 1 --call-u32 sendWord/1 \
            < book/src/examples/word-nat-call-argument.sigmal > "$work/$target-word-nat-call-argument.o"
        "$cli" "$target-object" foldChoiceArg 'U32,U64->U32' --call-u32 sendWord/1 \
            < book/src/examples/word-nat-choice-call-argument.sigmal > "$work/$target-word-nat-choice-call-argument.o"
        "$cli" "$target-object" projectedCall 2 --call-u32 sendWord/1 \
            < book/src/examples/word-nat-projected-call.sigmal > "$work/$target-word-nat-projected-call.o"
        "$cli" "$target-object" projectedEnum 2 \
            < book/src/examples/word-nat-projected-enum.sigmal > "$work/$target-word-nat-projected-enum.o"
        "$cli" "$target-object" sharedProjected 2 \
            < book/src/examples/word-nat-shared-projected.sigmal > "$work/$target-word-nat-shared-projected.o"
        "$cli" "$target-object" inactiveZeroFold 'U64,U64->U32' \
            < book/src/examples/word-nat-zero-arm-fold.sigmal > "$work/$target-word-nat-zero-arm-fold.o"
        "$cli" "$target-object" repeatFold 2 --repeat again \
            < book/src/examples/repeat-word-nat.sigmal > "$work/$target-repeat-word-nat.o"
        "$cli" "$target-object" ramFoldBounds 3 --fold-u8 scan \
            < book/src/examples/ram-fold-bounds.sigmal > "$work/$target-ram-fold-bounds.o"
        "$cli" "$target-object" byteSeedFold bytes/1 \
            < book/src/examples/byte-fold-nat-seed.sigmal > "$work/$target-byte-fold-nat-seed.o"
        "$cli" "$target-object" byteStepFold bytes \
            < book/src/examples/byte-fold-nat-step.sigmal > "$work/$target-byte-fold-nat-step.o"
        "$cli" "$target-object" byteStepSelected bytes/2 \
            < book/src/examples/byte-fold-selected-step.sigmal > "$work/$target-byte-fold-selected-step.o"
        "$cli" "$target-object" listWordFold bytes/2 \
            < book/src/examples/list-byte-fold-words.sigmal > "$work/$target-list-byte-fold-words.o"
        "$cli" "$target-object" listRecord bytes \
            < book/src/examples/list-byte-record-fold.sigmal > "$work/$target-list-byte-record-fold.o"
        "$cli" "$target-object" listRight bytes \
            < book/src/examples/list-byte-right-fold.sigmal > "$work/$target-list-byte-right-fold.o"
        "$cli" "$target-object" variantScore variant/Red,Green:U8,Blue:U32+Bool,Float:Float32 \
            < book/src/examples/variant-score.sigmal > "$work/$target-variant-score.o"
        "$cli" "$target-object" evalExpr variant/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
            < book/src/examples/variant-expr.sigmal > "$work/$target-variant-expr.o"
        "$cli" "$target-object" mapExpr variant-result/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
            < book/src/examples/variant-map.sigmal > "$work/$target-variant-map.o"
        "$cli" "$target-object" toChain variant-map/Leaf:U32,Wrap:Self::Item:U32+Self,Nil,Spare \
            < book/src/examples/variant-cross-family.sigmal > "$work/$target-variant-cross.o"
        "$cli" "$target-object" isZero variant-map/Leaf:U32,Flag:Bool,Wrap:Self::True,False \
            < book/src/examples/variant-computed-bool.sigmal > "$work/$target-variant-bool.o"
        "$cli" "$target-object" bumpNat variant-result/Zero,S:Self \
            < book/src/examples/variant-nat-bump.sigmal > "$work/$target-variant-nat-bump.o"
        "$cli" "$target-object" wordConstant 'U64->U32' \
            < book/src/examples/word-nat-constant.sigmal > "$work/$target-word-nat-constant.o"
        "$cli" "$target-object" fibRecord 'U32->U64' \
            < book/src/examples/word-nat-record-fib.sigmal > "$work/$target-word-nat-record-fib.o"
        "$cli" "$target-object" tailFib 'U32,U64,U64->U64' \
            < book/src/examples/word-nat-tail-fib.sigmal > "$work/$target-word-nat-tail-fib.o"
        "$cli" "$target-object" tailConstant 'U32,U64,U64->U64' \
            < book/src/examples/word-nat-tail-constant.sigmal > "$work/$target-word-nat-tail-constant.o"
        "$cli" "$target-object" tailIndex 'U32,U64,U64->U64' \
            < book/src/examples/word-nat-tail-index.sigmal > "$work/$target-word-nat-tail-index.o"
        "$cli" "$target-object" swapRecord 'U32->U64' \
            < book/src/examples/word-nat-record-swap.sigmal > "$work/$target-word-nat-record-swap.o"
        "$cli" "$target-object" nestedRecord 'U32->U64' \
            < book/src/examples/word-nat-record-nested.sigmal > "$work/$target-word-nat-record-nested.o"
        "$cli" "$target-object" mixedRecord 'U32->U64' \
            < book/src/examples/word-nat-record-mixed.sigmal > "$work/$target-word-nat-record-mixed.o"
        "$cli" "$target-object" constantRecord 'U64->U64' \
            < book/src/examples/word-nat-record-constant.sigmal > "$work/$target-word-nat-record-constant.o"
        "$cli" "$target-object" trailingRecord 'U32,U64->U64' \
            < book/src/examples/word-nat-record-trailing.sigmal > "$work/$target-word-nat-record-trailing.o"
        "$cli" "$target-object" recordAcc 'U32,U64->U64' \
            < book/src/examples/word-nat-record-accumulator.sigmal > "$work/$target-word-nat-record-accumulator.o"
        "$cli" "$target-object" scalarNestedStep 'U32,U32->U64' \
            < book/src/examples/word-nat-scalar-nested-step.sigmal > "$work/$target-word-nat-scalar-nested-step.o"
    done
    "$cli" x86_64-ir evalExpr variant/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
        < book/src/examples/variant-expr.sigmal > "$work/variant-expr-cli-x86.ll"
    diff -u "$work/variant-expr-c-api-x86.ll" "$work/variant-expr-cli-x86.ll"
    cmp "$work/variant-expr-c-api-x86.o" "$work/x86_64-variant-expr.o"
    "$cli" x86_64-ir mapExpr variant-result/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
        < book/src/examples/variant-map.sigmal > "$work/variant-map-cli-x86.ll"
    diff -u "$work/variant-map-c-api-x86.ll" "$work/variant-map-cli-x86.ll"
    cmp "$work/variant-map-c-api-x86.o" "$work/x86_64-variant-map.o"
    cmp "$work/variant-cross-c-api-x86.o" "$work/x86_64-variant-cross.o"
    cmp "$work/variant-bool-c-api-x86.o" "$work/x86_64-variant-bool.o"
    cmp "$work/variant-bool-c-api-wasm.o" "$work/wasm32-variant-bool.o"
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror "$caller" \
        "$work/x86_64-word-nat.o" "$work/x86_64-word-nat-accumulator.o" \
        "$work/x86_64-word-nat-fixed-pair.o" \
        "$work/x86_64-word-nat-index.o" "$work/x86_64-word-nat-last.o" \
        "$work/x86_64-word-nat-bool-result.o" "$work/x86_64-word-nat-byte-result.o" \
        "$work/x86_64-word-nat-after.o" \
        "$work/x86_64-word-nat-nested.o" "$work/x86_64-word-nat-test.o" \
        "$work/x86_64-word-nat-bool.o" "$work/x86_64-word-nat64.o" \
        "$work/x86_64-word-nat-constant.o" "$work/x86_64-word-nat-constant64.o" \
        "$work/x86_64-word-nat-walk64.o" "$work/x86_64-word-nat-choice64.o" \
        "$work/x86_64-word-nat-after-choice64.o" \
        "$work/x86_64-word-nat-match-operand.o" \
        "$work/x86_64-word-nat-call-argument.o" \
        "$work/x86_64-word-nat-choice-call-argument.o" \
        "$work/x86_64-word-nat-projected-call.o" \
        "$work/x86_64-word-nat-projected-enum.o" \
        "$work/x86_64-word-nat-shared-projected.o" \
        "$work/x86_64-word-nat-zero-arm-fold.o" \
        "$work/x86_64-word-nat-record-fib.o" \
        "$work/x86_64-word-nat-tail-fib.o" \
        "$work/x86_64-word-nat-tail-constant.o" \
        "$work/x86_64-word-nat-tail-index.o" \
        "$work/x86_64-word-nat-record-swap.o" \
        "$work/x86_64-word-nat-record-nested.o" \
        "$work/x86_64-word-nat-record-mixed.o" \
        "$work/x86_64-word-nat-record-constant.o" \
        "$work/x86_64-word-nat-record-trailing.o" \
        "$work/x86_64-word-nat-record-accumulator.o" \
        "$work/x86_64-word-nat-scalar-nested-step.o" \
        "$work/x86_64-repeat-word-nat.o" \
        "$work/x86_64-ram-fold-bounds.o" \
        "$work/x86_64-byte-fold-nat-seed.o" \
        "$work/x86_64-byte-fold-nat-step.o" \
        "$work/x86_64-byte-fold-selected-step.o" \
        "$work/x86_64-list-byte-fold-words.o" \
        "$work/x86_64-list-byte-record-fold.o" \
        "$work/x86_64-list-byte-right-fold.o" \
        "$work/x86_64-variant-score.o" \
        "$work/x86_64-variant-expr.o" -o "$work/word-nat"
    "$work/word-nat"
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -O2 -std=c11 \
        -Wall -Wextra -Werror -DTEST_WASM -c "$caller" -o "$work/word-nat-caller.o"
    "$cli" wasm32 checkWordNat 0 --import-u32 check_word_nat \
        --object "power=$work/wasm32-word-nat.o" \
        --object "accumulator=$work/wasm32-word-nat-accumulator.o" \
        --object "fixed-pair=$work/wasm32-word-nat-fixed-pair.o" \
        --object "index=$work/wasm32-word-nat-index.o" \
        --object "last=$work/wasm32-word-nat-last.o" \
        --object "bool-result=$work/wasm32-word-nat-bool-result.o" \
        --object "byte-result=$work/wasm32-word-nat-byte-result.o" \
        --object "after=$work/wasm32-word-nat-after.o" \
        --object "nested=$work/wasm32-word-nat-nested.o" \
        --object "test=$work/wasm32-word-nat-test.o" \
        --object "bool=$work/wasm32-word-nat-bool.o" \
        --object "power64=$work/wasm32-word-nat64.o" \
        --object "constant=$work/wasm32-word-nat-constant.o" \
        --object "constant64=$work/wasm32-word-nat-constant64.o" \
        --object "walk64=$work/wasm32-word-nat-walk64.o" \
        --object "choice64=$work/wasm32-word-nat-choice64.o" \
        --object "after-choice64=$work/wasm32-word-nat-after-choice64.o" \
        --object "match-operand=$work/wasm32-word-nat-match-operand.o" \
        --object "call-argument=$work/wasm32-word-nat-call-argument.o" \
        --object "choice-call-argument=$work/wasm32-word-nat-choice-call-argument.o" \
        --object "projected-call=$work/wasm32-word-nat-projected-call.o" \
        --object "projected-enum=$work/wasm32-word-nat-projected-enum.o" \
        --object "shared-projected=$work/wasm32-word-nat-shared-projected.o" \
        --object "zero-arm-fold=$work/wasm32-word-nat-zero-arm-fold.o" \
        --object "record-fib=$work/wasm32-word-nat-record-fib.o" \
        --object "tail-fib=$work/wasm32-word-nat-tail-fib.o" \
        --object "tail-constant=$work/wasm32-word-nat-tail-constant.o" \
        --object "tail-index=$work/wasm32-word-nat-tail-index.o" \
        --object "record-swap=$work/wasm32-word-nat-record-swap.o" \
        --object "record-nested=$work/wasm32-word-nat-record-nested.o" \
        --object "record-mixed=$work/wasm32-word-nat-record-mixed.o" \
        --object "record-constant=$work/wasm32-word-nat-record-constant.o" \
        --object "record-trailing=$work/wasm32-word-nat-record-trailing.o" \
        --object "record-accumulator=$work/wasm32-word-nat-record-accumulator.o" \
        --object "scalar-nested-step=$work/wasm32-word-nat-scalar-nested-step.o" \
        --object "repeat-word-nat=$work/wasm32-repeat-word-nat.o" \
        --object "ram-fold-bounds=$work/wasm32-ram-fold-bounds.o" \
        --object "byte-fold-nat-seed=$work/wasm32-byte-fold-nat-seed.o" \
        --object "byte-fold-nat-step=$work/wasm32-byte-fold-nat-step.o" \
        --object "byte-fold-selected-step=$work/wasm32-byte-fold-selected-step.o" \
        --object "list-byte-fold-words=$work/wasm32-list-byte-fold-words.o" \
        --object "list-byte-record-fold=$work/wasm32-list-byte-record-fold.o" \
        --object "list-byte-right-fold=$work/wasm32-list-byte-right-fold.o" \
        --object "variant-score=$work/wasm32-variant-score.o" \
        --object "variant-expr=$work/wasm32-variant-expr.o" \
        --object "caller=$work/word-nat-caller.o" \
        < book/src/examples/return-word.sigmal > "$work/word-nat.wasm"
    test "$(wasm-interp "$work/word-nat.wasm" -r checkWordNat)" = \
        'checkWordNat() => i32:0'
    echo 'Word-backed pure Nat recursion matched C on x86-64 and Wasm.'
)

check_variant_nested_selection() (
    for target in x86_64 wasm32; do
        "$cli" "$target-object" nestedSelectedAnswer \
            variant-result/Leaf:U32,Pick:Bool+Bool+Self+Self+Self \
            < book/src/examples/variant-nested-selected-answer.sigmal \
            > "$work/$target-nested-answer.o"
        "$cli" "$target-object" nestedSelectedResult \
            variant-result/Leaf:U32,Pick:Bool+Bool+Self+Self+Self \
            < book/src/examples/variant-nested-selected-result.sigmal \
            > "$work/$target-nested-result.o"
        "$cli" "$target-object" nestedSelectedReturn \
            variant-result/Leaf:U32,Pick:Bool+Bool+Self+Self+Self \
            < book/src/examples/variant-nested-selected-return.sigmal \
            > "$work/$target-nested-return.o"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror \
        compiler/tests/nested-answer-caller.c "$work/x86_64-nested-answer.o" \
        "$work/x86_64-nested-result.o" "$work/x86_64-nested-return.o" \
        -o "$work/nested-answer"
    "$work/nested-answer"
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    "${CLANG:-$tools/clang}" --target=wasm32-unknown-unknown -ffreestanding \
        -O2 -std=c11 -Wall -Wextra -Werror \
        -c compiler/tests/nested-answer-caller.c -o "$work/nested-answer-caller.o"
    wasm_ld="${LLD_PREFIX:-$(dirname "$tools")}/bin/wasm-ld"
    "$wasm_ld" --no-entry --export=check_nested_answer \
        "$work/nested-answer-caller.o" "$work/wasm32-nested-answer.o" \
        "$work/wasm32-nested-result.o" "$work/wasm32-nested-return.o" \
        -o "$work/nested-answer.wasm"
    test "$(wasm-interp "$work/nested-answer.wasm" -r check_nested_answer)" = \
        'check_nested_answer() => i32:0'
)

check_variant_bool_answer() (
    for target in x86_64 wasm32; do
        "$cli" "$target-object" treeNand \
            variant-map/Leaf:Bool,Fork:Self+Self::True,False \
            < book/src/examples/variant-bool-answer.sigmal \
            > "$work/$target-bool-answer.o"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror \
        compiler/tests/bool-answer-caller.c "$work/x86_64-bool-answer.o" \
        -o "$work/bool-answer"
    "$work/bool-answer"
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    "${CLANG:-$tools/clang}" --target=wasm32-unknown-unknown -ffreestanding \
        -O2 -std=c11 -Wall -Wextra -Werror \
        -c compiler/tests/bool-answer-caller.c -o "$work/bool-answer-caller.o"
    wasm_ld="${LLD_PREFIX:-$(dirname "$tools")}/bin/wasm-ld"
    "$wasm_ld" --no-entry --export=check_bool_answer \
        "$work/bool-answer-caller.o" "$work/wasm32-bool-answer.o" \
        -o "$work/bool-answer.wasm"
    test "$(wasm-interp "$work/bool-answer.wasm" -r check_bool_answer)" = \
        'check_bool_answer() => i32:0'
)

check_variant_win64_abi() (
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    "$cli" windows-x86_64-ir variantScore variant/Red,Green:U8,Blue:U32+Bool,Float:Float32 \
        < book/src/examples/variant-score.sigmal > "$work/variant-score-win64.ll"
    "$cli" windows-x86_64-ir evalExpr variant/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
        < book/src/examples/variant-expr.sigmal > "$work/variant-expr-win64.ll"
    "$cli" windows-x86_64-ir foldList variant/Nil,Cons:U32+Self \
        < book/src/examples/variant-list-fold.sigmal > "$work/variant-list-win64.ll"
    "$cli" windows-x86_64-ir all42 variant/Nil,Cons:U64+Self::Bool \
        < book/src/examples/variant-list-bool.sigmal > "$work/variant-list-bool-win64.ll"
    "$cli" windows-x86_64-ir rightPath variant/Leaf:U32,Node:Self+U32+Self \
        < book/src/examples/variant-right-path.sigmal > "$work/variant-right-win64.ll"
    "$cli" windows-x86_64-ir choosePath variant/Leaf:U32,Fork:Self+Self+Bool \
        < book/src/examples/variant-choice-tail.sigmal > "$work/variant-choice-tail-win64.ll"
    "$cli" windows-x86_64-ir chooseBool variant/Leaf:Bool,Fork:Self+Self+Bool::Bool \
        < book/src/examples/variant-choice-bool.sigmal > "$work/variant-choice-bool-win64.ll"
    "$cli" windows-x86_64-ir searchTree variant/Leaf:U32,Fork:Self+U32+Self::Bool/1 \
        < book/src/examples/variant-runtime-key.sigmal > "$work/variant-runtime-key-win64.ll"
    "$cli" windows-x86_64-ir keyedFold variant/Leaf:U32,Fork:Self+U32+Self::U32/1 \
        < book/src/examples/variant-keyed-fold.sigmal > "$work/variant-keyed-fold-win64.ll"
    "$cli" windows-x86_64-ir mapExpr variant-result/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
        < book/src/examples/variant-map.sigmal > "$work/variant-map-win64.ll"
    "$cli" windows-x86_64-ir bumpNat variant-result/Zero,S:Self \
        < book/src/examples/variant-nat-bump.sigmal > "$work/variant-nat-bump-win64.ll"
    "$cli" windows-x86_64-ir chooseResult variant-result/Lit:Bool+U32,A:U32,B:Self \
        < book/src/examples/variant-choice-head.sigmal > "$work/variant-choice-win64.ll"
    "$cli" windows-x86_64-ir rewriteTree variant-result/Leaf:U32,Wrap:Self,Pair:Self+Self \
        < book/src/examples/variant-inspect-child.sigmal > "$work/variant-inspect-win64.ll"
    "$cli" windows-x86_64-ir rewriteTreePermuted variant-result/Pair:Self+Self,Leaf:U32,Wrap:Self \
        < book/src/examples/variant-inspect-child.sigmal > "$work/variant-inspect-permuted-win64.ll"
    "$cli" windows-x86_64-ir rewriteScalar variant-result/Leaf:U32,Wrap:Self \
        < book/src/examples/variant-scalar-child.sigmal > "$work/variant-scalar-win64.ll"
    "$cli" windows-x86_64-ir selectedAnswer variant-result/Leaf:U32,Pick:Bool+Self+Self \
        < book/src/examples/variant-selected-answer.sigmal > "$work/variant-selected-win64.ll"
    "$cli" windows-x86_64-ir selectedResult variant-result/Leaf:U32,Wrap:Self,Choose:Bool+Self+Self \
        < book/src/examples/variant-selected-result.sigmal > "$work/variant-selected-result-win64.ll"
    "$cli" windows-x86_64-ir toChain variant-map/Leaf:U32,Wrap:Self::Item:U32+Self,Nil,Spare \
        < book/src/examples/variant-cross-family.sigmal > "$work/variant-cross-win64.ll"
    "$cli" windows-x86_64-ir isZero variant-map/Leaf:U32,Flag:Bool,Wrap:Self::True,False \
        < book/src/examples/variant-computed-bool.sigmal > "$work/variant-bool-win64.ll"
    "$cli" windows-x86_64-ir wideSum variant/Leaf:U64,Pair:Self+Self::U64 \
        < book/src/examples/variant-wide-sum.sigmal > "$work/variant-wide-win64.ll"
    "$cli" windows-x86_64-ir boolFold variant/Leaf:U32,Flag:Bool,Wrap:Self::Bool \
        < book/src/examples/variant-computed-bool.sigmal > "$work/variant-bool-fold-win64.ll"
    for name in variant-score variant-expr variant-list variant-list-bool variant-right variant-choice-tail variant-choice-bool variant-runtime-key variant-keyed-fold variant-map variant-nat-bump variant-choice variant-inspect variant-inspect-permuted variant-scalar variant-selected variant-selected-result variant-cross variant-bool variant-wide variant-bool-fold; do
        sed 's/^define i32 @/define win64cc i32 @/' \
            "$work/$name-win64.ll" > "$work/$name-win64-host.ll"
        "$tools/llc" -filetype=obj -relocation-model=pic -mtriple=x86_64-unknown-linux-gnu \
            "$work/$name-win64-host.ll" -o "$work/$name-win64-host.o"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -DTEST_WIN64_ABI \
        compiler/tests/variant-caller.c \
        "$work/variant-score-win64-host.o" "$work/variant-expr-win64-host.o" \
        "$work/variant-list-win64-host.o" "$work/variant-list-bool-win64-host.o" \
        "$work/variant-right-win64-host.o" \
        "$work/variant-choice-tail-win64-host.o" "$work/variant-choice-bool-win64-host.o" \
        "$work/variant-runtime-key-win64-host.o" \
        "$work/variant-keyed-fold-win64-host.o" \
        "$work/variant-map-win64-host.o" \
        "$work/variant-nat-bump-win64-host.o" \
        "$work/variant-choice-win64-host.o" \
        "$work/variant-inspect-win64-host.o" \
        "$work/variant-inspect-permuted-win64-host.o" \
        "$work/variant-scalar-win64-host.o" \
        "$work/variant-selected-win64-host.o" \
        "$work/variant-selected-result-win64-host.o" \
        "$work/variant-cross-win64-host.o" \
        "$work/variant-bool-win64-host.o" \
        "$work/variant-wide-win64-host.o" \
        "$work/variant-bool-fold-win64-host.o" \
        -o "$work/variant-win64-host"
    "$work/variant-win64-host"
    echo 'Win64 variant calls matched C on x86-64.'
)

check_runtime_nat_win64_abi() (
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    for entry in 'plus1:runtimePlus1:Nat->Nat' \
                 'nested-product:runtimeNestedProduct:Nat,Nat->Nat'; do
        kind=${entry%%:*}
        rest=${entry#*:}
        name=${rest%%:*}
        signature=${rest#*:}
        "$cli" windows-x86_64-ir "$name" "$signature" \
            < "book/src/examples/runtime-nat-$kind.sigmal" > "$work/nat-$kind-win64.ll"
        "$cli" x86_64-ir "$name" "$signature" \
            < "book/src/examples/runtime-nat-$kind.sigmal" > "$work/nat-$kind-sysv.ll"
        cmp "$work/nat-$kind-win64.ll" "$work/nat-$kind-sysv.ll"
        sed -e 's/^define i32 @/define win64cc i32 @/' \
            -e 's/^define internal i128 @/define internal win64cc i128 @/' \
            -e 's/= call i128 @/= call win64cc i128 @/' \
            "$work/nat-$kind-win64.ll" > "$work/nat-$kind-win64-host.ll"
        if grep -Eq '^define internal i128 @|= call i128 @' \
            "$work/nat-$kind-win64-host.ll"; then exit 1; fi
        "$tools/llc" -filetype=obj -relocation-model=pic \
            -mtriple=x86_64-unknown-linux-gnu \
            "$work/nat-$kind-win64-host.ll" -o "$work/nat-$kind-win64-host.o"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror \
        compiler/tests/nat-win64-caller.c \
        "$work/nat-plus1-win64-host.o" "$work/nat-nested-product-win64-host.o" \
        -o "$work/nat-win64-host"
    "$work/nat-win64-host"
    echo 'Win64 buffered Nat calls matched C on x86-64.'
)

check_runtime_nat() (
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    clang=${CLANG:-clang}
    if [ -z "${CLANG:-}" ] && ! command -v clang >/dev/null; then
        clang=$tools/clang
    fi
    wasm_ld=${LLD_PREFIX:-$(dirname "$tools")}/bin/wasm-ld
    for target in x86_64 wasm32; do
        "$cli" "${target}-object" --export 'bump=Nat->Nat' \
            --export 'left=Nat,Nat->Nat' \
            < book/src/examples/runtime-nat-record.sigmal > "$work/$target-nat-record.o"
        test -z "$("$tools/llvm-nm" -u "$work/$target-nat-record.o")"
    done
    "$cc" -std=c11 -O2 -pie -ffreestanding -fno-builtin -Wall -Wextra -Werror \
        book/src/examples/check-runtime-nat-record.c "$work/x86_64-nat-record.o" \
        -o "$work/nat-record"
    "$work/nat-record"
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -fno-builtin \
        -O2 -std=c11 -Wall -Wextra -Werror \
        -c book/src/examples/check-runtime-nat-record.c -o "$work/nat-record-caller.o"
    "$wasm_ld" --no-entry --export=check_runtime_nat_record \
        "$work/nat-record-caller.o" "$work/wasm32-nat-record.o" \
        -o "$work/nat-record.wasm"
    test "$(wasm-interp "$work/nat-record.wasm" -r check_runtime_nat_record)" = \
        'check_runtime_nat_record() => i32:0'
    for target in x86_64 wasm32; do
        for kind in identity pred pred-plus1 pred-plus2 pred-plus256 plus1 plus256 plus257 double triple5 stride257 wide-scale twice fourfold three-plus1 nine-plus20 four-plus2 plus-max constant0 constant5 constant64 constant300 uniform-match choice choose-input nested-choice square square-plus511 square-affine; do
            case $kind in
                identity) name=runtimeIdentity ;;
                pred) name=runtimePred ;;
                pred-plus1) name=runtimePredPlus1 ;;
                pred-plus2) name=runtimePredPlus2 ;;
                pred-plus256) name=runtimePredPlus256 ;;
                plus1) name=runtimePlus1 ;;
                plus256) name=runtimePlus256 ;;
                plus257) name=runtimePlus257 ;;
                double) name=runtimeDouble ;;
                triple5) name=runtimeTriple5 ;;
                stride257) name=runtimeStride257 ;;
                wide-scale) name=runtimeWideScale ;;
                twice) name=runtimeTwice ;;
                fourfold) name=runtimeFourfold ;;
                three-plus1) name=runtimeThreePlus1 ;;
                nine-plus20) name=runtimeNinePlus20 ;;
                four-plus2) name=runtimeFourPlus2 ;;
                plus-max) name=runtimePlusMax ;;
                constant0) name=runtimeConstant0 ;;
                constant5) name=runtimeConstant5 ;;
                constant64) name=runtimeConstant64 ;;
                constant300) name=runtimeConstant300 ;;
                uniform-match) name=runtimeUniform ;;
                choice) name=runtimeChoice ;;
                choose-input) name=runtimeChooseInput ;;
                nested-choice) name=runtimeNestedChoice ;;
                square) name=runtimeSquare ;;
                square-plus511) name=runtimeSquarePlus511 ;;
                square-affine) name=runtimeSquareAffine ;;
            esac
            "$cli" "$target-object" "$name" 'Nat->Nat' \
                < "book/src/examples/runtime-nat-$kind.sigmal" \
                > "$work/$target-runtime-$kind.o"
            undefined=$("$tools/llvm-nm" -u "$work/$target-runtime-$kind.o")
            test -z "$undefined"
        done
        for kind in add add-first first-stride2 subject-zero wide-add weighted left mul mul-plus1 mul-plus511 product-affine nested-product nested-pred products-sub abs-difference sub sub-swap sub-plus1 sub-swap-plus1 sub-affine sub-swap-affine two-constant two-uniform-match two-choice; do
            case $kind in
                add) name=runtimeAdd ;;
                add-first) name=runtimeAddFirst ;;
                first-stride2) name=runtimeFirstStride2 ;;
                subject-zero) name=runtimeSubjectZero ;;
                wide-add) name=runtimeWideAdd ;;
                weighted) name=runtimeWeighted ;;
                left) name=runtimeLeft ;;
                mul) name=runtimeMul ;;
                mul-plus1) name=runtimeMulPlus1 ;;
                mul-plus511) name=runtimeMulPlus511 ;;
                product-affine) name=runtimeProductAffine ;;
                nested-product) name=runtimeNestedProduct ;;
                nested-pred) name=runtimeNestedPred ;;
                products-sub) name=runtimeProductsSub ;;
                abs-difference) name=runtimeAbsDifference ;;
                sub) name=runtimeSub ;;
                sub-swap) name=runtimeSubSwap ;;
                sub-plus1) name=runtimeSubPlus1 ;;
                sub-swap-plus1) name=runtimeSubSwapPlus1 ;;
                sub-affine) name=runtimeSubAffine ;;
                sub-swap-affine) name=runtimeSubSwapAffine ;;
                two-constant) name=runtimeConstantTwo ;;
                two-uniform-match) name=runtimeUniformTwo ;;
                two-choice) name=runtimeChooseTwo ;;
            esac
            "$cli" "$target-object" "$name" 'Nat,Nat->Nat' \
                < "book/src/examples/runtime-nat-$kind.sigmal" \
                > "$work/$target-nat2-$kind.o"
            undefined=$("$tools/llvm-nm" -u "$work/$target-nat2-$kind.o")
            test -z "$undefined"
        done
    done
    cmp "$work/runtime-nat-c-api-x86.o" "$work/x86_64-runtime-plus1.o"
    cmp "$work/runtime-nat-c-api-wasm.o" "$work/wasm32-runtime-plus1.o"
    cmp "$work/runtime-nat2-c-api-x86.o" "$work/x86_64-nat2-left.o"
    cmp "$work/runtime-nat2-c-api-wasm.o" "$work/wasm32-nat2-left.o"
    "$cc" -std=c11 -O2 -pie -ffreestanding -fno-builtin -Wall -Wextra -Werror \
        book/src/examples/check-runtime-nat.c "$work"/x86_64-runtime-*.o \
        -o "$work/runtime-nat"
    "$work/runtime-nat"
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -fno-builtin \
        -O2 -std=c11 -Wall -Wextra -Werror \
        -c book/src/examples/check-runtime-nat.c -o "$work/runtime-nat-caller.o"
    "$wasm_ld" --no-entry --export=check_runtime_nat \
        "$work/runtime-nat-caller.o" "$work"/wasm32-runtime-*.o \
        -o "$work/runtime-nat.wasm"
    test "$(wasm-interp "$work/runtime-nat.wasm" -r check_runtime_nat)" = \
        'check_runtime_nat() => i32:0'
    set -- --object "caller=$work/runtime-nat-caller.o"
    for object in "$work"/wasm32-runtime-*.o; do
        set -- "$@" --object "nat=$object"
    done
    PATH=/nonexistent "$cli" wasm32 --link-objects check_runtime_nat "$@" \
        > "$work/runtime-nat-embedded.wasm"
    test "$(wasm-interp "$work/runtime-nat-embedded.wasm" -r check_runtime_nat)" = \
        'check_runtime_nat() => i32:0'
    "$cc" -std=c11 -O2 -pie -ffreestanding -fno-builtin -Wall -Wextra -Werror \
        book/src/examples/check-runtime-nat-two.c "$work"/x86_64-nat2-*.o \
        -o "$work/runtime-nat-two"
    "$work/runtime-nat-two"
    "$clang" --target=wasm32-unknown-unknown -ffreestanding -fno-builtin \
        -O2 -std=c11 -Wall -Wextra -Werror \
        -c book/src/examples/check-runtime-nat-two.c -o "$work/runtime-nat-two-caller.o"
    "$wasm_ld" --no-entry --export=check_runtime_nat_two \
        "$work/runtime-nat-two-caller.o" "$work"/wasm32-nat2-*.o \
        -o "$work/runtime-nat-two.wasm"
    test "$(wasm-interp "$work/runtime-nat-two.wasm" -r check_runtime_nat_two)" = \
        'check_runtime_nat_two() => i32:0'
    for kind in pred pred-plus1 pred-plus2 pred-plus256 plus1 double triple5 stride257 wide-scale twice fourfold three-plus1 nine-plus20 four-plus2 plus-max constant0 constant5 constant64 constant300 uniform-match choice choose-input nested-choice square square-plus511 square-affine; do
        case $kind in
            pred) name=runtimePred ;;
            pred-plus1) name=runtimePredPlus1 ;;
            pred-plus2) name=runtimePredPlus2 ;;
            pred-plus256) name=runtimePredPlus256 ;;
            plus1) name=runtimePlus1 ;;
            double) name=runtimeDouble ;;
            triple5) name=runtimeTriple5 ;;
            stride257) name=runtimeStride257 ;;
            wide-scale) name=runtimeWideScale ;;
            twice) name=runtimeTwice ;;
            fourfold) name=runtimeFourfold ;;
            three-plus1) name=runtimeThreePlus1 ;;
            nine-plus20) name=runtimeNinePlus20 ;;
            four-plus2) name=runtimeFourPlus2 ;;
            plus-max) name=runtimePlusMax ;;
            constant0) name=runtimeConstant0 ;;
            constant5) name=runtimeConstant5 ;;
            constant64) name=runtimeConstant64 ;;
            constant300) name=runtimeConstant300 ;;
            uniform-match) name=runtimeUniform ;;
            choice) name=runtimeChoice ;;
            choose-input) name=runtimeChooseInput ;;
            nested-choice) name=runtimeNestedChoice ;;
            square) name=runtimeSquare ;;
            square-plus511) name=runtimeSquarePlus511 ;;
            square-affine) name=runtimeSquareAffine ;;
        esac
        "$cli" x86_64-ir "$name" 'Nat->Nat' \
            < "book/src/examples/runtime-nat-$kind.sigmal" > "$work/runtime-nat-$kind.ll"
        "$tools/opt" -passes='default<O3>' -verify-each "$work/runtime-nat-$kind.ll" \
            -o "$work/runtime-nat-$kind.bc"
        "$tools/llc" -O=3 -filetype=obj -relocation-model=pic \
            "$work/runtime-nat-$kind.bc" -o "$work/runtime-nat-$kind-optimized.o"
        undefined=$("$tools/llvm-nm" -u "$work/runtime-nat-$kind-optimized.o")
        test -z "$undefined"
    done
    "$cc" -std=c11 -O2 -pie -ffreestanding -fno-builtin -Wall -Wextra -Werror \
        book/src/examples/check-runtime-nat.c \
        "$work/x86_64-runtime-identity.o" "$work/runtime-nat-plus1-optimized.o" \
        "$work/x86_64-runtime-plus256.o" "$work/x86_64-runtime-plus257.o" \
        "$work/runtime-nat-double-optimized.o" "$work/runtime-nat-triple5-optimized.o" \
        "$work/runtime-nat-stride257-optimized.o" \
        "$work/runtime-nat-wide-scale-optimized.o" \
        "$work/runtime-nat-twice-optimized.o" "$work/runtime-nat-fourfold-optimized.o" \
        "$work/runtime-nat-three-plus1-optimized.o" \
        "$work/runtime-nat-nine-plus20-optimized.o" "$work/runtime-nat-four-plus2-optimized.o" \
        "$work/runtime-nat-plus-max-optimized.o" \
        "$work/runtime-nat-constant0-optimized.o" "$work/runtime-nat-constant5-optimized.o" \
        "$work/runtime-nat-constant64-optimized.o" \
        "$work/runtime-nat-constant300-optimized.o" \
        "$work/runtime-nat-uniform-match-optimized.o" \
        "$work/runtime-nat-choice-optimized.o" \
        "$work/runtime-nat-choose-input-optimized.o" \
        "$work/runtime-nat-nested-choice-optimized.o" \
        "$work/runtime-nat-pred-optimized.o" \
        "$work/runtime-nat-pred-plus1-optimized.o" \
        "$work/runtime-nat-pred-plus2-optimized.o" \
        "$work/runtime-nat-pred-plus256-optimized.o" \
        "$work/runtime-nat-square-optimized.o" \
        "$work/runtime-nat-square-plus511-optimized.o" \
        "$work/runtime-nat-square-affine-optimized.o" \
        -o "$work/runtime-nat-optimized"
    "$work/runtime-nat-optimized"
    for kind in add add-first first-stride2 subject-zero wide-add weighted left mul mul-plus1 mul-plus511 product-affine nested-product nested-pred products-sub abs-difference sub sub-swap sub-plus1 sub-swap-plus1 sub-affine sub-swap-affine two-constant two-uniform-match two-choice; do
        case $kind in
            add) name=runtimeAdd ;;
            add-first) name=runtimeAddFirst ;;
            first-stride2) name=runtimeFirstStride2 ;;
            subject-zero) name=runtimeSubjectZero ;;
            wide-add) name=runtimeWideAdd ;;
            weighted) name=runtimeWeighted ;;
            left) name=runtimeLeft ;;
            mul) name=runtimeMul ;;
            mul-plus1) name=runtimeMulPlus1 ;;
            mul-plus511) name=runtimeMulPlus511 ;;
            product-affine) name=runtimeProductAffine ;;
            nested-product) name=runtimeNestedProduct ;;
            nested-pred) name=runtimeNestedPred ;;
            products-sub) name=runtimeProductsSub ;;
            abs-difference) name=runtimeAbsDifference ;;
            sub) name=runtimeSub ;;
            sub-swap) name=runtimeSubSwap ;;
            sub-plus1) name=runtimeSubPlus1 ;;
            sub-swap-plus1) name=runtimeSubSwapPlus1 ;;
            sub-affine) name=runtimeSubAffine ;;
            sub-swap-affine) name=runtimeSubSwapAffine ;;
            two-constant) name=runtimeConstantTwo ;;
            two-uniform-match) name=runtimeUniformTwo ;;
            two-choice) name=runtimeChooseTwo ;;
        esac
        "$cli" x86_64-ir "$name" 'Nat,Nat->Nat' \
            < "book/src/examples/runtime-nat-$kind.sigmal" > "$work/nat2-$kind.ll"
        "$tools/opt" -passes='default<O3>' -verify-each "$work/nat2-$kind.ll" \
            -o "$work/nat2-$kind.bc"
        "$tools/llc" -O=3 -filetype=obj -relocation-model=pic \
            "$work/nat2-$kind.bc" -o "$work/nat2-$kind-optimized.o"
        undefined=$("$tools/llvm-nm" -u "$work/nat2-$kind-optimized.o")
        test -z "$undefined"
    done
    "$cc" -std=c11 -O2 -pie -ffreestanding -fno-builtin -Wall -Wextra -Werror \
        book/src/examples/check-runtime-nat-two.c "$work"/nat2-*-optimized.o \
        -o "$work/runtime-nat-two-optimized"
    "$work/runtime-nat-two-optimized"
    echo 'Buffered pure Nat arithmetic matched C on x86-64 and Wasm.'
)
