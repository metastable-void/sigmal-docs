# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Shared by the hosted and freestanding compiler checks.
: "${work:?test directory required}" "${cli:?compiler path required}" "${cc:?C compiler required}"

relink_record() {
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$format" --link-objects "$1" "$kernel" --object "api=$work/fields.o"
    else
        "$cli" "$format" --link-objects "$1" --object "api=$work/fields.o"
    fi
}

# Check one linked image with several signatures from the same source.
# With a kernel, also build it in QEMU and compare every byte.
build_record() (
    names=$1
    first=$2
    shift 2
    "$cli" "$format" --export "$first" "$@" < "$source" > "$image"
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$format" --export "$first" "$kernel" "$@" < "$source" > "$work/fields.guest"
        cmp "$image" "$work/fields.guest"
    fi
    "$cli" "$format-object" --export "$first" "$@" < "$source" > "$work/fields.o"
    relink_record "$names" > "$work/relinked"
    cmp "$image" "$work/relinked"
    size=$(wc -c < "$image")
    if "$cli" "$format" --export "$first" "$@" --max-link-bytes "$((size - 1))" \
        < "$source" > "$work/limit.out" 2> "$work/limit.err"; then exit 1; fi
    test ! -s "$work/limit.out"
    grep -q 'output byte limit' "$work/limit.err"
)

check_record_exports() (
    format=$1
    kernel=${2-}
    source=book/src/examples/arithmetic-exports.sigmal
    case $format in
        wasm32) image=$work/fields.wasm ;;
        x86_64) image=$work/libfields.so ;;
        *) exit 1 ;;
    esac
    set -- --export difference=2 --export 'echo=I8->I8' --export answer=0
    build_record add,difference,echo,answer add=2 "$@"
    if [ "$format" = wasm32 ]; then
        wasm-validate "$image"
        test "$(wasm-interp "$image" -r add -a i32:40 -a i32:2)" = 'add(i32:40, i32:2) => i32:42'
        test "$(wasm-interp "$image" -r difference -a i32:85 -a i32:43)" = 'difference(i32:85, i32:43) => i32:42'
        test "$(wasm-interp "$image" -r echo -a i32:4294967295)" = 'echo(i32:4294967295) => i32:4294967295'
        test "$(wasm-interp "$image" -r answer)" = 'answer() => i32:42'
    else
        "$cc" -std=c11 -Wall -Wextra -Werror -x c - -L"$work" -lfields -o "$work/run-fields" <<'EOF'
#include <stdint.h>
extern uint32_t add(uint32_t, uint32_t), difference(uint32_t, uint32_t), answer(void);
extern int8_t echo(int8_t);
int main(void) {
    return add(40, 2) != 42 || difference(85, 43) != 42 || echo(-1) != -1 || answer() != 42;
}
EOF
        LD_LIBRARY_PATH=$work "$work/run-fields"
    fi
    echo "Called all four record exports on $format."
    check_fold_exports "$format" "$kernel"
    check_access_exports "$format" "$kernel"
)

check_access_exports() (
    format=$1
    kernel=$2
    source=book/src/examples/byte-access.sigmal
    image=$work/access.$format
    build_record peek,poke,sum peek=1 --load-u8 access --callback-u32 report/1 \
        --export 'poke=U32,U8->U32' --callback 'report=U32->U32' --store-u8 access --export sum=bytes
    if [ "$format" = wasm32 ]; then
        for name in peek poke sum; do
            relink_record "$name" > "$work/access-one.wasm"
            wasm-objdump -x "$work/access-one.wasm" > "$work/access-one.txt"
            if [ "$name" = sum ]; then
                if grep -Fq -e '-> "__indirect_function_table"' "$work/access-one.txt"; then exit 1; fi
                grep -Fq 'pages: initial=1 max=1' "$work/access-one.txt"
            else
                grep -Fq -e '-> "__indirect_function_table"' "$work/access-one.txt"
                if grep -Fq 'pages: initial=1 max=1' "$work/access-one.txt"; then exit 1; fi
            fi
        done
    fi
    printf '.machine.wrapAdd 1\n' | "$cli" "$format-object" report 1 > "$work/report.o"
    set -- --load-u8 access --call-u32 report/1 --export 'poke=U32,U8->U32' \
        --call 'report=U32->U32' --store-u8 access
    if [ "$format" = x86_64 ]; then
        set -- "$@" --export sum=bytes
    else
        "$cli" wasm32-object --export peek=1 "$@" --export sum=bytes < "$source" > "$work/fields.o"
        relink_record sum > "$work/sum.wasm"
        test "$(wasm-interp "$work/sum.wasm" -r sum -a i32:32768 -a i32:1)" = 'sum(i32:32768, i32:1) => i32:0'
        if relink_record peek,sum > "$work/unresolved" 2> "$work/unresolved.err"; then exit 1; fi
        test ! -s "$work/unresolved"
        grep -q 'undefined symbol: report' "$work/unresolved.err"
        "$cli" wasm32 --link-objects peek --object "api=$work/fields.o" --object "report=$work/report.o" > "$work/peek.wasm"
        test "$(wasm-interp "$work/peek.wasm" -r peek -a i32:32768 -a i32:0)" = 'peek(i32:32768, i32:0) => i32:1'
    fi
    set -- "$@" --object "report=$work/report.o"
    "$cli" "$format" --export peek=1 "$@" < "$source" > "$work/access-linked.$format"
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$format" --export peek=1 "$kernel" "$@" < "$source" > "$work/linked.guest"
        cmp "$work/linked.guest" "$work/access-linked.$format"
    fi
    for suffix in '' -linked; do
        image=$work/access$suffix.$format
        if [ "$format" = x86_64 ]; then
            set --
            if [ -n "$suffix" ]; then set -- -DLINKED_REPORT; fi
            "$cc" -std=c11 -Wall -Wextra -Werror "$@" book/src/examples/byte-access.c "$image" -o "$work/access"
            "$work/access"
        else
            { wasm_module "$image"; cat "book/src/examples/byte-access$suffix.wast"; } > "$work/access.wast"
            (cd "$work" && wast2json access.wast -o access.json && cmp access.0.wasm "$image" && spectest-interp access.json)
        fi
    done
    echo "Per-field RAM, callbacks and a shared linked function passed on $format."
)

check_fold_exports() (
    format=$1
    kernel=$2
    source=book/src/examples/checksum-exports.sigmal
    image=$work/libchecksums.so
    if [ "$format" = wasm32 ]; then image=$work/checksums.wasm; fi
    build_record sum,update,combine sum=bytes --export update=bytes/1 --export combine=2
    if [ "$format" = x86_64 ]; then
        "$cc" -std=c11 -Wall -Wextra -Werror -x c - -L"$work" -lchecksums -o "$work/run-folds" <<'EOF'
#include <stddef.h>
#include <stdint.h>
extern uint32_t sum(const uint8_t *, size_t), update(const uint8_t *, size_t, uint32_t);
extern uint32_t combine(uint32_t, uint32_t);
int main(void) {
    const uint8_t bytes[] = {17, 42, 255};
    return sum(bytes, 3) != 314 || update(NULL, 0, 42) != 42 ||
           update(bytes + 1, 2, sum(bytes, 1)) != 314 || combine(17, 297) != 314;
}
EOF
        LD_LIBRARY_PATH=$work "$work/run-folds"
    else
        for name in sum update combine; do
            relink_record "$name" > "$work/one.wasm"
            wasm-objdump -x -j Memory "$work/one.wasm" > "$work/pages"
            if [ "$name" = combine ]; then
                if grep -Fq 'initial=1 max=1' "$work/pages"; then exit 1; fi
            else
                grep -Fq 'initial=1 max=1' "$work/pages"
            fi
        done
        cd "$work" || exit 1
        {
            wasm_module checksums.wasm | sed '1s/module binary/module $api binary/'
            cat <<'EOF'
(register "api")
(module (import "api" "memory" (memory 1 1)) (data (i32.const 65533) "\11\2a\ff"))
(assert_return (invoke $api "sum" (i32.const 65533) (i32.const 3)) (i32.const 314))
(assert_return (invoke $api "update" (i32.const 65534) (i32.const 2) (i32.const 17)) (i32.const 314))
(assert_return (invoke $api "update" (i32.const 65536) (i32.const 0) (i32.const 42)) (i32.const 42))
(assert_return (invoke $api "combine" (i32.const 17) (i32.const 297)) (i32.const 314))
EOF
        } > checksums.wast
        wast2json checksums.wast -o checksums.json
        cmp checksums.wasm checksums.0.wasm
        spectest-interp checksums.json
    fi
    echo "Called both byte folds and the scalar export on $format."
)

scalar_pair() {
    elf=$work/$1.so
    wasm=$work/$1.wasm
    "$cli" x86_64 "$1" "$2" < "$3" > "$elf"
    "$cli" wasm32 "$1" "$2" < "$3" > "$wasm"
    shift 3
    check_scalar_images "$@"
}

check_scalar_images() {
    if [ "$#" -eq 2 ]; then
        cmp "$elf" "$1"
        cmp "$wasm" "$2"
        elf=$1
        wasm=$2
    fi
    wasm-validate "$wasm"
}

# Register the exact bytes returned by the linker in WABT's script runner.
wasm_module() {
    printf '(module binary "'
    od -A n -v -t x1 "$1" | awk '{for(i=1;i<=NF;i++) printf "\\%s", $i}'
    printf '")\n'
}

# Run the book's C caller and Wasm assertions against the Sigmal exports.
check_flags() (
    target=$1
    kernel=${2-}
    src=book/src/examples/flag-bindings.sigmal
    fixture=book/src/examples/flag-bindings.txt
    image=$work/flags.$target
    set -- --export 'decode_byte=U8->U32' --export decode_word=1 --export 'invert=Bool->Bool'
    "$cli" "$target" --export 'from_bool=Bool->U32' "$@" < "$src" > "$image"
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$target" --export 'from_bool=Bool->U32' "$kernel" "$@" \
            < "$src" > "$work/flags.guest"
        cmp "$image" "$work/flags.guest"
        image=$work/flags.guest
    fi
    if [ "$target" = x86_64 ]; then
        awk '/^\/\/--- / { emit = ($2 == "caller.c"); next } emit' "$fixture" > "$work/flags.c"
        "$cc" -std=c11 -O2 -Wall -Wextra -Werror "$work/flags.c" "$image" -o "$work/run-flags"
        "$work/run-flags"
    else
        wasm_module "$image" > "$work/flags.wast"
        sed '1,/^\/\/--- assertions.wast$/d' "$fixture" >> "$work/flags.wast"
        grep -q '^[(]assert_return' "$work/flags.wast"
        cd "$work" || exit 1
        wast2json flags.wast -o flags.json
        cmp "$image" flags.0.wasm
        spectest-interp flags.json
    fi
    echo "Checked Boolean, byte and word arguments on $target."
)

scalar_provider() (
    src=$2 provider=$3
    case $1 in
        x86_64) set -- "$cc" -fPIC ;;
        wasm32)
            clang=${CLANG:-clang}
            if ! command -v "$clang" >/dev/null; then
                clang=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/clang
            fi
            set -- "$clang" --target=wasm32-unknown-unknown ;;
        *) exit 1 ;;
    esac
    "$@" -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding \
        -c "$src" -o "$provider"
)

# Run the same C caller against host and guest builds on both targets.
check_actions() (
    check_action "$1" "${2-}" route 'Bool,U8->Unit' route-byte \
        --call 'sendByte=U8->Unit' --callback 'alternate=U8->Unit' --call 'flush=->Unit'
    check_action "$1" "${2-}" serve 1 serve --callback 'acceptOne=->U32' \
        --callback 'handleOne=U32,U32->U32' --callback 'closeOne=U32->Unit' --repeat again
)

check_action() (
    target=$1 kernel=$2 name=$3 signature=$4 fixture=book/src/examples/$5
    shift 5
    source=$fixture.sigmal
    caller=$work/action-caller.o
    writer=$work/action.o
    image=$work/action.$target
    scalar_provider "$target" "$fixture.c" "$caller"
    "$cli" "$target-object" "$name" "$signature" "$@" < "$source" > "$writer"
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$target-object" "$name" "$signature" "$kernel" "$@" \
            < "$source" > "$work/guest-action.o"
        cmp "$writer" "$work/guest-action.o"
        writer=$work/guest-action.o
    fi
    set -- --object "caller=$caller" --object "entry=$writer"
    "$cli" "$target" --link-objects run "$@" > "$image"
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$target" --link-objects run "$kernel" "$@" > "$work/guest-action"
        cmp "$image" "$work/guest-action"
        image=$work/guest-action
    fi
    if [ "$target" = wasm32 ]; then
        wasm-validate "$image"
        test "$(wasm-interp "$image" -r run)" = 'run() => i32:42'
    else
        "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$image" -o "$work/run-action" <<'EOF'
#include <stdint.h>
extern uint32_t run(void);
int main(void) { return run() != 42; }
EOF
        "$work/run-action"
        if [ -n "$kernel" ]; then
            "$cc" -c compiler/native/qemu-pvh.S -o "$work/action-start.o"
            sh compiler/run-guest.sh x86_64-exe --link-objects run "$kernel" "$@" \
                --object "startup=$work/action-start.o" > "$work/action.elf"
            status=0
            timeout 15 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
                -nodefaults -nic none -display none -no-reboot -kernel "$work/action.elf" \
                -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
            test "$status" -eq 85
            echo "A fresh VM ran $name and returned 42."
        fi
    fi
    echo "Checked $name with a C caller on $target."
)

# Link two C functions and install a typed callback in the target caller.
check_sample_calls() (
    target=$1
    kernel=${2-}
    src=book/src/examples/log-sample.sigmal
    provider=$work/samples.o
    image=$work/samples.$target
    scalar_provider "$target" book/src/examples/sample-provider.c "$provider"
    set -- --call 'readSample=I8,U16->Float64' --call 'lastSample=I8->Float64' \
        --callback 'record=U16,Float64->I16' --object "provider=$provider"
    "$cli" "$target" logSample 'U32,I8,U16->I16' "$@" < "$src" > "$image"
    if [ -n "$kernel" ]; then
        sh compiler/run-guest.sh "$target" logSample 'U32,I8,U16->I16' "$kernel" "$@" \
            < "$src" > "$work/samples.guest"
        cmp "$image" "$work/samples.guest"
        image=$work/samples.guest
        "$cli" "$target" logSample 'U32,I8,U16->I16' --callback 'readSample=I8,U16->Float64' \
            --callback 'lastSample=I8->Float64' --callback 'record=U16,Float64->I16' \
            < "$src" > "$work/indirect"
        cmp "$work/indirect" "$work/log-$target"
    fi
    if [ "$target" = x86_64 ]; then
        "$cc" -std=c11 -O2 -Wall -Wextra -Werror book/src/examples/log-sample.c \
            "$image" -o "$work/log-sample"
        "$work/log-sample"
    else
        { wasm_module "$image"; cat book/src/examples/log-sample.wast; } > "$work/samples.wast"
        cmp_image=$(basename "$image")
        cd "$work" || exit 1
        wast2json samples.wast -o samples.json
        cmp "$cmp_image" samples.0.wasm
        spectest-interp samples.json
    fi
    echo "Typed calls and callbacks preserved the NaN payload and negative zero on $target."
)

check_byte_arithmetic() (
    target=$1
    prefix=${2-}
    case $target in wasm32) ext=wasm ;; x86_64) ext=so ;; esac
    out=ops.$ext
    "$cli" "$target" --export signed_byte=3 --export unsigned_byte=3 \
        --unit report=book/src/examples/byte-arithmetic.sigmal \
        < book/src/examples/byte-exports.sigmal > "$work/$out"
    if [ -n "$prefix" ]; then cmp "$work/$out" "$work/$prefix$out"; fi
    image=$prefix$out
    set -- --edition=2021 -Copt-level=2 book/src/examples/check-byte-arithmetic.rs
    if [ "$target" = x86_64 ]; then
        rustc "$@" -C "link-arg=$work/$image" -o "$work/check-bytes"
        "$work/check-bytes"
        echo 'All 393728 byte arithmetic cases matched Rust on x86-64.'
        exit 0
    fi
    rustc "$@" --target wasm32-unknown-unknown --crate-type=cdylib -Cpanic=abort \
        -C link-arg=--allow-undefined -o "$work/check-bytes.wasm"
    cd "$work" || exit 1
    {
        wasm_module "$image"
        printf '(register "env")\n'
        wasm_module check-bytes.wasm
        printf '(assert_return (invoke "check_arithmetic") (i32.const 0))\n'
    } > arithmetic.wast
    wast2json arithmetic.wast -o arithmetic.json
    cmp "$image" arithmetic.0.wasm
    spectest-interp arithmetic.json
    echo 'All 393728 byte arithmetic cases matched Rust on Wasm.'
)

check_word_arithmetic() (
    for target in x86_64 wasm32; do
        set -- --edition=2021 -Copt-level=2 book/src/examples/check-word-arithmetic.rs
        for ty in i16 u16 i32 u32 i64 u64; do
            type_name=$(printf '%s' "$ty" | tr 'iu' 'IU')
            obj=$work/arith_$ty.$target.o
            printf '.wide (.machine.%s) (.std.low.%s) 0 1 2\n' "$type_name" "$ty" |
                "$cli" "$target-object" "arith_$ty" "U32,U32,$type_name,$type_name->$type_name" \
                --unit wide=book/src/examples/word-arithmetic.sigmal > "$obj"
            set -- "$@" -C "link-arg=$obj"
        done
        if [ "$target" = x86_64 ]; then
            rustc "$@" -o "$work/check-words"
            "$work/check-words"
        else
            rustc "$@" --target wasm32-unknown-unknown --crate-type=cdylib -Cpanic=abort \
                -o "$work/check-words.wasm"
            test "$(wasm-interp "$work/check-words.wasm" -r check_words)" = 'check_words() => i32:0'
        fi
    done
    echo 'Checked, wrapping and saturating operations matched Rust at 16, 32 and 64 bits.'
)

# The test ABI returns the converted value for part 0 and the status for part 1.
check_conversions() (
    words='U8 I8 U16 I16 U32 I32 U64 I64'
    for target in x86_64 wasm32; do
        set -- --edition=2021 -Copt-level=2 book/src/examples/check-conversions.rs
        for s in $words; do
            src=$(printf '%s' "$s" | tr 'IU' 'iu')
            for d in $words; do
                dst=$(printf '%s' "$d" | tr 'IU' 'iu')
                name=convert_${src}_$dst
                obj=$work/$name.$target.o
                case $s$d in
                    I*U*) max_width=0 ;;
                    U*I*) max_width=$((${d#?} - 1)) ;;
                    *) max_width=${d#?} ;;
                esac
                call=".std.low.convert.$src.$dst x"
                if [ "${s#?}" -le "$max_width" ]; then
                    body="^ status { True => 0; False => $call; }"
                else
                    body="^ $call {
                        Ok y => ^ status { True => 0; False => y; };
                        Err e => ^ status {
                            True => ^ e { Below => 1; Above => 2; };
                            False => 0;
                        };
                    }"
                fi
                printf '%s\n' "&{ ... } = .machine; \\ (part : U32) (x : $s) -> $d = {
                    status = eqWord part 1; $body
                }" | "$cli" "$target-object" "$name" "U32,$s->$d" > "$obj"
                set -- "$@" -C "link-arg=$obj"
            done
        done
        if [ "$target" = x86_64 ]; then
            rustc "$@" -o "$work/check-conversions"
            "$work/check-conversions"
        else
            rustc "$@" --target wasm32-unknown-unknown --crate-type=cdylib -Cpanic=abort \
                -o "$work/check-conversions.wasm"
            test "$(wasm-interp "$work/check-conversions.wasm" -r check_conversions)" = 'check_conversions() => i32:0'
        fi
        echo "All 64 word conversions matched Rust on $target."
    done
)

check_binary32() (
    examples=book/src/examples
    elf=$work/binary32.so
    wasm=$work/binary32.wasm
    build_sum() {
        "$cli" "$1" add_binary32 2 --unit "Add=$examples/add-dictionary.sigmal" \
            --unit "binary32=$examples/binary32-add.sigmal" < "$examples/binary32-add-bits.sigmal"
    }
    build_sum x86_64 > "$elf"
    build_sum wasm32 > "$wasm"
    check_scalar_images "$@"

    run_binary32_caller check_addition "$examples/check-binary32-add.rs"
    echo 'Binary32 addition matched the Rust reference on x86-64 and Wasm.'
)

check_binary32_products() (
    kernel=${1-}
    ex=book/src/examples
    elf=$work/products.so
    wasm=$work/products.wasm
    set -- --export 'product_bits=U32,U32,U32,U32->U64' \
        --unit "Add=$ex/add-dictionary.sigmal" --unit "complexArithmetic=$ex/complex-arithmetic.sigmal" \
        --unit "binary32=$ex/binary32-add.sigmal" --unit "times=$ex/binary32-multiply.sigmal"
    for target in x86_64 wasm32; do
        case $target in x86_64) image=$elf ;; wasm32) image=$wasm ;; esac
        "$cli" "$target" --export mul_binary32=2 "$@" < "$ex/complex-float32.sigmal" > "$image"
        if [ -n "$kernel" ]; then
            sh compiler/run-guest.sh "$target" --export mul_binary32=2 "$kernel" "$@" \
                < "$ex/complex-float32.sigmal" > "$work/products.guest"
            cmp "$image" "$work/products.guest"
        fi
    done
    wasm-validate "$wasm"
    run_binary32_caller check_products "$ex/check-binary32-products.rs"
    echo 'Scalar and complex binary32 products matched Rust on x86-64 and Wasm.'
)

# Link the caller against the native library, then register the Wasm image
# under the module name that rustc uses for the caller's imports.
run_binary32_caller() (
    check=$1
    set -- --edition=2021 -Copt-level=2 "$2"
    rustc "$@" -C "link-arg=$elf" -o "$work/check-binary32"
    "$work/check-binary32"
    rustc "$@" --target wasm32-unknown-unknown --crate-type=cdylib -Cpanic=abort \
        -C link-arg=--allow-undefined -o "$work/binary32-caller.wasm"
    {
        for input in "$wasm" "$work/binary32-caller.wasm"; do
            wasm_module "$input"
            if [ "$input" = "$wasm" ]; then printf '(register "env")\n'; fi
        done
        printf '(assert_return (invoke "%s") (i32.const 0))\n' "$check"
    } > "$work/binary32.wast"
    cd "$work" || exit 1
    wast2json binary32.wast -o binary32.json
    cmp "$wasm" binary32.0.wasm
    cmp binary32-caller.wasm binary32.1.wasm
    spectest-interp binary32.json
)

check_add_pair() (
    scalar_pair addPair 'U16,U8,U8->U16' book/src/examples/add-pair.sigmal "$@"
    for words in '0 0 0 0' '0 1 2 258' '65535 0 0 65535' '65535 0 1 1' '65535 255 255 65535' '32768 128 0 1'; do
        set -- $words
        actual=$(wasm-interp "$wasm" -r addPair -a "i32:$1" -a "i32:$2" -a "i32:$3")
        test "$actual" = "addPair(i32:$1, i32:$2, i32:$3) => i32:$4"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -x c - -x none "$elf" -o "$work/test-pair" <<'EOF'
#include <stdint.h>
extern uint16_t addPair(uint16_t, uint8_t, uint8_t);
int main(void) {
    uint16_t acc = addPair(0, 0, 1);
    acc = addPair(acc, 0xf2, 3);
    acc = addPair(acc, 0xf4, 0xf5);
    acc = addPair(acc, 0xf6, 0xf7);
    return acc != 0xddf2;
}
EOF
    "$work/test-pair"
)

check_sat_add_i8() (
    scalar_pair satAddI8 'I8,I8->I8' book/src/examples/saturating-add-i8.sigmal "$@"
    # WABT prints the sign-extended arguments and results as unsigned i32 words.
    for triple in '127 1 127' '4294967168 4294967295 4294967168' \
        '4294967168 127 4294967295' '4294967295 1 0' '4294967295 4294967295 4294967294'; do
        set -- $triple
        actual=$(wasm-interp "$wasm" -r satAddI8 -a "i32:$1" -a "i32:$2")
        test "$actual" = "satAddI8(i32:$1, i32:$2) => i32:$3"
    done
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -x c - -x none "$elf" -o "$work/test-sati8" <<'EOF'
#include <stdint.h>
extern int8_t satAddI8(int8_t, int8_t);
int main(void) {
    for (int a = INT8_MIN; a <= INT8_MAX; ++a)
        for (int b = INT8_MIN; b <= INT8_MAX; ++b) {
            int sum = a + b;
            int expected = sum < INT8_MIN ? INT8_MIN : sum > INT8_MAX ? INT8_MAX : sum;
            if (satAddI8(a, b) != expected) return 1;
        }
    return 0;
}
EOF
    "$work/test-sati8"
)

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

check_byte_fold_agreement() (
    {
        printf '%s\n' '&{ Bool; } = .std.core;'
        cat book/src/examples/machine-carriers.sigmal
    } > "$work/byte-carriers.sigmal"
    {
        printf '%s\n' '&{ Bool; Nat; } = .std.core;' \
            '&{ U8; U16; U32; U64; I8; I16; I32; I64; } = .carriers;'
        cat book/src/examples/machine-words.sigmal
    } > "$work/byte-words.sigmal"
    "$cli" x86_64-object agree 'U8,U8->U8' \
        --unit "carriers=$work/byte-carriers.sigmal" \
        --unit "wordModel=$work/byte-words.sigmal" \
        < book/src/examples/byte-fold-agreement.sigmal > "$work/byte-agreement.o"
    "$cc" -std=c11 -O2 -Wall -Wextra -Werror -x c - -x none \
        "$work/byte-agreement.o" -o "$work/test-byte-agreement" <<'EOF'
#include <stdint.h>
extern uint8_t agree(uint8_t, uint8_t);
int main(void) {
    for (unsigned a = 0; a < 256; ++a)
        for (unsigned b = 0; b < 256; ++b)
            if (agree((uint8_t)a, (uint8_t)b) !=
                (uint8_t)((a == b ? 1 : 0) | (a < b ? 2 : 0))) return 1;
    return 0;
}
EOF
    "$work/test-byte-agreement"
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
        "$cli" "$t-object" addPair 'U16,U8,U8->U16' < book/src/examples/add-pair.sigmal > "$work/pair.o"
        "$cli" "$t-object" satAddI8 'I8,I8->I8' < book/src/examples/saturating-add-i8.sigmal > "$work/sati8.o"
        set -- --object "sat8=$work/sat8.o" --object "pair=$work/pair.o" --object "sati8=$work/sati8.o"
        for op in widenI8 widenI16 widenI32 shiftRightI16 wrapMulI32 wrapMulI64; do
            case $op in
                widenI8) signature='I8->I32' ;;
                widenI16) signature='I16->I32' ;;
                widenI32) signature='I32->I64' ;;
                shiftRightI16) signature='I16,I16->I16' ;;
                wrapMulI32) signature='I32,I32->I32' ;;
                wrapMulI64) signature='I64,I64->I64' ;;
            esac
            printf '%s\n' ".machine.$op" | "$cli" "$t-object" "$op" "$signature" > "$work/$op.o"
            set -- "$@" --object "$op=$work/$op.o"
        done
        for op in wrapMul16 shiftLeft16 shiftRight16 widen16 low16 wrapAdd8 shiftLeft8 shiftRight8; do
            case $op in
                widen16) signature='U16->U32' ;;
                low16) signature='U32->U16' ;;
                *8) signature='U8,U8->U8' ;;
                *) signature='U16,U16->U16' ;;
            esac
            printf '%s\n' ".machine.$op" | "$cli" "$t-object" "$op" "$signature" > "$work/$op.o"
            set -- "$@" --object "$op=$work/$op.o"
        done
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
        "$cli" "$t-object" swapBits 'Bool,Bool,Float64,Float64->U64' --repeat again > "$work/swap.o" <<'EOF'
&{ Float64; U64; toBits64; } = .machine;
Bool = .std.core.Bool;
\ (R : $ { 0 }) (done : U64 -> R) (io : &{ again : Bool -> Bool -> Float64 -> Float64 -> R; })
  (more : Bool) (swap : Bool) (x : Float64) (y : Float64) -> R =
    ^ more {
        False => done (toBits64 y);
        True => ^ swap {
            True => io.again Bool.False swap y x;
            False => io.again Bool.False swap x y;
        };
    }
EOF
        "$cli" "$t" runScalars 0 --import-u32 checkScalars "$@" --object "swap=$work/swap.o" \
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
