#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run from the workspace root. --musl tests both backends with each runtime linkage.
set -eu
llvm=no
musl=no
core_musl=no
profile=debug
features=cli,llvm
coff_test=no
for flag do
    case "$flag" in
        --llvm) llvm=yes ;;
        --uefi) llvm=yes; features=cli,llvm,llvm-uefi ;;
        --musl) llvm=yes; musl=yes ;;
        --musl-core) musl=yes; core_musl=yes ;;
        --release) profile=release ;;
        *) echo 'usage: sh compiler/check.sh [--llvm | --musl | --musl-core] [--uefi] [--release]' >&2; exit 2 ;;
    esac
done
if [ "$core_musl" = yes ]; then
    if [ "$llvm" = yes ]; then
        echo '--musl-core cannot be combined with --llvm, --uefi or --musl' >&2
        exit 2
    fi
fi
set --
if [ "$profile" = release ]; then set -- --release; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd)
repo=$(pwd)
sed -n '/^simpleEscape =/,/^quoted =/p' \
    book/src/examples/program-token-seed.sigmal | sed '$d' \
    > "$work/token-escape-body"
sed -n '/^simpleEscape =/,/^simpleEscape$/p' \
    book/src/examples/selfhost-token-escape-root-source.sigmal | sed '$d' \
    > "$work/token-escape-fixture-body"
cmp "$work/token-escape-body" "$work/token-escape-fixture-body"
fixture=book/src/examples/closed-identity.sigmal
sed 's/) Unary\.Zero =$/) (Unary.Next Unary.Zero) =/' "$fixture" > "$work/invalid.sigmal"
grep -Fqx 'proof : Same Unary (identity Unary Unary.Zero) (Unary.Next Unary.Zero) =' "$work/invalid.sigmal"
write_fixture() {
    printf "static const unsigned char %s[] = {\n" "$1"
    od -A n -v -t u1 "$2" | awk '{ for (i = 1; i <= NF; i++) printf "%s,", $i; print "" }'
    printf "};\n"
}
{
    write_fixture twice_source book/src/examples/twice.sigmal
    write_fixture twice_claim book/src/examples/twice-claim.sigmal
    write_fixture twice_client book/src/examples/twice-client.sigmal
    write_fixture portable_local_brands book/src/examples/portable-local-brands.sigmal
    write_fixture access_source book/src/examples/byte-access.sigmal
    write_fixture c_abi_bump_source book/src/examples/c-abi-bump.sigmal
    write_fixture checked_byte_c_record_source book/src/examples/checked-byte-c-record.sigmal
    write_fixture c_record_argument_source book/src/examples/c-record-argument.sigmal
    write_fixture c_word_pair_swap_source book/src/examples/c-word-pair-swap.sigmal
    write_fixture c_word_pair_call_source book/src/examples/c-word-pair-call.sigmal
    write_fixture c_word_pair_mixed_source book/src/examples/c-word-pair-mixed.sigmal
    write_fixture c_one_float_after_words_source book/src/examples/c-one-float-after-words.sigmal
    write_fixture c_one_float_call_source book/src/examples/c-one-float-call.sigmal
    write_fixture c_one_float_stack_source book/src/examples/c-one-float-stack.sigmal
    write_fixture variant_expr_source book/src/examples/variant-expr.sigmal
    write_fixture variant_map_source book/src/examples/variant-map.sigmal
    write_fixture variant_choice_source book/src/examples/variant-choice-head.sigmal
    write_fixture variant_inspect_source book/src/examples/variant-inspect-child.sigmal
    write_fixture variant_scalar_source book/src/examples/variant-scalar-child.sigmal
    write_fixture variant_selected_source book/src/examples/variant-selected-answer.sigmal
    write_fixture variant_selected_result_source book/src/examples/variant-selected-result.sigmal
    write_fixture variant_cross_family_source book/src/examples/variant-cross-family.sigmal
    write_fixture variant_computed_bool_source book/src/examples/variant-computed-bool.sigmal
    write_fixture variant_wide_sum_source book/src/examples/variant-wide-sum.sigmal
    write_fixture variant_runtime_key_source book/src/examples/variant-runtime-key.sigmal
    write_fixture variant_nat_source book/src/examples/variant-nat-bump.sigmal
    write_fixture variant_score_source book/src/examples/variant-score.sigmal
    write_fixture program_reverse_source book/src/examples/program-reverse.sigmal
    write_fixture int_negate_source book/src/examples/program-int-negate.sigmal
    write_fixture int_second_source book/src/examples/program-int-second.sigmal
    write_fixture retained_source book/src/examples/program-retained.sigmal
    write_fixture program_word_source book/src/examples/program-word-argument.sigmal
    write_fixture identity_source "$fixture"
    write_fixture identity_consumer book/src/examples/imported-identity.sigmal
    write_fixture invalid_identity_source "$work/invalid.sigmal"
    write_fixture proof_package book/src/examples/closed-identity.cbor
    write_fixture proof_library book/src/examples/identity-library.cbor
    write_fixture proof_client book/src/examples/identity-client.cbor
    write_fixture expected_claim book/src/examples/identity-claim.sigmal
} > "$work/identity-fixture.h"
cc=${CC:-cc}
case $(uname -s) in
    Darwin|FreeBSD|NetBSD|OpenBSD) host_libs="-lm -lpthread" ;;
    *) host_libs="-ldl -lm -lpthread" ;;
esac
bin=${CARGO_TARGET_DIR:-target}
if [ "$musl" = yes ]; then
    target=x86_64-unknown-linux-musl
    set -- "$@" --target "$target"
    export CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER=${CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER:-$cc}
    rustc=${RUSTC:-rustc}
    unwind=${SIGMAL_MUSL_UNWIND:-$("$rustc" --print sysroot)/lib/rustlib/$target/lib/self-contained/libunwind.a}
    if [ ! -f "$unwind" ]; then
        echo "musl-compatible unwind archive not found: $unwind" >&2
        exit 1
    fi
    unwind=$(cd "$(dirname "$unwind")" && pwd)/$(basename "$unwind")
    # DECISION(2026-12-24): Link dynamic Rust tools with the target's static unwinder. Why: rustc asks for gcc_s and the CLI asks for gcc_eh, while a musl toolchain need not provide compatible shared GCC unwinding. Rejected: host GCC archives (they may require glibc).
    ln -s "$unwind" "$work/libgcc_s.so"
    ln -s "$unwind" "$work/libgcc_eh.a"
    bin=$bin/$target
fi
bin=$bin/$profile
cli=$bin/sigmalc
case $cli in /*) ;; *) cli=$repo/$cli ;; esac
lsp=$bin/sigmal-lsp
if [ "$llvm" = yes ]; then
    "$cc" -c book/src/examples/linux-entry.S -o "$work/linux-entry.o"
    write_fixture linux_entry "$work/linux-entry.o" >> "$work/identity-fixture.h"
    case $(uname -s):$(uname -m) in
        Linux:x86_64)
            "$cc" -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding \
                -fno-stack-protector -c book/src/examples/c-record-call-exe-import.c \
                -o "$work/record-call-import.o"
            write_fixture record_call_import "$work/record-call-import.o" \
                >> "$work/identity-fixture.h"
            ;;
    esac
    write_fixture greeting_source book/src/examples/greeting.sigmal >> "$work/identity-fixture.h"
    printf '%s\n' '.section .interp,"a",@progbits' '.asciz "/unwanted"' |
        "$cc" -c -x assembler - -o "$work/interp.o"
    write_fixture interpreter_request "$work/interp.o" >> "$work/identity-fixture.h"
fi
if [ "$features" = cli,llvm,llvm-uefi ]; then
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    "$tools/split-file" book/src/examples/hosted-target-inputs.txt "$work/windows-inputs"
    "$tools/llvm-dlltool" -m i386:x86-64 -d "$work/windows-inputs/kernel32.def" -l "$work/kernel32.lib"
    "${CLANG:-$tools/clang}" --target=x86_64-pc-windows-msvc -std=c11 -O2 -ffreestanding \
        -fno-stack-protector -funwind-tables -c book/src/examples/windows-exit.c \
        -o "$work/windows-exit.obj"
    {
        printf '%s\n' '#ifdef TEST_COFF'
        write_fixture windows_entry "$work/windows-exit.obj"
        write_fixture windows_import "$work/kernel32.lib"
        printf '%s\n' '#endif'
    } >> "$work/identity-fixture.h"
fi

check_c() {
    # LDFLAGS and the remaining arguments supply the host link libraries.
    expect_llvm=no
    for option do
        if [ "$option" = -DTEST_LLVM ]; then expect_llvm=yes; fi
    done
    if [ "$coff_test" = yes ]; then set -- -DTEST_COFF "$@"; fi
    "$cc" -std=c11 -Wall -Wextra -Werror -I"$work" compiler/c-api/test.c \
        "$bin/libsigmal_c_api.a" ${LDFLAGS-} "$@" $host_libs -o "$work/client"
    "$cc" -std=c11 -Wall -Wextra -Werror -Icompiler/c-api \
        compiler/tests/eval-program-caller.c "$bin/libsigmal_c_api.a" \
        ${LDFLAGS-} "$@" $host_libs -o "$work/eval-program-client"
    "$work/eval-program-client"
    rm -f "$work/record.o"
    rm -f "$work/record-wasm.o"
    rm -f "$work/record-call-wasm.o"
    rm -f "$work"/word-pair-*.o
    rm -f "$work"/one-float-*.o
    rm -f "$work/record-call-exe"
    rm -f "$work/checked-byte.o"
    rm -f "$work"/variant-*-c-api-*.o
    (
        cd "$work"
        printf '%s\n' 'unrelated host file' > sentinel
        cp sentinel sigmal.o
        cp sentinel sigmal-output
        LLD_REPRODUCE=unwanted.tar "$work/client"
        cmp sentinel sigmal.o
        cmp sentinel sigmal-output
        test ! -e unwanted.tar
        if [ "$expect_llvm" = yes ]; then test -f record.o; fi
        if [ "$expect_llvm" = yes ]; then
            test -f word-pair-export-x86.o
            test -f word-pair-import-x86.o
            test -f word-pair-mixed-x86.o
            test -f word-pair-export-wasm.o
            test -f word-pair-import-wasm.o
            test -f word-pair-mixed-wasm.o
            test -f one-float-export-x86.o
            test -f one-float-import-x86.o
            test -f one-float-stack-x86.o
            test -f one-float-export-wasm.o
            test -f one-float-import-wasm.o
            test -f one-float-stack-wasm.o
        fi
        if [ "$expect_llvm" = yes ]; then
            test -f variant-score-c-api-x86.o
            test -f variant-expr-c-api-x86.o
            test -f variant-score-c-api-wasm.o
            test -f variant-expr-c-api-wasm.o
            test -f variant-map-c-api-x86.o
            test -f variant-map-c-api-wasm.o
            test -f variant-choice-c-api-x86.o
            test -f variant-choice-c-api-wasm.o
            test -f variant-inspect-c-api-x86.o
            test -f variant-inspect-c-api-wasm.o
            test -f variant-inspect-permuted-c-api-x86.o
            test -f variant-inspect-permuted-c-api-wasm.o
            test -f variant-scalar-c-api-x86.o
            test -f variant-scalar-c-api-wasm.o
            test -f variant-selected-c-api-x86.o
            test -f variant-selected-c-api-wasm.o
            test -f variant-selected-result-c-api-x86.o
            test -f variant-selected-result-c-api-wasm.o
            test -f variant-cross-c-api-x86.o
            test -f variant-cross-c-api-wasm.o
            test -f variant-bool-c-api-x86.o
            test -f variant-bool-c-api-wasm.o
            test -f variant-nat-c-api-x86.o
            test -f variant-nat-c-api-wasm.o
            test -f variant-wide-c-api-x86.o
            test -f variant-wide-c-api-wasm.o
            test -f variant-bool-fold-c-api-x86.o
            test -f variant-bool-fold-c-api-wasm.o
        fi
        if [ -f record.o ]; then
            case $(uname -s):$(uname -m) in
                Linux:x86_64)
                    "$cli" x86_64-object foldList variant/Nil,Cons:U32+Self \
                        < "$repo/book/src/examples/variant-list-fold.sigmal" > variant-list-x86.o
                    "$cli" x86_64-object all42 variant/Nil,Cons:U64+Self::Bool \
                        < "$repo/book/src/examples/variant-list-bool.sigmal" > variant-list-bool-x86.o
                    "$cli" x86_64-object rightPath variant/Leaf:U32,Node:Self+U32+Self \
                        < "$repo/book/src/examples/variant-right-path.sigmal" > variant-right-x86.o
                    "$cli" x86_64-object choosePath variant/Leaf:U32,Fork:Self+Self+Bool \
                        < "$repo/book/src/examples/variant-choice-tail.sigmal" > variant-choice-x86.o
                    "$cli" x86_64-object chooseBool variant/Leaf:Bool,Fork:Self+Self+Bool::Bool \
                        < "$repo/book/src/examples/variant-choice-bool.sigmal" > variant-choice-bool-x86.o
                    "$cli" x86_64-object searchTree variant/Leaf:U32,Fork:Self+U32+Self::Bool/1 \
                        < "$repo/book/src/examples/variant-runtime-key.sigmal" > variant-runtime-key-x86.o
                    "$cli" x86_64-object keyedFold variant/Leaf:U32,Fork:Self+U32+Self::U32/1 \
                        < "$repo/book/src/examples/variant-keyed-fold.sigmal" > variant-keyed-fold-x86.o
                    "$cc" -std=c11 -Wall -Wextra -Werror \
                        "$repo/book/src/examples/c-api-record-caller.c" record.o \
                        -o record-client
                    ./record-client
                    "$cc" -std=c11 -Wall -Wextra -Werror \
                        "$repo/book/src/examples/c-word-pair-caller.c" \
                        word-pair-export-x86.o word-pair-import-x86.o word-pair-mixed-x86.o \
                        one-float-export-x86.o one-float-import-x86.o one-float-stack-x86.o \
                        -o word-pair-client
                    ./word-pair-client
                    "$cc" -std=c11 -Wall -Wextra -Werror \
                        "$repo/book/src/examples/checked-byte-c-record.c" checked-byte.o \
                        -o checked-byte-client
                    ./checked-byte-client
                    "$cc" -std=c11 -Wall -Wextra -Werror \
                        "$repo/compiler/tests/variant-caller.c" \
                        variant-score-c-api-x86.o variant-expr-c-api-x86.o \
                        variant-map-c-api-x86.o \
                        variant-choice-c-api-x86.o \
                        variant-inspect-c-api-x86.o \
                        variant-inspect-permuted-c-api-x86.o \
                        variant-scalar-c-api-x86.o \
                        variant-selected-c-api-x86.o \
                        variant-selected-result-c-api-x86.o \
                        variant-cross-c-api-x86.o \
                        variant-bool-c-api-x86.o \
                        variant-nat-c-api-x86.o \
                        variant-wide-c-api-x86.o variant-bool-fold-c-api-x86.o \
                        variant-list-x86.o variant-list-bool-x86.o variant-right-x86.o \
                        variant-choice-x86.o variant-choice-bool-x86.o variant-runtime-key-x86.o \
                        variant-keyed-fold-x86.o \
                        -o variant-client
                    ./variant-client
                    if [ "$expect_llvm" = yes ]; then
                        test -f record-call-exe
                        chmod +x record-call-exe
                        status=0
                        ./record-call-exe || status=$?
                        test "$status" -eq 67
                    fi
                    ;;
            esac
        fi
        if [ -f record-wasm.o ]; then
            "$cli" wasm32-object foldList variant/Nil,Cons:U32+Self \
                < "$repo/book/src/examples/variant-list-fold.sigmal" > variant-list-wasm.o
            "$cli" wasm32-object all42 variant/Nil,Cons:U64+Self::Bool \
                < "$repo/book/src/examples/variant-list-bool.sigmal" > variant-list-bool-wasm.o
            "$cli" wasm32-object rightPath variant/Leaf:U32,Node:Self+U32+Self \
                < "$repo/book/src/examples/variant-right-path.sigmal" > variant-right-wasm.o
            "$cli" wasm32-object choosePath variant/Leaf:U32,Fork:Self+Self+Bool \
                < "$repo/book/src/examples/variant-choice-tail.sigmal" > variant-choice-wasm.o
            "$cli" wasm32-object chooseBool variant/Leaf:Bool,Fork:Self+Self+Bool::Bool \
                < "$repo/book/src/examples/variant-choice-bool.sigmal" > variant-choice-bool-wasm.o
            "$cli" wasm32-object searchTree variant/Leaf:U32,Fork:Self+U32+Self::Bool/1 \
                < "$repo/book/src/examples/variant-runtime-key.sigmal" > variant-runtime-key-wasm.o
            "$cli" wasm32-object keyedFold variant/Leaf:U32,Fork:Self+U32+Self::U32/1 \
                < "$repo/book/src/examples/variant-keyed-fold.sigmal" > variant-keyed-fold-wasm.o
            llvm_tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
            wasm_ld="${LLD_PREFIX:-$(dirname "$llvm_tools")}/bin/wasm-ld"
            "${CLANG:-$llvm_tools/clang}" --target=wasm32-unknown-unknown -ffreestanding \
                -std=c11 -O2 -Dmain=check_record_export \
                -c "$repo/book/src/examples/c-api-record-caller.c" \
                -o record-caller-wasm.o
            "$wasm_ld" --no-entry --export=check_record_export record-caller-wasm.o \
                record-wasm.o -o record-client.wasm
            test "$(wasm-interp record-client.wasm -r check_record_export)" = \
                'check_record_export() => i32:0'

            "${CLANG:-$llvm_tools/clang}" --target=wasm32-unknown-unknown -ffreestanding \
                -std=c11 -O2 -c "$repo/book/src/examples/c-record-call-wasm-caller.c" \
                -o record-call-caller-wasm.o
            "$wasm_ld" --no-entry --export=check_record_call \
                record-call-caller-wasm.o record-call-wasm.o -o record-call-client.wasm
            test "$(wasm-interp record-call-client.wasm -r check_record_call)" = \
                'check_record_call() => i32:0'

            "${CLANG:-$llvm_tools/clang}" --target=wasm32-unknown-unknown -ffreestanding \
                -std=c11 -O2 -Dmain=check_word_pair \
                -c "$repo/book/src/examples/c-word-pair-caller.c" \
                -o word-pair-caller-wasm.o
            "$wasm_ld" --no-entry --export=check_word_pair word-pair-caller-wasm.o \
                word-pair-export-wasm.o word-pair-import-wasm.o word-pair-mixed-wasm.o \
                one-float-export-wasm.o one-float-import-wasm.o one-float-stack-wasm.o \
                -o word-pair-client.wasm
            test "$(wasm-interp word-pair-client.wasm -r check_word_pair)" = \
                'check_word_pair() => i32:0'

            "${CLANG:-$llvm_tools/clang}" --target=wasm32-unknown-unknown -ffreestanding \
                -std=c11 -O2 -Dmain=check_variant_export \
                -c "$repo/compiler/tests/variant-caller.c" -o variant-caller-wasm.o
            "$wasm_ld" --no-entry --export=check_variant_export variant-caller-wasm.o \
                variant-score-c-api-wasm.o variant-expr-c-api-wasm.o \
                variant-map-c-api-wasm.o variant-nat-c-api-wasm.o \
                variant-choice-c-api-wasm.o \
                variant-inspect-c-api-wasm.o \
                variant-inspect-permuted-c-api-wasm.o \
                variant-scalar-c-api-wasm.o \
                variant-selected-c-api-wasm.o \
                variant-selected-result-c-api-wasm.o \
                variant-cross-c-api-wasm.o \
                variant-bool-c-api-wasm.o \
                variant-wide-c-api-wasm.o variant-bool-fold-c-api-wasm.o \
                variant-list-wasm.o variant-list-bool-wasm.o variant-right-wasm.o \
                variant-choice-wasm.o variant-choice-bool-wasm.o variant-runtime-key-wasm.o \
                variant-keyed-fold-wasm.o \
                -o variant-client.wasm
            test "$(wasm-interp variant-client.wasm -r check_variant_export)" = \
                'check_variant_export() => i32:0'
        fi
    )
}

check_shared() (
    case $(uname -s) in Linux) ;; *) return 0 ;; esac
    case ${RUSTFLAGS-} in *+crt-static*) return 0 ;; esac
    shared_dir=$(cd "$bin" && pwd)
    test -f "$shared_dir/libsigmal_c_api.so"
    "$cc" -std=c11 -Wall -Wextra -Werror -Icompiler/c-api \
        compiler/tests/eval-program-caller.c -L"$shared_dir" -lsigmal_c_api \
        -Wl,-rpath,"$shared_dir" -o "$work/shared-client"
    LC_ALL=C readelf -dW "$work/shared-client" > "$work/shared-client-dependencies"
    grep -Fq '[libsigmal_c_api.so]' "$work/shared-client-dependencies"
    "$work/shared-client"
    LC_ALL=C readelf -dW "$shared_dir/libsigmal_c_api.so" > "$work/shared-dependencies"
    test "$(awk '/\(SONAME\)/ {print $NF}' "$work/shared-dependencies")" = '[libsigmal_c_api.so]'
    if grep -Fq TEXTREL "$work/shared-dependencies"; then
        echo 'shared C API has text relocations' >&2
        exit 1
    fi
    awk '/\(NEEDED\)/ {print $NF}' "$work/shared-dependencies" > "$work/shared-libs"
    if grep -Ev '^\[(libc\.so\.6|ld-linux-x86-64\.so\.2|ld-linux-aarch64\.so\.1|libc\.so|libc\.musl-x86_64\.so\.1)\]$' "$work/shared-libs"; then
        echo 'shared C API has an external runtime dependency beyond libc' >&2
        exit 1
    fi
    nm -D --defined-only "$shared_dir/libsigmal_c_api.so" > "$work/shared-symbols"
    if awk 'NF >= 3 {print $3}' "$work/shared-symbols" | grep -Ev '^sigmal_'; then
        echo 'shared C API exposes an internal symbol' >&2
        exit 1
    fi
    if [ "${1-}" = llvm ]; then
        "$cc" -std=c11 -Wall -Wextra -Werror -Icompiler/c-api \
            book/src/examples/compile-wasm.c -L"$shared_dir" -lsigmal_c_api \
            -Wl,-rpath,"$shared_dir" -o "$work/shared-wasm-client"
        "$work/shared-wasm-client" > "$work/shared-answer.wasm"
        test "$(wasm-interp "$work/shared-answer.wasm" -r answer)" = 'answer() => i32:42'
    fi
)

check_gnu_math() (
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    "$tools/llvm-ar" p "$bin/libsigmal_c_api.a" backend.o > "$work/backend.o"
    "$tools/llvm-nm" --format=posix "$work/backend.o" > "$work/symbols"
    set --
    for name in log logl logf128 sin cos pow sqrt feclearexcept fetestexcept; do
        if ! grep -q "^$name t " "$work/symbols"; then
            echo "expected a private definition of $name in backend.o" >&2
            exit 1
        fi
        set -- "$@" "--globalize-symbol=$name"
    done
    "$tools/llvm-objcopy" "$@" "$work/backend.o" "$work/math.o"
    "$cc" -std=c11 -O2 -fno-builtin -Wall -Wextra -Werror -static-libgcc \
        -Wl,--gc-sections compiler/tests/gnu-math.c "$work/math.o" -o "$work/math"
    "$work/math"
)

check_musl_dependencies() {
    linkage=$1
    shift
    for image do
        LC_ALL=C readelf -ldW "$image" > "$work/dependencies"
        if [ "$linkage" = static ]; then
            if grep -E 'INTERP|NEEDED' "$work/dependencies"; then
                echo "unexpected dynamic dependency in $image" >&2
                exit 1
            fi
        else
            if ! grep -q 'interpreter: .*/ld-musl-x86_64\.so\.1]' "$work/dependencies"; then
                echo "missing musl interpreter in $image" >&2
                exit 1
            fi
            libs=$(awk '/\(NEEDED\)/ {print $NF}' "$work/dependencies")
            case $libs in
                '[libc.so]'|'[libc.musl-x86_64.so.1]') ;;
                *) echo "expected only musl libc in $image, found $libs" >&2; exit 1 ;;
            esac
        fi
    done
}

check_musl() {
    linkage=$1
    shift
    check_c -DTEST_LLVM "$unwind" "$@"
    "$cc" -std=c11 -Wall -Wextra -Werror -Icompiler/c-api book/src/examples/compile-wasm.c \
        "$bin/libsigmal_c_api.a" ${LDFLAGS-} "$unwind" "$@" -o "$work/example"
    check_musl_dependencies "$linkage" "$cli" "$lsp" "$work/client" "$work/example"
    if [ "$features" = cli,llvm,llvm-uefi ]; then
        PATH=/nonexistent "$cli" x86_64-exe run 'U64->U64' --startup uefi \
            < book/src/examples/firmware-status.sigmal > "$work/efi.$linkage"
        PATH=/nonexistent "$cli" x86_64-exe run 'U64->U64' --startup uefi \
            --callback 'outputChar=U32->U64' < book/src/examples/firmware-console.sigmal \
            > "$work/console.$linkage"
    fi
    PATH=/nonexistent "$work/example" > "$work/answer.$linkage"
    test "$(wasm-interp "$work/answer.$linkage" -r answer)" = 'answer() => i32:42'
    for t in wasm32 x86_64; do
        PATH=/nonexistent "$cli" "$t" addTwo 1 < book/src/examples/add-two.sigmal > "$work/$t.$linkage"
    done
}

if [ "$musl" = yes ] && [ "$core_musl" != yes ]; then
    (
        export RUSTFLAGS="${RUSTFLAGS-} -Ctarget-feature=-crt-static -Lnative=$work"
        cargo build "$@" --locked --offline --workspace --features "$features"
        sh compiler/tests/cli.sh "$cli"
        if [ "$features" = cli,llvm,llvm-uefi ]; then coff_test=yes; fi
        check_musl dynamic -static-libgcc
        check_shared llvm
    )
fi
if [ "$core_musl" = yes ]; then
    (
        export CARGO_TARGET_DIR="$work/dynamic"
        export RUSTFLAGS="${RUSTFLAGS-} -Ctarget-feature=-crt-static -Lnative=$work"
        cargo build "$@" --locked --offline --workspace --features cli
        dynamic=$CARGO_TARGET_DIR/$target/$profile
        check_musl_dependencies dynamic "$dynamic/sigmalc" "$dynamic/sigmal-lsp"
        sh compiler/tests/cli.sh "$dynamic/sigmalc"
        cargo test "$@" --locked --offline -p sigmal-lsp
        "$rustc" --target "$target" \
            -C "linker=$CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER" \
            -C target-feature=-crt-static -C opt-level=3 -C lto=fat \
            -C codegen-units=1 -L "native=$work" \
            -o "$work/unwind-probe" - <<'RS'
#[link(name = "gcc_eh", kind = "static", modifiers = "+whole-archive")]
unsafe extern "C" {}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    assert!(std::panic::catch_unwind(|| panic!("probe")).is_err());
}
RS
        check_musl_dependencies dynamic "$work/unwind-probe"
        "$work/unwind-probe"
        bin=$dynamic
        check_c "$unwind" -static-libgcc
        check_shared
        check_musl_dependencies dynamic "$work/client"
    )
fi
if [ "$musl" = yes ]; then
    export RUSTFLAGS="${RUSTFLAGS-} -Ctarget-feature=+crt-static"
fi
cargo test "$@" --locked --offline --workspace --features cli
cargo build "$@" --locked --offline --workspace --features cli
sh compiler/tests/cli.sh "$cli"
if "$cli" eval book/src/examples/program-unit-resolve-duplicate-external.sigmal \
    --check-steps 10000000 --check-nodes 1000000 \
    --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
    --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
    --unit itemParse=book/src/examples/program-item-parse.sigmal \
    < /dev/null > "$work/duplicate-external.out" \
    2> "$work/duplicate-external.err"; then
    echo 'duplicate resolver external key was accepted' >&2
    exit 1
else
    test "$?" -eq 4
fi
test ! -s "$work/duplicate-external.out"
printf '\006' > "$work/duplicate-external.expected"
cmp "$work/duplicate-external.expected" "$work/duplicate-external.err"
if [ "$musl" = yes ]; then
    check_c "$unwind" -static -Wl,--no-dynamic-linker
    if [ "$core_musl" = yes ]; then
        check_musl_dependencies static "$cli" "$lsp" "$work/client"
        echo 'Static and dynamic Rust and C musl dependency checks passed.'
    fi
else
    check_c
    check_shared
fi
if [ "$llvm" != yes ]; then
    exit 0
fi

cargo test "$@" --locked --offline --workspace --features "$features"
cargo build "$@" --locked --offline --workspace --features "$features"
if [ "$features" = cli,llvm,llvm-uefi ]; then coff_test=yes; fi
if [ "$musl" = yes ]; then
    check_musl static -static -Wl,--no-dynamic-linker
    for t in wasm32 x86_64 answer; do
        cmp "$work/$t.static" "$work/$t.dynamic"
    done
    if [ "$features" = cli,llvm,llvm-uefi ]; then
        cmp "$work/efi.static" "$work/efi.dynamic"
        cmp "$work/console.static" "$work/console.dynamic"
    fi
    echo 'Static and dynamic musl dependency and output checks passed.'
else
    LC_ALL=C readelf -dW "$cli" > "$work/dependencies"
    if grep -Fq '[libc.so.6]' "$work/dependencies"; then
        host_libs="-ldl -lpthread"
        check_gnu_math
    fi
    check_c -DTEST_LLVM -static-libgcc
    check_shared llvm
    for image in "$cli" "$lsp" "$work/client"; do
        LC_ALL=C readelf -dW "$image" > "$work/dependencies"
        awk '/\(NEEDED\)/ {print $NF}' "$work/dependencies" > "$work/libs"
        if grep -Ev '^\[(libc\.so\.6|ld-linux-x86-64\.so\.2|libc\.musl-x86_64\.so\.1)\]$' "$work/libs"; then
            echo "unbundled backend dependency in $image" >&2
            exit 1
        fi
    done
fi
if [ "$musl" = yes ]; then
    # Host Rust fixtures must not search the musl C libraries.
    unset LIBRARY_PATH
fi
if [ "$features" = cli,llvm,llvm-uefi ]; then
    # Use the same entry and console adapter on the host. Expose the internal
    # callback here so the test can also pass arbitrary character codes.
    tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
    "$cli" ir run 'U64->U64' --callback 'outputChar=U32->U64' \
        < book/src/examples/firmware-console.sigmal > "$work/console.ll"
    cat compiler/native/uefi-console.ll >> "$work/console.ll"
    cat >> "$work/console.ll" <<'IR'
define i64 @probe(ptr %table, i32 %code) {
  %result = call i64 @outputChar(ptr %table, i32 %code)
  ret i64 %result
}
IR
    "$tools/llc" -filetype=obj -relocation-model=pic -mtriple=x86_64-unknown-linux-gnu \
        "$work/console.ll" -o "$work/console.o"
    "$cc" -std=c11 -Wall -Wextra -Werror compiler/tests/uefi-console.c \
        "$work/console.o" -o "$work/console"
    "$work/console"
    echo 'EFI console preserved the character and status and stopped after the first warning or error.'
fi
sh compiler/tests/executable.sh "$cli" "$work"
sh compiler/tests/relink.sh "$cli" wasm32
sh compiler/tests/relink.sh "$cli" x86_64
sh book/src/examples/check-checksum.sh --compiler "$cli"
. ./compiler/tests/option.sh
option_objects
check_option
. ./compiler/tests/ports.sh
port_objects
check_ports
check_word_steps
. ./compiler/tests/machine.sh
check_machine
check_machine_order
check_byte_successor
check_word_nat
check_variant_nested_selection
check_variant_bool_answer
check_variant_win64_abi
check_runtime_nat_win64_abi
check_runtime_nat
sh compiler/tests/list-output.sh "$cli" "$work"
"$cli" wasm32-object retained retained \
    < book/src/examples/program-retained.sigmal > "$work/retained-wasm.o"
"$cli" wasm32-object retainedInitial retained \
    < book/src/examples/program-retained-initial.sigmal > "$work/retained-initial-wasm.o"
"$cli" wasm32-object retainedShared retained \
    < book/src/examples/program-retained-shared.sigmal > "$work/retained-shared-wasm.o"
"$cli" wasm32-object retainedClosure retained \
    < book/src/examples/program-retained-closure.sigmal > "$work/retained-closure-wasm.o"
"${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
    -std=c11 -Wall -Wextra -Werror -c compiler/tests/program-retained-caller.c \
    -o "$work/retained-caller-wasm.o"
"$cli" wasm32 --link-objects check_retained \
    --object "caller=$work/retained-caller-wasm.o" \
    --object "retained=$work/retained-wasm.o" \
    --object "retainedInitial=$work/retained-initial-wasm.o" \
    --object "retainedShared=$work/retained-shared-wasm.o" \
    --object "retainedClosure=$work/retained-closure-wasm.o" > "$work/retained.wasm"
test "$(wasm-interp "$work/retained.wasm" -r check_retained)" = \
    'check_retained() => i32:0'
"$cli" wasm32-object freeRetained retained --unit free=book/src/examples/free.sigmal \
    < book/src/examples/program-free-retained.sigmal > "$work/free-retained-wasm.o"
"${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
    -std=c11 -Wall -Wextra -Werror -c compiler/tests/program-free-retained-caller.c \
    -o "$work/free-retained-caller-wasm.o"
"$cli" wasm32 --link-objects check_free_retained \
    --object "caller=$work/free-retained-caller-wasm.o" \
    --object "freeRetained=$work/free-retained-wasm.o" > "$work/free-retained.wasm"
test "$(wasm-interp "$work/free-retained.wasm" -r check_free_retained)" = \
    'check_free_retained() => i32:0'
"$cli" wasm32-object reverseBytes program \
    < book/src/examples/program-reverse.sigmal > "$work/reverse-program-wasm.o"
"$cli" wasm32-object lengthBytes program \
    < book/src/examples/program-list-length.sigmal > "$work/list-length-program-wasm.o"
"$cli" wasm32-object wordNat program/1 \
    < book/src/examples/program-word-nat-result.sigmal > "$work/word-nat-result-wasm.o"
"$cli" wasm32-object listWideNat program \
    < book/src/examples/program-list-wide-nat.sigmal > "$work/list-wide-nat-wasm.o"
"$cli" wasm32-object countOrError program \
    < book/src/examples/program-fallible-count.sigmal > "$work/fallible-count-wasm.o"
"$cli" wasm32-object addKey program/1 \
    < book/src/examples/program-word-argument.sigmal > "$work/word-program-wasm.o"
"$cli" wasm32-object order program/2 \
    < book/src/examples/program-two-words.sigmal > "$work/two-word-program-wasm.o"
"$cli" wasm32-object escapeProgram program \
    < book/src/examples/list-byte-escape.sigmal > "$work/escape-program-wasm.o"
"$cli" wasm32-object tidyProgram program \
    < book/src/examples/list-byte-tidy.sigmal > "$work/tidy-program-wasm.o"
"$cli" wasm32-object chooseOperand program \
    < book/src/examples/program-scalar-choice.sigmal > "$work/choice-program-wasm.o"
"$cli" wasm32-object optionChoice program \
    < book/src/examples/program-option-choice.sigmal > "$work/option-program-wasm.o"
"$cli" wasm32-object filterZeros program \
    < book/src/examples/program-option-filter.sigmal > "$work/filter-program-wasm.o"
"$cli" wasm32-object variantScalar program \
    < book/src/examples/program-scalar-variant.sigmal > "$work/scalar-variant-program-wasm.o"
"$cli" wasm32-object floatProgram program \
    < book/src/examples/program-float-literals.sigmal > "$work/float-program-wasm.o"
"$cli" wasm32-object variantFields program \
    < book/src/examples/program-variant-fields.sigmal > "$work/fields-program-wasm.o"
"$cli" wasm32-object treeProgram program \
    < book/src/examples/program-tree.sigmal > "$work/tree-program-wasm.o"
"$cli" wasm32-object functionChild program \
    < book/src/examples/program-function-child.sigmal > "$work/function-child-program-wasm.o"
"$cli" wasm32-object recordFunctionChild program \
    < book/src/examples/program-record-function-child.sigmal > "$work/record-function-child-program-wasm.o"
"$cli" wasm32-object directRecordChild program \
    < book/src/examples/program-record-direct-child.sigmal > "$work/record-direct-child-program-wasm.o"
"$cli" wasm32-object groupedRecordChild program \
    < book/src/examples/program-record-grouped-children.sigmal > "$work/record-grouped-children-program-wasm.o"
"$cli" wasm32-object groupedFunctionChild program \
    < book/src/examples/program-record-grouped-function.sigmal > "$work/record-grouped-function-program-wasm.o"
"$cli" wasm32-object freeReverse program --unit free=book/src/examples/free.sigmal \
    < book/src/examples/program-free-reverse.sigmal > "$work/free-reverse-program-wasm.o"
"$cli" wasm32-object freeBound program --unit free=book/src/examples/free.sigmal \
    < book/src/examples/program-free-bind.sigmal > "$work/free-bind-program-wasm.o"
"$cli" wasm32-object freeReplay program --unit free=book/src/examples/free.sigmal \
    < book/src/examples/program-free-external-replay.sigmal > "$work/free-replay-program-wasm.o"
"$cli" wasm32-object decreaseProgram program \
    < book/src/examples/program-decrease.sigmal > "$work/decrease-program-wasm.o"
"$cli" wasm32-object byteLabel program \
    < book/src/examples/program-byte-string-value.sigmal > "$work/byte-value-program-wasm.o"
"$cli" wasm32-object traceBounds program \
    < book/src/examples/program-byte-string-bound.sigmal > "$work/byte-bound-program-wasm.o"
"$cli" wasm32-object checkedFilter program \
    < book/src/examples/program-result.sigmal > "$work/result-program-wasm.o"
"$cli" wasm32-object errorTwice program \
    < book/src/examples/program-result-error.sigmal > "$work/result-error-program-wasm.o"
"$cli" wasm32-object leftmostProgram program \
    < book/src/examples/program-tree-shared.sigmal > "$work/tree-shared-program-wasm.o"
"$cli" wasm32-object rightmostProgram program \
    < book/src/examples/program-tree-right.sigmal > "$work/tree-right-program-wasm.o"
"$cli" wasm32-object recordChoice program \
    < book/src/examples/program-record-choice.sigmal > "$work/record-choice-program-wasm.o"
"$cli" wasm32-object partialFamily program \
    < book/src/examples/program-type-constructor.sigmal > "$work/type-constructor-program-wasm.o"
"$cli" wasm32-object shareScalar program \
    < book/src/examples/program-share-scalar.sigmal > "$work/share-scalar-program-wasm.o"
"$cli" wasm32-object filterMade program \
    < book/src/examples/program-constructor-value.sigmal > "$work/constructor-program-wasm.o"
"$cli" wasm32-object dynamicKey program \
    < book/src/examples/program-constructor-computed-key.sigmal > "$work/constructor-key-program-wasm.o"
"$cli" wasm32-object branchShare program \
    < book/src/examples/program-share-branch.sigmal > "$work/share-branch-program-wasm.o"
"$cli" wasm32-object stopAtZero program \
    < book/src/examples/program-stop-at-zero.sigmal > "$work/stop-at-zero-program-wasm.o"
"$cli" wasm32-object stopSpecialized program \
    < book/src/examples/program-stop-specialized.sigmal > "$work/stop-specialized-program-wasm.o"
"$cli" wasm32-object scalarShare program \
    < book/src/examples/program-share-scalar-branch.sigmal > "$work/share-scalar-branch-program-wasm.o"
"$cli" wasm32-object olderShare program \
    < book/src/examples/program-share-older-env.sigmal > "$work/share-older-env-program-wasm.o"
"$cli" wasm32-object natLength program \
    < book/src/examples/program-nat-length.sigmal > "$work/nat-length-program-wasm.o"
"$cli" wasm32-object closedNaturals program \
    < book/src/examples/program-nat-closed.sigmal > "$work/nat-closed-program-wasm.o"
"$cli" wasm32-object wideNat program \
    < book/src/examples/program-nat-wide.sigmal > "$work/nat-wide-program-wasm.o"
"$cli" wasm32-object stateFold program \
    < book/src/examples/list-byte-state-fold.sigmal > "$work/state-fold-program-wasm.o"
"$cli" wasm32-object lookalike program \
    < book/src/examples/program-word-nat-lookalike.sigmal > "$work/word-nat-lookalike-wasm.o"
"$cli" wasm32-object vecFirst program \
    < book/src/examples/program-vec-first.sigmal > "$work/vec-first-program-wasm.o"
"$cli" wasm32-object vecRoundTrip program \
    < book/src/examples/program-vec-roundtrip.sigmal > "$work/vec-roundtrip-program-wasm.o"
"$cli" wasm32-object vecNonempty program \
    < book/src/examples/program-vec-nonempty.sigmal > "$work/vec-nonempty-program-wasm.o"
cmp "$work/reverse-program-c-api-wasm.o" "$work/reverse-program-wasm.o"
"$cli" wasm32 --link-objects reverseBytes \
    --object "reverseBytes=$work/reverse-program-wasm.o" > "$work/reverse-program.wasm"
wasm-validate "$work/reverse-program.wasm"
"$cli" wasm32 reverseBytes program \
    < book/src/examples/program-reverse.sigmal > "$work/reverse-program-direct.wasm"
cmp "$work/reverse-program.wasm" "$work/reverse-program-direct.wasm"
"$cli" wasm32 --link-objects escapeProgram \
    --object "escapeProgram=$work/escape-program-wasm.o" > "$work/escape-program.wasm"
wasm-validate "$work/escape-program.wasm"
"$cli" wasm32 --link-objects tidyProgram \
    --object "tidyProgram=$work/tidy-program-wasm.o" > "$work/tidy-program.wasm"
wasm-validate "$work/tidy-program.wasm"
"${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
    -std=c11 -Wall -Wextra -Werror -c compiler/tests/nat-program-caller.c \
    -o "$work/nat-program-caller-wasm.o"
"$cli" wasm32-object parity 'Nat->Nat@program' \
    < book/src/examples/program-nat-parity.sigmal > "$work/nat-parity-wasm.o"
"$cli" wasm32-object nextNat 'Nat->Nat@program' \
    < book/src/examples/runtime-nat-plus1.sigmal > "$work/nat-next-wasm.o"
"$cli" wasm32-object previousNat 'Nat->Nat@program' \
    < book/src/examples/runtime-nat-pred.sigmal > "$work/nat-previous-wasm.o"
"$cli" wasm32-object add2048 'Nat->Nat@program' \
    < book/src/examples/program-nat-add-2048.sigmal > "$work/nat-add-2048-wasm.o"
"$cli" wasm32-object powerTwo 'Nat->Nat@program' \
    < book/src/examples/program-nat-power-two.sigmal > "$work/nat-power-two-wasm.o"
"$cli" wasm32-object wideSum 'Nat->Nat@program' \
    < book/src/examples/program-nat-wide-sum.sigmal > "$work/nat-wide-sum-wasm.o"
"$cli" wasm32-object twiceStride 'Nat->Nat@program' \
    < book/src/examples/program-nat-stride-two.sigmal > "$work/nat-stride-two-wasm.o"
"$cli" wasm32-object stride257 'Nat->Nat@program' \
    < book/src/examples/runtime-nat-stride257.sigmal > "$work/nat-stride257-wasm.o"
"$cli" wasm32-object carried257 'Nat->Nat@program' \
    < book/src/examples/program-nat-carried-stride-257.sigmal > "$work/nat-carried257-wasm.o"
"$cli" wasm32-object carriedRepeat 'Nat->Nat@program' \
    < book/src/examples/program-nat-carried-repeat.sigmal > "$work/nat-carried-repeat-wasm.o"
"$cli" wasm32-object powerFirst 'Nat->Nat@program' \
    < book/src/examples/program-nat-applied-add.sigmal > "$work/nat-applied-add-wasm.o"
"$cli" wasm32-object partialAdd 'Nat->Nat@program' \
    < book/src/examples/program-nat-partial-add.sigmal > "$work/nat-partial-add-wasm.o"
"$cli" wasm32-object skewAdd 'Nat->Nat@program' \
    < book/src/examples/program-nat-changing-argument.sigmal > "$work/nat-changing-argument-wasm.o"
"$cli" wasm32-object weightedPair 'Nat,Nat->Nat@program' \
    < book/src/examples/program-nat-pair.sigmal > "$work/nat-pair-wasm.o"
"$cli" wasm32-object negate 'Int->Int@program' \
    < book/src/examples/program-int-negate.sigmal > "$work/int-negate-wasm.o"
"$cli" wasm32-object subtract 'Int,Int->Int@program' \
    --unit integers=book/src/examples/signed-arithmetic.sigmal \
    < book/src/examples/program-int-sub.sigmal > "$work/int-sub-wasm.o"
"$cli" wasm32 --link-objects check_nat_program \
    --object "caller=$work/nat-program-caller-wasm.o" \
    --object "parity=$work/nat-parity-wasm.o" \
    --object "nextNat=$work/nat-next-wasm.o" \
    --object "previousNat=$work/nat-previous-wasm.o" \
    --object "add2048=$work/nat-add-2048-wasm.o" \
    --object "powerTwo=$work/nat-power-two-wasm.o" \
    --object "wideSum=$work/nat-wide-sum-wasm.o" \
    --object "twiceStride=$work/nat-stride-two-wasm.o" \
    --object "stride257=$work/nat-stride257-wasm.o" \
    --object "carried257=$work/nat-carried257-wasm.o" \
    --object "carriedRepeat=$work/nat-carried-repeat-wasm.o" \
    --object "powerFirst=$work/nat-applied-add-wasm.o" \
    --object "partialAdd=$work/nat-partial-add-wasm.o" \
    --object "skewAdd=$work/nat-changing-argument-wasm.o" \
    --object "weightedPair=$work/nat-pair-wasm.o" \
    --object "negate=$work/int-negate-wasm.o" \
    --object "subtract=$work/int-sub-wasm.o" > "$work/nat-program-caller.wasm"
test "$(wasm-interp "$work/nat-program-caller.wasm" -r check_nat_program)" = \
    'check_nat_program() => i32:0'
"${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
    -std=c11 -Wall -Wextra -Werror -c compiler/tests/program-wasm-caller.c \
    -o "$work/program-wasm-caller.o"
"$cli" wasm32 --link-objects check_programs \
    --object "caller=$work/program-wasm-caller.o" \
    --object "lengthBytes=$work/list-length-program-wasm.o" \
    --object "wordNat=$work/word-nat-result-wasm.o" \
    --object "listWideNat=$work/list-wide-nat-wasm.o" \
    --object "countOrError=$work/fallible-count-wasm.o" \
    --object "addKey=$work/word-program-wasm.o" \
    --object "order=$work/two-word-program-wasm.o" \
    --object "tidyProgram=$work/tidy-program-wasm.o" \
    --object "chooseOperand=$work/choice-program-wasm.o" \
    --object "optionChoice=$work/option-program-wasm.o" \
    --object "filterZeros=$work/filter-program-wasm.o" \
    --object "variantScalar=$work/scalar-variant-program-wasm.o" \
    --object "floatProgram=$work/float-program-wasm.o" \
    --object "variantFields=$work/fields-program-wasm.o" \
    --object "treeProgram=$work/tree-program-wasm.o" \
    --object "functionChild=$work/function-child-program-wasm.o" \
    --object "recordFunctionChild=$work/record-function-child-program-wasm.o" \
    --object "directRecordChild=$work/record-direct-child-program-wasm.o" \
    --object "groupedRecordChild=$work/record-grouped-children-program-wasm.o" \
    --object "groupedFunctionChild=$work/record-grouped-function-program-wasm.o" \
    --object "freeReverse=$work/free-reverse-program-wasm.o" \
    --object "freeBound=$work/free-bind-program-wasm.o" \
    --object "freeReplay=$work/free-replay-program-wasm.o" \
    --object "decreaseProgram=$work/decrease-program-wasm.o" \
    --object "byteLabel=$work/byte-value-program-wasm.o" \
    --object "traceBounds=$work/byte-bound-program-wasm.o" \
    --object "checkedFilter=$work/result-program-wasm.o" \
    --object "errorTwice=$work/result-error-program-wasm.o" \
    --object "leftmostProgram=$work/tree-shared-program-wasm.o" \
    --object "rightmostProgram=$work/tree-right-program-wasm.o" \
    --object "recordChoice=$work/record-choice-program-wasm.o" \
    --object "partialFamily=$work/type-constructor-program-wasm.o" \
    --object "shareScalar=$work/share-scalar-program-wasm.o" \
    --object "filterMade=$work/constructor-program-wasm.o" \
    --object "dynamicKey=$work/constructor-key-program-wasm.o" \
    --object "branchShare=$work/share-branch-program-wasm.o" \
    --object "stopAtZero=$work/stop-at-zero-program-wasm.o" \
    --object "stopSpecialized=$work/stop-specialized-program-wasm.o" \
    --object "scalarShare=$work/share-scalar-branch-program-wasm.o" \
    --object "olderShare=$work/share-older-env-program-wasm.o" \
    --object "natLength=$work/nat-length-program-wasm.o" \
    --object "closedNaturals=$work/nat-closed-program-wasm.o" \
    --object "wideNat=$work/nat-wide-program-wasm.o" \
    --object "stateFold=$work/state-fold-program-wasm.o" \
    --object "lookalike=$work/word-nat-lookalike-wasm.o" \
    --object "vecFirst=$work/vec-first-program-wasm.o" \
    --object "vecRoundTrip=$work/vec-roundtrip-program-wasm.o" \
    --object "vecNonempty=$work/vec-nonempty-program-wasm.o" > "$work/program-caller.wasm"
test "$(wasm-interp "$work/program-caller.wasm" -r check_programs)" = \
    'check_programs() => i32:0'
"$cli" wasm32-object program 1 < book/src/examples/add-two.sigmal > "$work/program-name.o"
"$cli" wasm32 --link-objects program \
    --object "entry=$work/program-name.o" > "$work/program-name.wasm"
test "$(wasm-interp "$work/program-name.wasm" -r program -a i32:3)" = \
    'program(i32:3) => i32:5'
test "$(wasm-interp "$work/reverse-program.wasm" -r reverseBytes \
    -a i32:0 -a i32:0 -a i32:0 -a i32:0 -a i32:512 -a i32:1024 -a i32:512)" = \
    'reverseBytes(i32:0, i32:0, i32:0, i32:0, i32:512, i32:1024, i32:512) => i32:0'
test "$(wasm-interp "$work/escape-program.wasm" -r escapeProgram \
    -a i32:0 -a i32:0 -a i32:0 -a i32:0 -a i32:512 -a i32:1024 -a i32:512)" = \
    'escapeProgram(i32:0, i32:0, i32:0, i32:0, i32:512, i32:1024, i32:512) => i32:0'
test "$(wasm-interp "$work/escape-program.wasm" -r escapeProgram \
    -a i32:0 -a i32:1 -a i32:0 -a i32:1 -a i32:512 -a i32:1024 -a i32:512)" = \
    'escapeProgram(i32:0, i32:1, i32:0, i32:1, i32:512, i32:1024, i32:512) => i32:3'
test "$(wasm-interp "$work/escape-program.wasm" -r escapeProgram \
    -a i32:0 -a i32:1 -a i32:0 -a i32:2 -a i32:512 -a i32:1024 -a i32:512)" = \
    'escapeProgram(i32:0, i32:1, i32:0, i32:2, i32:512, i32:1024, i32:512) => i32:0'
test "$(wasm-interp "$work/tidy-program.wasm" -r tidyProgram \
    -a i32:0 -a i32:1 -a i32:0 -a i32:1 -a i32:512 -a i32:1024 -a i32:512)" = \
    'tidyProgram(i32:0, i32:1, i32:0, i32:1, i32:512, i32:1024, i32:512) => i32:3'
case $(uname -s):$(uname -m) in
    Linux:x86_64)
        "$cli" x86_64-object reverseBytes program \
            < book/src/examples/program-reverse.sigmal > "$work/reverse-program.o"
        "$cli" x86_64-object lengthBytes program \
            < book/src/examples/program-list-length.sigmal > "$work/list-length-program.o"
        "$cli" x86_64-object wordNat program/1 \
            < book/src/examples/program-word-nat-result.sigmal > "$work/word-nat-result.o"
        "$cli" x86_64-object listWideNat program \
            < book/src/examples/program-list-wide-nat.sigmal > "$work/list-wide-nat.o"
        "$cli" x86_64-object countOrError program \
            < book/src/examples/program-fallible-count.sigmal > "$work/fallible-count.o"
        "$cli" x86_64-object addKey program/1 \
            < book/src/examples/program-word-argument.sigmal > "$work/word-program.o"
        "$cli" x86_64-object order program/2 \
            < book/src/examples/program-two-words.sigmal > "$work/two-word-program.o"
        cmp "$work/reverse-program-c-api-x86.o" "$work/reverse-program.o"
        "$cli" x86_64-object firstByte program \
            < book/src/examples/program-first-byte.sigmal > "$work/first-byte-program.o"
        "$cli" x86_64-object copyBytes program \
            < book/src/examples/program-copy.sigmal > "$work/copy-program.o"
        "$cli" x86_64-object escapeProgram program \
            < book/src/examples/list-byte-escape.sigmal > "$work/escape-program.o"
        "$cli" x86_64-object tidyProgram program \
            < book/src/examples/list-byte-tidy.sigmal > "$work/tidy-program.o"
        "$cli" x86_64-object chooseOperand program \
            < book/src/examples/program-scalar-choice.sigmal > "$work/choice-program.o"
        "$cli" x86_64-object optionChoice program \
            < book/src/examples/program-option-choice.sigmal > "$work/option-program.o"
        "$cli" x86_64-object filterZeros program \
            < book/src/examples/program-option-filter.sigmal > "$work/filter-program.o"
        "$cli" x86_64-object variantScalar program \
            < book/src/examples/program-scalar-variant.sigmal > "$work/scalar-variant-program.o"
        "$cli" x86_64-object floatProgram program \
            < book/src/examples/program-float-literals.sigmal > "$work/float-program.o"
        "$cli" x86_64-object variantFields program \
            < book/src/examples/program-variant-fields.sigmal > "$work/fields-program.o"
        "$cli" x86_64-object treeProgram program \
            < book/src/examples/program-tree.sigmal > "$work/tree-program.o"
        "$cli" x86_64-object functionChild program \
            < book/src/examples/program-function-child.sigmal > "$work/function-child-program.o"
        "$cli" x86_64-object recordFunctionChild program \
            < book/src/examples/program-record-function-child.sigmal > "$work/record-function-child-program.o"
        "$cli" x86_64-object directRecordChild program \
            < book/src/examples/program-record-direct-child.sigmal > "$work/record-direct-child-program.o"
        "$cli" x86_64-object groupedRecordChild program \
            < book/src/examples/program-record-grouped-children.sigmal > "$work/record-grouped-children-program.o"
        "$cli" x86_64-object groupedFunctionChild program \
            < book/src/examples/program-record-grouped-function.sigmal > "$work/record-grouped-function-program.o"
        "$cli" x86_64-object freeReverse program --unit free=book/src/examples/free.sigmal \
            < book/src/examples/program-free-reverse.sigmal > "$work/free-reverse-program.o"
        "$cli" x86_64-object freeBound program --unit free=book/src/examples/free.sigmal \
            < book/src/examples/program-free-bind.sigmal > "$work/free-bind-program.o"
        "$cli" x86_64-object freeReplay program --unit free=book/src/examples/free.sigmal \
            < book/src/examples/program-free-external-replay.sigmal > "$work/free-replay-program.o"
        "$cli" x86_64-object decreaseProgram program \
            < book/src/examples/program-decrease.sigmal > "$work/decrease-program.o"
        "$cli" x86_64-object byteLabel program \
            < book/src/examples/program-byte-string-value.sigmal > "$work/byte-value-program.o"
        "$cli" x86_64-object traceBounds program \
            < book/src/examples/program-byte-string-bound.sigmal > "$work/byte-bound-program.o"
        "$cli" x86_64-object checkedFilter program \
            < book/src/examples/program-result.sigmal > "$work/result-program.o"
        "$cli" x86_64-object errorTwice program \
            < book/src/examples/program-result-error.sigmal > "$work/result-error-program.o"
        "$cli" x86_64-object leftmostProgram program \
            < book/src/examples/program-tree-shared.sigmal > "$work/tree-shared-program.o"
        "$cli" x86_64-object rightmostProgram program \
            < book/src/examples/program-tree-right.sigmal > "$work/tree-right-program.o"
        "$cli" x86_64-object recordChoice program \
            < book/src/examples/program-record-choice.sigmal > "$work/record-choice-program.o"
        "$cli" x86_64-object partialFamily program \
            < book/src/examples/program-type-constructor.sigmal > "$work/type-constructor-program.o"
        "$cli" x86_64-object shareScalar program \
            < book/src/examples/program-share-scalar.sigmal > "$work/share-scalar-program.o"
        "$cli" x86_64-object filterMade program \
            < book/src/examples/program-constructor-value.sigmal > "$work/constructor-program.o"
        "$cli" x86_64-object dynamicKey program \
            < book/src/examples/program-constructor-computed-key.sigmal > "$work/constructor-key-program.o"
        "$cli" x86_64-object branchShare program \
            < book/src/examples/program-share-branch.sigmal > "$work/share-branch-program.o"
        "$cli" x86_64-object stopAtZero program \
            < book/src/examples/program-stop-at-zero.sigmal > "$work/stop-at-zero-program.o"
        "$cli" x86_64-object stopSpecialized program \
            < book/src/examples/program-stop-specialized.sigmal > "$work/stop-specialized-program.o"
        "$cli" x86_64-object nestedStop program \
            < book/src/examples/program-stop-nested.sigmal > "$work/stop-nested-program.o"
        "$cli" x86_64-object sumStop program \
            < book/src/examples/program-stop-nested-scalar.sigmal > "$work/stop-nested-scalar-program.o"
        "$cli" x86_64-object scalarShare program \
            < book/src/examples/program-share-scalar-branch.sigmal > "$work/share-scalar-branch-program.o"
        "$cli" x86_64-object olderShare program \
            < book/src/examples/program-share-older-env.sigmal > "$work/share-older-env-program.o"
        "$cli" x86_64-object natLength program \
            < book/src/examples/program-nat-length.sigmal > "$work/nat-length-program.o"
        "$cli" x86_64-object closedNaturals program \
            < book/src/examples/program-nat-closed.sigmal > "$work/nat-closed-program.o"
        "$cli" x86_64-object wideNat program \
            < book/src/examples/program-nat-wide.sigmal > "$work/nat-wide-program.o"
        "$cli" x86_64-object stateFold program \
            < book/src/examples/list-byte-state-fold.sigmal > "$work/state-fold-program.o"
        "$cli" x86_64-object lookalike program \
            < book/src/examples/program-word-nat-lookalike.sigmal > "$work/word-nat-lookalike.o"
        "$cli" x86_64-object vecFirst program \
            < book/src/examples/program-vec-first.sigmal > "$work/vec-first-program.o"
        "$cli" x86_64-object vecRoundTrip program \
            < book/src/examples/program-vec-roundtrip.sigmal > "$work/vec-roundtrip-program.o"
        "$cli" x86_64-object vecNonempty program \
            < book/src/examples/program-vec-nonempty.sigmal > "$work/vec-nonempty-program.o"
        "$cli" x86_64-object parity 'Nat->Nat@program' \
            < book/src/examples/program-nat-parity.sigmal > "$work/nat-parity.o"
        "$cli" x86_64-object nextNat 'Nat->Nat@program' \
            < book/src/examples/runtime-nat-plus1.sigmal > "$work/nat-next.o"
        "$cli" x86_64-object previousNat 'Nat->Nat@program' \
            < book/src/examples/runtime-nat-pred.sigmal > "$work/nat-previous.o"
        "$cli" x86_64-object add2048 'Nat->Nat@program' \
            < book/src/examples/program-nat-add-2048.sigmal > "$work/nat-add-2048.o"
        "$cli" x86_64-object powerTwo 'Nat->Nat@program' \
            < book/src/examples/program-nat-power-two.sigmal > "$work/nat-power-two.o"
        "$cli" x86_64-object wideSum 'Nat->Nat@program' \
            < book/src/examples/program-nat-wide-sum.sigmal > "$work/nat-wide-sum.o"
        "$cli" x86_64-object twiceStride 'Nat->Nat@program' \
            < book/src/examples/program-nat-stride-two.sigmal > "$work/nat-stride-two.o"
        "$cli" x86_64-object stride257 'Nat->Nat@program' \
            < book/src/examples/runtime-nat-stride257.sigmal > "$work/nat-stride257.o"
        "$cli" x86_64-object carried257 'Nat->Nat@program' \
            < book/src/examples/program-nat-carried-stride-257.sigmal > "$work/nat-carried257.o"
        "$cli" x86_64-object carriedRepeat 'Nat->Nat@program' \
            < book/src/examples/program-nat-carried-repeat.sigmal > "$work/nat-carried-repeat.o"
        "$cli" x86_64-object powerFirst 'Nat->Nat@program' \
            < book/src/examples/program-nat-applied-add.sigmal > "$work/nat-applied-add.o"
        "$cli" x86_64-object partialAdd 'Nat->Nat@program' \
            < book/src/examples/program-nat-partial-add.sigmal > "$work/nat-partial-add.o"
        "$cli" x86_64-object skewAdd 'Nat->Nat@program' \
            < book/src/examples/program-nat-changing-argument.sigmal > "$work/nat-changing-argument.o"
        "$cli" x86_64-object weightedPair 'Nat,Nat->Nat@program' \
            < book/src/examples/program-nat-pair.sigmal > "$work/nat-pair.o"
        "$cli" x86_64-object negate 'Int->Int@program' \
            < book/src/examples/program-int-negate.sigmal > "$work/int-negate.o"
        "$cli" x86_64-object subtract 'Int,Int->Int@program' \
            --unit integers=book/src/examples/signed-arithmetic.sigmal \
            < book/src/examples/program-int-sub.sigmal > "$work/int-sub.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/nat-program-caller.c \
            "$work/nat-parity.o" "$work/nat-next.o" "$work/nat-previous.o" \
            "$work/nat-add-2048.o" "$work/nat-power-two.o" \
            "$work/nat-wide-sum.o" "$work/nat-stride-two.o" \
            "$work/nat-stride257.o" "$work/nat-carried257.o" \
            "$work/nat-carried-repeat.o" \
            "$work/nat-applied-add.o" "$work/nat-partial-add.o" \
            "$work/nat-changing-argument.o" "$work/nat-pair.o" \
            "$work/int-negate.o" "$work/int-sub.o" \
            -o "$work/nat-program-caller"
        "$work/nat-program-caller"
        "$cli" x86_64-object retained retained \
            < book/src/examples/program-retained.sigmal > "$work/retained.o"
        "$cli" x86_64-object retainedInitial retained \
            < book/src/examples/program-retained-initial.sigmal > "$work/retained-initial.o"
        "$cli" x86_64-object retainedShared retained \
            < book/src/examples/program-retained-shared.sigmal > "$work/retained-shared.o"
        "$cli" x86_64-object retainedClosure retained \
            < book/src/examples/program-retained-closure.sigmal > "$work/retained-closure.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-retained-caller.c "$work/retained.o" \
            "$work/retained-initial.o" \
            "$work/retained-shared.o" "$work/retained-closure.o" \
            -o "$work/retained-caller"
        "$work/retained-caller"
        "$cli" x86_64-object tokenSeed retained \
            --check-steps 10000000 --check-nodes 1000000 \
            < book/src/examples/program-token-seed.sigmal > "$work/token-seed.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-token-seed-caller.c "$work/token-seed.o" \
            -o "$work/token-seed-caller"
        "$work/token-seed-caller"
        "$cli" x86_64-object tokenReplay program \
            --check-steps 10000000 --check-nodes 1000000 \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            < book/src/examples/program-token-replay.sigmal > "$work/token-replay.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-token-replay-caller.c "$work/token-replay.o" \
            -o "$work/token-replay-caller"
        "$work/token-replay-caller" \
            book/src/examples/program-token-seed.sigmal \
            book/src/examples/program-token-replay.sigmal
        "$cli" wasm32-object tokenReplay program \
            --check-steps 10000000 --check-nodes 1000000 \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            < book/src/examples/program-token-replay.sigmal > "$work/token-replay.wasm.o"
        wasm-validate "$work/token-replay.wasm.o"
        "$cli" x86_64-object itemOutline program \
            --check-steps 10000000 --check-nodes 1000000 \
            < book/src/examples/program-item-outline.sigmal > "$work/item-outline.o"
        "$cli" x86_64-object scanOutline program \
            --check-steps 10000000 --check-nodes 1000000 \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit tokenReplay=book/src/examples/program-token-replay.sigmal \
            --unit itemOutline=book/src/examples/program-item-outline.sigmal \
            < book/src/examples/program-token-outline.sigmal > "$work/token-outline.o"
        llvm_nm=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llvm-nm
        test -z "$("$llvm_nm" -u "$work/token-outline.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-item-outline-caller.c \
            "$work/token-replay.o" "$work/item-outline.o" "$work/token-outline.o" \
            -o "$work/item-outline-caller"
        "$work/item-outline-caller"
        "$cli" wasm32-object itemOutline program \
            --check-steps 10000000 --check-nodes 1000000 \
            < book/src/examples/program-item-outline.sigmal > "$work/item-outline.wasm.o"
        wasm-validate "$work/item-outline.wasm.o"
        "$cli" wasm32-object scanOutline program \
            --check-steps 10000000 --check-nodes 1000000 \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit tokenReplay=book/src/examples/program-token-replay.sigmal \
            --unit itemOutline=book/src/examples/program-item-outline.sigmal \
            < book/src/examples/program-token-outline.sigmal > "$work/token-outline.wasm.o"
        wasm-validate "$work/token-outline.wasm.o"
        test -z "$("$llvm_nm" -u "$work/token-outline.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-token-outline-wasm.c \
            -o "$work/token-outline-caller.wasm.o"
        "$cli" wasm32 --link-objects check_scan_outline \
            --object "caller=$work/token-outline-caller.wasm.o" \
            --object "composed=$work/token-outline.wasm.o" \
            > "$work/token-outline-caller.wasm"
        test "$(wasm-interp "$work/token-outline-caller.wasm" -r check_scan_outline)" = \
            'check_scan_outline() => i32:0'
        "$cli" x86_64-object itemParse program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            < book/src/examples/program-item-parse.sigmal > "$work/item-parse.o"
        test -z "$("$llvm_nm" -u "$work/item-parse.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-item-parse-caller.c \
            "$work/item-parse.o" -o "$work/item-parse-caller"
        "$work/item-parse-caller"
        "$cli" wasm32-object itemParse program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            < book/src/examples/program-item-parse.sigmal > "$work/item-parse.wasm.o"
        wasm-validate "$work/item-parse.wasm.o"
        test -z "$("$llvm_nm" -u "$work/item-parse.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-item-parse-caller.c \
            -o "$work/item-parse-caller.wasm.o"
        "$cli" wasm32 --link-objects check_item_parse \
            --object "caller=$work/item-parse-caller.wasm.o" \
            --object "parse=$work/item-parse.wasm.o" \
            > "$work/item-parse-caller.wasm"
        test "$(wasm-interp "$work/item-parse-caller.wasm" -r check_item_parse)" = \
            'check_item_parse() => i32:0'
        "$cli" x86_64-object unitResolve program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-unit-resolve.sigmal > "$work/unit-resolve.o"
        test -z "$("$llvm_nm" -u "$work/unit-resolve.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-unit-resolve-caller.c \
            "$work/unit-resolve.o" -o "$work/unit-resolve-caller"
        "$work/unit-resolve-caller"
        "$cli" wasm32-object unitResolve program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-unit-resolve.sigmal > "$work/unit-resolve.wasm.o"
        wasm-validate "$work/unit-resolve.wasm.o"
        test -z "$("$llvm_nm" -u "$work/unit-resolve.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-unit-resolve-caller.c \
            -o "$work/unit-resolve-caller.wasm.o"
        "$cli" wasm32 --link-objects check_unit_resolve \
            --object "caller=$work/unit-resolve-caller.wasm.o" \
            --object "resolver=$work/unit-resolve.wasm.o" \
            > "$work/unit-resolve-caller.wasm"
        test "$(wasm-interp "$work/unit-resolve-caller.wasm" -r check_unit_resolve)" = \
            'check_unit_resolve() => i32:0'
        "$cli" x86_64-object simpleCheck program/1 \
            --check-steps 10000000 --check-nodes 1000000 \
            < book/src/examples/program-simple-check.sigmal > "$work/simple-check.o"
        test -z "$("$llvm_nm" -u "$work/simple-check.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-simple-check-caller.c \
            "$work/simple-check.o" -o "$work/simple-check-caller"
        "$work/simple-check-caller"
        "$cli" x86_64-object dependentProof program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit dependentProof=book/src/examples/program-dependent-proof-check.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/program-dependent-proof-export.sigmal > "$work/dependent-proof.o"
        test -z "$("$llvm_nm" -u "$work/dependent-proof.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-dependent-proof-caller.c \
            "$work/dependent-proof.o" -o "$work/dependent-proof-caller"
        "$work/dependent-proof-caller"
        "$work/dependent-proof-caller" --wide
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-closed-record-enum-root-source.sigmal \
            > "$work/closed-record-enum.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/closed-record-enum.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-closed-record-enum-first-arm.sigmal \
            > "$work/closed-record-enum-first-arm.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/closed-record-enum-first-arm.cbor"
        "$cli" prove \
            < book/src/examples/selfhost-closed-record-enum-conversion.sigmal \
            > "$work/closed-record-enum-conversion.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/closed-record-enum-conversion.cbor"
        "$cli" prove \
            < book/src/examples/selfhost-nested-record-enum-conversion.sigmal \
            > "$work/nested-record-enum-conversion.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/nested-record-enum-conversion.cbor"
        "$cli" prove < book/src/examples/selfhost-bool-package.sigmal \
            > "$work/selfhost-bool.cbor"
        "$work/dependent-proof-caller" --stdin-bool \
            < "$work/selfhost-bool.cbor"
        "$cli" prove < book/src/examples/selfhost-bool-match.sigmal \
            > "$work/selfhost-bool-match.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-bool-match.cbor"
        "$cli" prove < book/src/examples/selfhost-bool-field.sigmal \
            > "$work/selfhost-bool-field.cbor"
        "$work/dependent-proof-caller" --stdin-bool-field \
            < "$work/selfhost-bool-field.cbor"
        "$cli" prove \
            < book/src/examples/selfhost-stored-container-prefix.sigmal \
            > "$work/stored-container-prefix.cbor"
        "$work/dependent-proof-caller" --stdin-prefix-u8 \
            < "$work/stored-container-prefix.cbor"
        "$cli" prove < book/src/examples/selfhost-result-package.sigmal \
            > "$work/selfhost-result.cbor"
        "$work/dependent-proof-caller" --stdin-result \
            < "$work/selfhost-result.cbor"
        "$cli" prove < book/src/examples/selfhost-result-error-package.sigmal \
            > "$work/selfhost-result-error.cbor"
        "$work/dependent-proof-caller" --stdin-result-err \
            < "$work/selfhost-result-error.cbor"
        "$cli" prove < book/src/examples/selfhost-result-elim.sigmal \
            > "$work/selfhost-result-elim.cbor"
        "$work/dependent-proof-caller" --stdin-result-elim \
            < "$work/selfhost-result-elim.cbor"
        "$cli" prove < book/src/examples/selfhost-result-partial.sigmal \
            > "$work/selfhost-result-partial.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-result-partial.cbor"
        "$cli" prove < book/src/examples/selfhost-record-package.sigmal \
            > "$work/selfhost-record.cbor"
        "$work/dependent-proof-caller" --stdin-record \
            < "$work/selfhost-record.cbor"
        "$cli" prove < book/src/examples/selfhost-record-projection.sigmal \
            > "$work/selfhost-record-projection.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-record-projection.cbor"
        "$cli" prove \
            < book/src/examples/selfhost-record-applied-projection.sigmal \
            > "$work/selfhost-record-applied-projection.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-record-applied-projection.cbor"
        "$cli" prove < book/src/examples/selfhost-record-reordered.sigmal \
            > "$work/selfhost-record-reordered.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-record-reordered.cbor"
        printf '%s' 'n : .machine.U8 = 255; n' | "$cli" prove \
            > "$work/dependent-u8.cbor"
        "$work/dependent-proof-caller" --stdin-u8 \
            < "$work/dependent-u8.cbor"
        printf '%s' 'n : .machine.U32 = 4294967295; n' | "$cli" prove \
            > "$work/dependent-u32.cbor"
        "$work/dependent-proof-caller" --stdin-u32 \
            < "$work/dependent-u32.cbor"
        printf '%s' 'n : .machine.U64 = 18446744073709551615; n' | "$cli" prove \
            > "$work/dependent-u64.cbor"
        "$work/dependent-proof-caller" --stdin-u64 \
            < "$work/dependent-u64.cbor"
        for family_case in structural-unary \
            structural-choice structural-choice-twins \
            structural-choice-elim structural-choice-elim-closed \
            structural-choice-elim-conversion \
            structural-choice-elim-cross \
            structural-choice-elim-reordered structural-choice-level \
            structural-choice-three-elim \
            structural-row-fields \
            structural-row-unit structural-row-u8 \
            structural-tree-fold structural-tree-induction \
            structural-nat-shape \
            structural-constructor-conversion structural-mixed-family; do
            "$cli" prove < "book/src/examples/$family_case.sigmal" \
                > "$work/$family_case.cbor"
            "$work/dependent-proof-caller" --stdin \
                < "$work/$family_case.cbor"
            if test "$family_case" = structural-row-fields; then
                "$work/dependent-proof-caller" --stdin-fields \
                    < "$work/$family_case.cbor"
            fi
            if test "$family_case" = structural-row-u8; then
                "$work/dependent-proof-caller" --stdin-u8-fields \
                    < "$work/$family_case.cbor"
            fi
            if test "$family_case" = structural-tree-fold; then
                "$work/dependent-proof-caller" --stdin-tree \
                    < "$work/$family_case.cbor"
            fi
        done
        "$work/dependent-proof-caller" --stdin-structural \
            < "$work/structural-choice.cbor"
        "$work/dependent-proof-caller" --stdin-enum-elim \
            < "$work/structural-choice-elim.cbor"
        "$work/dependent-proof-caller" --stdin-twins \
            < "$work/structural-choice-twins.cbor"
        "$work/dependent-proof-caller" --stdin-level \
            < "$work/structural-choice-level.cbor"
        "$work/dependent-proof-caller" --stdin-constructor \
            < "$work/structural-constructor-conversion.cbor"
        "$work/dependent-proof-caller" --stdin-no-nat-unit \
            < "$work/structural-nat-shape.cbor"
        "$cli" prove < book/src/examples/runtime-nat-pred.sigmal \
            > "$work/runtime-nat-pred.cbor"
        "$work/dependent-proof-caller" --stdin-pred \
            < "$work/runtime-nat-pred.cbor"
        "$cli" prove < book/src/examples/selfhost-list-nil.sigmal \
            > "$work/selfhost-list-nil.cbor"
        "$work/dependent-proof-caller" --stdin-list-nil \
            < "$work/selfhost-list-nil.cbor"
        "$cli" prove < book/src/examples/selfhost-list-constructor.sigmal \
            > "$work/selfhost-list-constructor.cbor"
        "$work/dependent-proof-caller" --stdin-list \
            < "$work/selfhost-list-constructor.cbor"
        printf '%s' '.core.length' | "$cli" prove \
            --unit core=book/src/examples/program-source-check-core.sigmal \
            > "$work/selfhost-list-length.cbor"
        "$work/dependent-proof-caller" --stdin-list-elim \
            < "$work/selfhost-list-length.cbor"
        printf '%s' '.core.append' | "$cli" prove \
            --unit core=book/src/examples/program-source-check-core.sigmal \
            > "$work/selfhost-list-append.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-list-append.cbor"
        "$cli" prove < book/src/examples/selfhost-list-dependent.sigmal \
            > "$work/selfhost-list-dependent.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/selfhost-list-dependent.cbor"
        "$cli" x86_64-ir selfhostListWriter program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/program-selfhost-list-writer.sigmal \
            > "$work/selfhost-list-writer.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/selfhost-list-writer.o" "$work/selfhost-list-writer.ll"
        "$llvm_nm" -u "$work/selfhost-list-writer.o" \
            > "$work/selfhost-list-writer-undefined.txt"
        test ! -s "$work/selfhost-list-writer-undefined.txt"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-selfhost-list-writer-caller.c \
            "$work/selfhost-list-writer.o" -o "$work/selfhost-list-writer"
        for proof_case in singleton rec tree record projection word32 result; do
            "$work/selfhost-list-writer" "$proof_case" \
                > "$work/selfhost-list-writer-$proof_case.cbor"
            "$work/dependent-proof-caller" --stdin \
                < "$work/selfhost-list-writer-$proof_case.cbor"
            printf '.p' | "$cli" prove --portable \
                "p=$work/selfhost-list-writer-$proof_case.cbor" \
                > "$work/selfhost-list-writer-$proof_case-replayed.cbor"
            "$work/dependent-proof-caller" --stdin \
                < "$work/selfhost-list-writer-$proof_case-replayed.cbor"
        done
        cmp "$work/selfhost-list-writer-result-replayed.cbor" \
            "$work/selfhost-result-elim.cbor"
        cmp "$work/selfhost-list-writer-record-replayed.cbor" \
            "$work/selfhost-record.cbor"
        cmp "$work/selfhost-list-writer-projection-replayed.cbor" \
            "$work/selfhost-record-projection.cbor"
        printf '.p 3' | "$cli" prove --portable \
            "p=$work/selfhost-list-writer-singleton.cbor" \
            > "$work/selfhost-list-writer-applied.cbor"
        printf '%s' \
            '&{ List; Nat; } = .std.core; List.Cons Nat 3 (List.Nil Nat)' \
            | "$cli" prove > "$work/selfhost-list-writer-expected-list.cbor"
        cmp "$work/selfhost-list-writer-applied.cbor" \
            "$work/selfhost-list-writer-expected-list.cbor"
        printf '1' | "$cli" prove \
            > "$work/selfhost-list-writer-expected-one.cbor"
        cmp "$work/selfhost-list-writer-rec-replayed.cbor" \
            "$work/selfhost-list-writer-expected-one.cbor"
        if "$work/dependent-proof-caller" --stdin \
            < book/src/examples/closed-identity.cbor; then
            exit 1
        else
            test "$?" -eq 4
        fi
        "$cli" x86_64-ir dependentSourceCheck program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-source-check-dependent.sigmal \
            > "$work/dependent-source.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/dependent-source.o" "$work/dependent-source.ll"
        "$llvm_nm" -u "$work/dependent-source.o" > "$work/dependent-source-undefined.txt"
        test ! -s "$work/dependent-source-undefined.txt"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-dependent-source-caller.c \
            "$work/dependent-source.o" "$work/dependent-proof.o" \
            -o "$work/dependent-source-caller"
        "$work/dependent-source-caller"
        "$cc" -DSIGMAL_PROOF_OUTPUT -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-dependent-source-caller.c \
            "$work/dependent-source.o" "$work/dependent-proof.o" \
            -o "$work/dependent-source-record-emit"
        for record_case in projection shadow value value-open; do
            "$work/dependent-source-record-emit" "record-$record_case" \
                > "$work/dependent-source-record-$record_case.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/dependent-source-record-$record_case.cbor" \
                > "$work/dependent-source-record-$record_case-replayed.cbor"
            "$cli" prove \
                < "book/src/examples/selfhost-source-record-$record_case.sigmal" \
                > "$work/dependent-source-record-$record_case-rust.cbor"
            cmp "$work/dependent-source-record-$record_case-replayed.cbor" \
                "$work/dependent-source-record-$record_case-rust.cbor"
        done
        "$work/dependent-source-record-emit" bool-match \
            > "$work/dependent-source-bool.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-source-bool.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/dependent-source-bool.cbor" \
            > "$work/dependent-source-bool-replayed.cbor"
        "$cli" prove < book/src/examples/selfhost-bool-source.sigmal \
            > "$work/dependent-source-bool-rust.cbor"
        cmp "$work/dependent-source-bool-replayed.cbor" \
            "$work/dependent-source-bool-rust.cbor"
        "$cli" x86_64-ir rootSourceCheck program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit sourceRootValue=book/src/examples/program-source-check-root-value.sigmal \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-source-check-root.sigmal \
            > "$work/root-source.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/root-source.o" "$work/root-source.ll"
        test -z "$("$llvm_nm" -u "$work/root-source.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-root-caller.c \
            "$work/root-source.o" "$work/dependent-proof.o" \
            -o "$work/root-source-caller"
        "$work/root-source-caller" --emit > "$work/root-source.cbor"
        for option_case in token word word-retry word-retry-reversed word-claim word-claim-generic first-bool first-generic first-pure first-return-generic reduce; do
            option_source="book/src/examples/selfhost-option-$option_case-root-source.sigmal"
            "$work/root-source-caller" --check-token-prefix \
                < "$option_source" > "$work/option-$option_case-source.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/option-$option_case-source.cbor" \
                > "$work/option-$option_case-replayed.cbor"
            "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
                < "$option_source" > "$work/option-$option_case-rust.cbor"
            cmp "$work/option-$option_case-replayed.cbor" \
                "$work/option-$option_case-rust.cbor"
        done
        for result_case in match match-equal match-word match-word-reversed match-generic; do
            result_source="book/src/examples/selfhost-result-$result_case-root-source.sigmal"
            "$work/root-source-caller" --check-token-prefix \
                < "$result_source" > "$work/result-$result_case-source.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/result-$result_case-source.cbor" \
                > "$work/result-$result_case-replayed.cbor"
            "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
                < "$result_source" > "$work/result-$result_case-rust.cbor"
            cmp "$work/result-$result_case-replayed.cbor" \
                "$work/result-$result_case-rust.cbor"
        done
        if "$work/root-source-caller" --check-token-prefix \
            < book/src/examples/selfhost-result-match-wrong-root-source.sigmal \
            > /dev/null 2> "$work/result-match-wrong.err"; then
            exit 1
        else
            test "$?" -eq 66
            grep -q 'code 7' "$work/result-match-wrong.err"
        fi
        sed 's/None => 0;/None => 256;/' \
            book/src/examples/selfhost-option-word-retry-root-source.sigmal \
            > "$work/option-word-overflow.sigmal"
        if "$work/root-source-caller" --check-token-prefix \
            < "$work/option-word-overflow.sigmal" > /dev/null \
            2> "$work/option-word-overflow.err"; then
            printf '%s\n' 'Option word overflow was accepted' >&2
            exit 1
        else
            test "$?" -eq 66
            grep -Fq 'token prefix: status 4, code 7' \
                "$work/option-word-overflow.err"
        fi
        sed 's/Some flag => byte;/Some flag => flag;/' \
            book/src/examples/selfhost-option-word-claim-root-source.sigmal \
            > "$work/option-word-wrong-claim.sigmal"
        if "$work/root-source-caller" --check-token-prefix \
            < "$work/option-word-wrong-claim.sigmal" > /dev/null \
            2> "$work/option-word-wrong-claim.err"; then
            printf '%s\n' 'Option word wrong claim was accepted' >&2
            exit 1
        else
            test "$?" -eq 66
            grep -Fq 'token prefix: status 4, code 7' \
                "$work/option-word-wrong-claim.err"
        fi
        sed 's/Some flag => byte;/Some flag => flag;/' \
            book/src/examples/selfhost-option-first-bool-root-source.sigmal \
            > "$work/option-first-wrong-claim.sigmal"
        if "$work/root-source-caller" --check-token-prefix \
            < "$work/option-first-wrong-claim.sigmal" > /dev/null \
            2> "$work/option-first-wrong-claim.err"; then
            printf '%s\n' 'Option first-arm wrong claim was accepted' >&2
            exit 1
        else
            test "$?" -eq 66
            grep -Fq 'token prefix: status 4, code 7' \
                "$work/option-first-wrong-claim.err"
        fi
        stored_source=book/src/examples/selfhost-stored-container-root-source.sigmal
        "$work/root-source-caller" --check-token-prefix \
            < "$stored_source" > "$work/stored-container-source.cbor"
        "$work/dependent-proof-caller" --stdin-nested-record \
            < "$work/stored-container-source.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/stored-container-source.cbor" \
            > "$work/stored-container-replayed.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$stored_source" > "$work/stored-container-rust.cbor"
        cmp "$work/stored-container-replayed.cbor" \
            "$work/stored-container-rust.cbor"
        if ! grep -q '^error = ' \
            book/src/examples/program-item-parse.sigmal; then
            printf '%s\n' 'parser encode-prefix boundary is missing' >&2
            exit 1
        fi
        sed -e '/^error =/,$d' \
            -e 's/= \.std\.core;/= .seed.core;/' \
            -e 's/= \.machine;/= .seed.machine;/' \
            book/src/examples/program-item-parse.sigmal \
            > "$work/parser-encode-prefix.sigmal"
        printf '%s\n' '&{ read64 = read64; token = token; encode = encode; }' \
            >> "$work/parser-encode-prefix.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-encode-prefix.sigmal" \
            > "$work/parser-encode-prefix.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/parser-encode-prefix.cbor" \
            > "$work/parser-encode-replayed.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/parser-encode-prefix.sigmal" \
            > "$work/parser-encode-rust.cbor"
        cmp "$work/parser-encode-replayed.cbor" \
            "$work/parser-encode-rust.cbor"
        # FAILED(2027-01-01): Checking the full prefix through finishArrows -> exhausted the native checker's 256 MiB scratch grant. Now: check these functions with their required declarations and retain the prefix-through-encode gate.
        for boundary in Word merge group finishArrows isBinder; do
            if ! grep -q "^$boundary = " \
                book/src/examples/program-item-parse.sigmal; then
                printf '%s\n' "parser merge boundary $boundary is missing" >&2
                exit 1
            fi
        done
        sed -e '/^Word =/,$d' \
            -e 's/= \.std\.core;/= .seed.core;/' \
            -e 's/= \.machine;/= .seed.machine;/' \
            book/src/examples/program-item-parse.sigmal \
            > "$work/parser-merge.sigmal"
        sed -n '/^merge = /,/^group = /{
            /^group = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-merge.sigmal"
        sed -n '/^finishArrows = /,/^isBinder = /{
            /^isBinder = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-merge.sigmal"
        printf '%s\n' '&{ merge = merge; finishArrows = finishArrows; }' \
            >> "$work/parser-merge.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-merge.sigmal" \
            > "$work/parser-merge.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/parser-merge.cbor" \
            > "$work/parser-merge-replayed.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/parser-merge.sigmal" \
            > "$work/parser-merge-rust.cbor"
        cmp "$work/parser-merge-replayed.cbor" \
            "$work/parser-merge-rust.cbor"
        for boundary in Binder Annotated closeOuter closeAscription; do
            if ! grep -q "^$boundary = " \
                book/src/examples/program-item-parse.sigmal; then
                printf '%s\n' "parser outer boundary $boundary is missing" >&2
                exit 1
            fi
        done
        sed -e '/^Word =/,$d' \
            -e 's/= \.std\.core;/= .seed.core;/' \
            -e 's/= \.machine;/= .seed.machine;/' \
            book/src/examples/program-item-parse.sigmal \
            > "$work/parser-outer.sigmal"
        sed -n '/^Binder = /,/^Annotated = /{
            /^Annotated = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-outer.sigmal"
        sed -n '/^closeOuter = /,/^closeAscription = /{
            /^closeAscription = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-outer.sigmal"
        printf '%s\n' 'closeOuter' >> "$work/parser-outer.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-outer.sigmal" > "$work/parser-outer.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/parser-outer.cbor" \
            > "$work/parser-outer-replayed.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/parser-outer.sigmal" \
            > "$work/parser-outer-rust.cbor"
        cmp "$work/parser-outer-replayed.cbor" \
            "$work/parser-outer-rust.cbor"
        for boundary in Step finishArrows isBinder maxDepth hasCloser closeAscription closeBodies; do
            if ! grep -q "^$boundary = " \
                book/src/examples/program-item-parse.sigmal; then
                printf '%s\n' "parser ascription boundary $boundary is missing" >&2
                exit 1
            fi
        done
        # DECISION(2027-01-01): Strip parser prose from this source slice. Why: the native caller's 8 KiB frame must hold the code under test.
        sed -e '/^Step =/,$d' -e '/^::/d' \
            -e 's/= \.std\.core;/= .seed.core;/' \
            -e 's/= \.machine;/= .seed.machine;/' \
            book/src/examples/program-item-parse.sigmal \
            > "$work/parser-ascription.sigmal"
        sed -n '/^finishArrows = /,/^isBinder = /{
            /^isBinder = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-ascription.sigmal"
        sed -n '/^maxDepth = /,/^hasCloser = /{
            /^hasCloser = /d
            /^::/d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-ascription.sigmal"
        sed -n '/^closeAscription = /,/^closeBodies = /{
            /^closeBodies = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-ascription.sigmal"
        printf '%s\n' 'closeAscription' \
            >> "$work/parser-ascription.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-ascription.sigmal" \
            > "$work/parser-ascription.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/parser-ascription.cbor" \
            > "$work/parser-ascription-replayed.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/parser-ascription.sigmal" \
            > "$work/parser-ascription-rust.cbor"
        cmp "$work/parser-ascription-replayed.cbor" \
            "$work/parser-ascription-rust.cbor"
        for boundary in Step hasCloser closeOuter; do
            if ! grep -q "^$boundary = " \
                book/src/examples/program-item-parse.sigmal; then
                printf '%s\n' "parser closer boundary $boundary is missing" >&2
                exit 1
            fi
        done
        sed -e '/^Step =/,$d' \
            -e 's/= \.std\.core;/= .seed.core;/' \
            -e 's/= \.machine;/= .seed.machine;/' \
            book/src/examples/program-item-parse.sigmal \
            > "$work/parser-closer.sigmal"
        sed -n '/^hasCloser = /,/^closeOuter = /{
            /^closeOuter = /d
            p
        }' book/src/examples/program-item-parse.sigmal \
            >> "$work/parser-closer.sigmal"
        printf '%s\n' 'hasCloser' >> "$work/parser-closer.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-closer.sigmal" > "$work/parser-closer.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/parser-closer.cbor" \
            > "$work/parser-closer-replayed.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/parser-closer.sigmal" \
            > "$work/parser-closer-rust.cbor"
        cmp "$work/parser-closer-replayed.cbor" \
            "$work/parser-closer-rust.cbor"
        awk '
            /^        Ascription _ => hasCloser rest;$/ {
                arm = $0
                next
            }
            /^        Block _ => Bool.True;$/ {
                print
                if (arm != "") { print arm; arm = "" }
                next
            }
            { print }
            END { if (arm != "") exit 1 }
        ' "$work/parser-closer.sigmal" \
            > "$work/parser-closer-group-first.sigmal"
        if cmp -s "$work/parser-closer.sigmal" \
            "$work/parser-closer-group-first.sigmal"; then
            printf '%s\n' 'parser closer arm reorder did not change source' >&2
            exit 1
        fi
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/parser-closer-group-first.sigmal" \
            > "$work/parser-closer-group-first-rust.cbor"
        cmp "$work/parser-closer-group-first-rust.cbor" \
            "$work/parser-closer-rust.cbor"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-closer-group-first.sigmal" \
            > "$work/parser-closer-group-first.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/parser-closer-group-first.cbor" \
            > "$work/parser-closer-group-first-replayed.cbor"
        cmp "$work/parser-closer-group-first-replayed.cbor" \
            "$work/parser-closer-rust.cbor"
        sed 's/Group _ => Bool.True;/Group base => base.parent;/' \
            "$work/parser-closer-group-first.sigmal" \
            > "$work/parser-closer-wrong.sigmal"
        if cmp -s "$work/parser-closer-group-first.sigmal" \
            "$work/parser-closer-wrong.sigmal"; then
            printf '%s\n' 'parser closer wrong-type case did not change source' >&2
            exit 1
        fi
        if "$work/root-source-caller" --check-token-prefix \
            < "$work/parser-closer-wrong.sigmal" > /dev/null \
            2> "$work/parser-closer-wrong.err"; then
            printf '%s\n' 'parser closer wrong type was accepted' >&2
            exit 1
        else
            test "$?" -eq 66
            grep -Fq 'token prefix: status 4, code 7' \
                "$work/parser-closer-wrong.err"
        fi
        sed 's/Group(base : Base)/Group(children : List Frame)/' \
            "$stored_source" > "$work/stored-container-list-self.sigmal"
        if "$work/root-source-caller" --check-token-prefix \
            < "$work/stored-container-list-self.sigmal" > /dev/null \
            2> "$work/stored-container-list-self.err"; then
            printf '%s\n' 'nested self field was accepted' >&2
            exit 1
        fi
        if ! grep -Fq 'code 8' "$work/stored-container-list-self.err"; then
            cat "$work/stored-container-list-self.err" >&2
            exit 1
        fi
        sed 's/first = first.value/first = first.rest/' \
            book/src/examples/selfhost-option-token-root-source.sigmal \
            > "$work/option-token-wrong.sigmal"
        if "$work/root-source-caller" --check-token-prefix \
            < "$work/option-token-wrong.sigmal" > /dev/null \
            2> "$work/option-token-wrong.err"; then
            printf '%s\n' 'wrong Option payload was accepted' >&2
            exit 1
        fi
        if ! grep -Fq 'code 7' "$work/option-token-wrong.err"; then
            cat "$work/option-token-wrong.err" >&2
            exit 1
        fi
        if printf '%s' \
            '&{ List; Nat; Option; } = .seed.core; \ (o : Option Nat) -> Nat = ^ o { Nil => 0; Cons x xs => x; }' |
            "$work/root-source-caller" --check-token-prefix \
                > /dev/null 2> "$work/option-list-wrong.err"; then
            printf '%s\n' 'List arms were accepted for Option' >&2
            exit 1
        fi
        if ! grep -Fq 'code 7' "$work/option-list-wrong.err"; then
            cat "$work/option-list-wrong.err" >&2
            exit 1
        fi
        "$cc" -O2 -std=c11 -Wall -Wextra -Werror \
            -DSIGMAL_SOURCE_SCRATCH_WORDS=33554432 \
            compiler/tests/program-full-token-seed-source-caller.c \
            "$work/root-source.o" -o "$work/nested-record-source-caller"
        "$work/nested-record-source-caller" \
            < book/src/examples/selfhost-nested-record-enum-root-source.sigmal \
            > "$work/nested-record.cbor"
        "$work/dependent-proof-caller" --stdin-nested-record \
            < "$work/nested-record.cbor"
        "$cli" replay book/src/examples/selfhost-closed-record-enum-claim.sigmal \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/nested-record.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/nested-record.cbor" > "$work/nested-record-reproved.cbor"
        "$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-nested-record-enum-root-source.sigmal \
            > "$work/nested-record-rust.cbor"
        cmp "$work/nested-record-reproved.cbor" \
            "$work/nested-record-rust.cbor"
        sed 's/data.domain.end/data.domain.depth/' \
            book/src/examples/selfhost-nested-record-enum-root-source.sigmal \
            > "$work/nested-record-wrong.sigmal"
        if "$work/nested-record-source-caller" \
            < "$work/nested-record-wrong.sigmal" \
            > /dev/null 2> "$work/nested-record-wrong.err"; then
            printf '%s\n' 'wrong nested record projection was accepted' >&2
            exit 1
        fi
        if ! grep -Fq 'code 7' "$work/nested-record-wrong.err"; then
            cat "$work/nested-record-wrong.err" >&2
            exit 1
        fi
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-source.cbor" > "$work/root-source-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-bool-open-source.sigmal \
            > "$work/root-source-rust.cbor"
        cmp "$work/root-source-replayed.cbor" "$work/root-source-rust.cbor"
        "$work/root-source-caller" --emit-eq-word8 \
            > "$work/root-eq-word8.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-eq-word8.cbor" \
            > "$work/root-eq-word8-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-eq-word8-root-source.sigmal \
            > "$work/root-eq-word8-rust.cbor"
        cmp "$work/root-eq-word8-replayed.cbor" \
            "$work/root-eq-word8-rust.cbor"
        "$work/root-source-caller" --emit-lt-word8 \
            > "$work/root-lt-word8.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-lt-word8.cbor" \
            > "$work/root-lt-word8-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-lt-word8-root-source.sigmal \
            > "$work/root-lt-word8-rust.cbor"
        cmp "$work/root-lt-word8-replayed.cbor" \
            "$work/root-lt-word8-rust.cbor"
        "$work/dependent-proof-caller" --stdin-op \
            < "$work/root-eq-word8-rust.cbor"
        "$cli" prove \
            < book/src/examples/selfhost-eq-word64-open.sigmal \
            > "$work/eq-word64-open.cbor"
        "$work/dependent-proof-caller" --stdin-op-width \
            < "$work/eq-word64-open.cbor"
        "$work/dependent-proof-caller" --stdin-op-no-u8 \
            < book/src/examples/selfhost-eq-word8-no-u8-role.cbor
        "$cli" prove \
            < book/src/examples/selfhost-lt-word8-identity.sigmal \
            > "$work/lt-word8-identity.cbor"
        "$work/dependent-proof-caller" --stdin-op-matrix \
            < "$work/lt-word8-identity.cbor"
        "$work/dependent-proof-caller" --stdin-op-mixed \
            < "$work/lt-word8-identity.cbor" \
            > "$work/lt-word8-mixed.cbor"
        if printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/lt-word8-mixed.cbor" > /dev/null 2>&1; then
            echo 'mixed byte operations replayed in Rust' >&2
            exit 1
        fi
        printf '%s' '.p' | "$cli" prove --portable \
            p=book/src/examples/selfhost-eq-word8-no-u8-role.cbor \
            > "$work/root-eq-word8-no-u8-replayed.cbor"
        "$work/root-source-caller" --check-machine-op
        grep -q '^move = ' book/src/examples/program-token-seed.sigmal
        {
            sed '/^move = /,$d' book/src/examples/program-token-seed.sigmal \
                | sed 's/\.std\.core/\.seed.core/g; s/\.machine/\.seed.machine/g'
            printf '%s\n' '&{ class = class; setFault = setFault; symbolStart = symbolStart; symbolNext = symbolNext; hex = hex; tokenKind = tokenKind; finish = finish; fresh = fresh; }'
        } > "$work/token-prefix.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/token-prefix.sigmal" \
            > "$work/token-prefix.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/token-prefix.cbor" > "$work/token-prefix-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/token-prefix.sigmal" \
            > "$work/token-prefix-rust.cbor"
        cmp "$work/token-prefix-replayed.cbor" \
            "$work/token-prefix-rust.cbor"
        "$work/root-source-caller" --check-token-prefix \
            < book/src/examples/selfhost-anonymous-lambda-root-source.sigmal \
            > "$work/anonymous-lambda.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/anonymous-lambda.cbor" \
            > "$work/anonymous-lambda-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-anonymous-lambda-root-source.sigmal \
            > "$work/anonymous-lambda-rust.cbor"
        cmp "$work/anonymous-lambda-replayed.cbor" \
            "$work/anonymous-lambda-rust.cbor"
        grep -q '^step = ' book/src/examples/program-token-seed.sigmal
        grep -q '^&{ start = ' book/src/examples/program-token-seed.sigmal
        {
            cat book/src/examples/selfhost-token-step-stubs.sigmal
            sed -n '/^step = /,/^&{ start = /p' \
                book/src/examples/program-token-seed.sigmal | sed '$d'
            printf '%s\n' 'step'
        } > "$work/token-step.sigmal"
        "$work/root-source-caller" --check-token-prefix \
            < "$work/token-step.sigmal" > "$work/token-step.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/token-step.cbor" > "$work/token-step-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < "$work/token-step.sigmal" > "$work/token-step-rust.cbor"
        cmp "$work/token-step-replayed.cbor" "$work/token-step-rust.cbor"
        "$work/root-source-caller" --check-token-prefix \
            < book/src/examples/selfhost-list-wildcard-root-source.sigmal \
            > "$work/root-list-wildcard.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-list-wildcard.cbor" \
            > "$work/root-list-wildcard-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-list-wildcard-root-source.sigmal \
            > "$work/root-list-wildcard-rust.cbor"
        cmp "$work/root-list-wildcard-replayed.cbor" \
            "$work/root-list-wildcard-rust.cbor"
        for record_case in expected function-head match match-enum \
            match-open-local match-opaque-field match-nested match-arm-block \
            match-argument projection-chain state-fold; do
            record_source="book/src/examples/selfhost-record-$record_case-root-source.sigmal"
            "$work/root-source-caller" --check-token-prefix \
                < "$record_source" > "$work/root-record-$record_case.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/root-record-$record_case.cbor" \
                > "$work/root-record-$record_case-replayed.cbor"
            "$cli" prove \
                --unit seed=book/src/examples/selfhost-bool-root.sigmal \
                < "$record_source" \
                > "$work/root-record-$record_case-rust.cbor"
            cmp "$work/root-record-$record_case-replayed.cbor" \
                "$work/root-record-$record_case-rust.cbor"
        done
        for word_case in final definition; do
            case $word_case in
                final)
                    word_source='&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; ^ Bool.True { True => 0; False => 1 : U8; }'
                    ;;
                definition)
                    word_source='&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; x = ^ Bool.False { True => 0; False => 1 : U8; }; x'
                    ;;
            esac
            printf '%s\n' "$word_source" > "$work/deferred-bool-$word_case.sigmal"
            "$work/root-source-caller" --check-token-prefix \
                < "$work/deferred-bool-$word_case.sigmal" \
                > "$work/deferred-bool-$word_case.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/deferred-bool-$word_case.cbor" \
                > "$work/deferred-bool-$word_case-replayed.cbor"
            "$cli" prove \
                --unit seed=book/src/examples/selfhost-bool-root.sigmal \
                < "$work/deferred-bool-$word_case.sigmal" \
                > "$work/deferred-bool-$word_case-rust.cbor"
            cmp "$work/deferred-bool-$word_case-replayed.cbor" \
                "$work/deferred-bool-$word_case-rust.cbor"
        done
        "$work/root-source-caller" --emit-escape \
            > "$work/root-escape.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-escape.cbor" \
            > "$work/root-escape-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-token-escape-root-source.sigmal \
            > "$work/root-escape-rust.cbor"
        cmp "$work/root-escape-replayed.cbor" \
            "$work/root-escape-rust.cbor"
        "$work/root-source-caller" --emit-root \
            > "$work/root-value.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-value.cbor" > "$work/root-value-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-bool-root-return.sigmal \
            > "$work/root-value-rust.cbor"
        cmp "$work/root-value-replayed.cbor" "$work/root-value-rust.cbor"
        "$work/root-source-caller" --emit-result-ok \
            > "$work/root-result-ok.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-result-ok.cbor" \
            > "$work/root-result-ok-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-result-open-source.sigmal \
            > "$work/root-result-ok-rust.cbor"
        cmp "$work/root-result-ok-replayed.cbor" \
            "$work/root-result-ok-rust.cbor"
        "$work/root-source-caller" --emit-result-err \
            > "$work/root-result-err.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-result-err.cbor" \
            > "$work/root-result-err-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-result-error-source.sigmal \
            > "$work/root-result-err-rust.cbor"
        cmp "$work/root-result-err-replayed.cbor" \
            "$work/root-result-err-rust.cbor"
        "$work/root-source-caller" --emit-combined \
            > "$work/root-combined.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-combined.cbor" \
            > "$work/root-combined-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-combined-open-source.sigmal \
            > "$work/root-combined-rust.cbor"
        cmp "$work/root-combined-replayed.cbor" \
            "$work/root-combined-rust.cbor"
        "$work/root-source-caller" --emit-combined-match \
            > "$work/root-combined-match.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-combined-match.cbor" \
            > "$work/root-combined-match-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-combined-match-source.sigmal \
            > "$work/root-combined-match-rust.cbor"
        cmp "$work/root-combined-match-replayed.cbor" \
            "$work/root-combined-match-rust.cbor"
        "$work/root-source-caller" --emit-byte-match \
            > "$work/root-byte-match.cbor"
        "$work/root-source-caller" --emit-byte-match-reversed \
            > "$work/root-byte-match-reversed.cbor"
        cmp "$work/root-byte-match.cbor" "$work/root-byte-match-reversed.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-byte-match.cbor" \
            > "$work/root-byte-match-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-bool-byte-match-source.sigmal \
            > "$work/root-byte-match-rust.cbor"
        cmp "$work/root-byte-match-replayed.cbor" \
            "$work/root-byte-match-rust.cbor"
        "$work/root-source-caller" --emit-ascription \
            > "$work/root-ascription.cbor"
        "$work/root-source-caller" --check-word-cases
        printf '%s' '.p' | "$cli" x86_64-object selfhostStateFold program \
            --portable "p=$work/root-record-state-fold.cbor" \
            > "$work/selfhost-state-fold.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-selfhost-state-fold-caller.c \
            "$work/selfhost-state-fold.o" \
            -o "$work/selfhost-state-fold-caller"
        "$work/selfhost-state-fold-caller"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-ascription.cbor" \
            > "$work/root-ascription-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-byte-ascription-source.sigmal \
            > "$work/root-ascription-rust.cbor"
        cmp "$work/root-ascription-replayed.cbor" \
            "$work/root-ascription-rust.cbor"
        for width in 32 64; do
            "$work/root-source-caller" "--emit-u$width" \
                > "$work/root-u$width.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/root-u$width.cbor" \
                > "$work/root-u$width-replayed.cbor"
            "$cli" prove \
                --unit seed=book/src/examples/selfhost-bool-root.sigmal \
                < "book/src/examples/selfhost-word$width-root-source.sigmal" \
                > "$work/root-u$width-rust.cbor"
            cmp "$work/root-u$width-replayed.cbor" \
                "$work/root-u$width-rust.cbor"
        done
        "$work/root-source-caller" --emit-u64-call \
            > "$work/root-u64-call.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-u64-call.cbor" \
            > "$work/root-u64-call-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-word64-call-source.sigmal \
            > "$work/root-u64-call-rust.cbor"
        cmp "$work/root-u64-call-replayed.cbor" \
            "$work/root-u64-call-rust.cbor"
        "$work/root-source-caller" --emit-u32-block \
            > "$work/root-u32-block.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/root-u32-block.cbor" \
            > "$work/root-u32-block-replayed.cbor"
        "$cli" prove \
            --unit seed=book/src/examples/selfhost-bool-root.sigmal \
            < book/src/examples/selfhost-word32-block-source.sigmal \
            > "$work/root-u32-block-rust.cbor"
        cmp "$work/root-u32-block-replayed.cbor" \
            "$work/root-u32-block-rust.cbor"
        "$work/root-source-caller" --check-word-matches
        for width in 32 64; do
            "$work/root-source-caller" "--emit-u$width-match" \
                > "$work/root-u$width-match.cbor"
            printf '%s' '.p' | "$cli" prove --portable \
                "p=$work/root-u$width-match.cbor" \
                > "$work/root-u$width-match-replayed.cbor"
            "$cli" prove \
                --unit seed=book/src/examples/selfhost-bool-root.sigmal \
                < "book/src/examples/selfhost-word$width-match-source.sigmal" \
                > "$work/root-u$width-match-rust.cbor"
            cmp "$work/root-u$width-match-replayed.cbor" \
                "$work/root-u$width-match-rust.cbor"
        done
        "$work/root-source-caller" --emit-u32-match-reversed \
            > "$work/root-u32-match-reversed.cbor"
        cmp "$work/root-u32-match.cbor" \
            "$work/root-u32-match-reversed.cbor"
        "$cli" x86_64-ir dependentWindow program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/program-source-check-dependent-window.sigmal \
            > "$work/dependent-window.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/dependent-window.o" "$work/dependent-window.ll"
        test -z "$("$llvm_nm" -u "$work/dependent-window.o")"
        "$cli" x86_64-ir dependentRecursiveWindow program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/program-source-check-recursive-window.sigmal \
            > "$work/dependent-recursive-window.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/dependent-recursive-window.o" \
            "$work/dependent-recursive-window.ll"
        test -z "$("$llvm_nm" -u "$work/dependent-recursive-window.o")"
        "$cli" x86_64-ir dependentListWindow program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/program-source-check-list-window.sigmal \
            > "$work/dependent-list-window.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/dependent-list-window.o" "$work/dependent-list-window.ll"
        test -z "$("$llvm_nm" -u "$work/dependent-list-window.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-dependent-window-caller.c \
            "$work/dependent-window.o" \
            "$work/dependent-recursive-window.o" \
            "$work/dependent-list-window.o" "$work/dependent-source.o" \
            -o "$work/dependent-window-caller"
        "$work/dependent-window-caller"
        "$cli" x86_64-ir dependentItemStep program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit sourceRootValue=book/src/examples/program-source-check-root-value.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            --unit dependentProof=book/src/examples/program-dependent-proof-check.sigmal \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/program-dependent-item-step.sigmal \
            > "$work/dependent-item-step.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/dependent-item-step.o" "$work/dependent-item-step.ll"
        test -z "$("$llvm_nm" -u "$work/dependent-item-step.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-dependent-item-step-caller.c \
            "$work/dependent-item-step.o" "$work/dependent-source.o" \
            "$work/root-source.o" \
            -o "$work/dependent-item-step-caller"
        "$work/dependent-item-step-caller"
        "$work/dependent-item-step-caller" emit \
            > "$work/dependent-item-step.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-item-step.cbor"
        printf '.p' | "$cli" prove \
            --portable "p=$work/dependent-item-step.cbor" \
            > "$work/dependent-item-step-replayed.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-item-step-replayed.cbor"
        "$cli" x86_64-ir seededResume program/1 \
            --check-steps 500000000 --check-nodes 10000000 \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            --unit dependentProof=book/src/examples/program-dependent-proof-check.sigmal \
            < book/src/examples/selfhost-seeded-resume.sigmal \
            > "$work/seeded-resume.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/seeded-resume.o" "$work/seeded-resume.ll"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-seeded-resume-caller.c \
            "$work/seeded-resume.o" -o "$work/seeded-resume-caller"
        "$work/seeded-resume-caller" > "$work/seeded-resume.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/seeded-resume.cbor"
        printf '.p' | "$cli" prove --portable \
            "p=$work/seeded-resume.cbor" > "$work/seeded-resume-replayed.cbor"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            compiler/tests/program-dependent-source-caller.c \
            "$work/dependent-source.o" "$work/dependent-proof.o" \
            -o "$work/dependent-source-emit"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            -DSIGMAL_SOURCE_OUTPUT \
            compiler/tests/program-dependent-source-caller.c \
            "$work/dependent-source.o" "$work/dependent-proof.o" \
            -o "$work/dependent-source-text"
        printf '%s' '.std.core.Nat' > "$work/dependent-standard-nat.sigmal"
        printf '%s' '.std.core.List' > "$work/dependent-standard-list.sigmal"
        "$work/dependent-item-step-caller" emit-record \
            > "$work/dependent-item-step-record.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-item-step-record.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/dependent-item-step-record.cbor" \
            > "$work/dependent-item-step-record-replayed.cbor"
        "$cli" prove \
            --unit "n=$work/dependent-standard-nat.sigmal" \
            --unit "l=$work/dependent-standard-list.sigmal" \
            < book/src/examples/selfhost-item-step-record-source.sigmal \
            > "$work/dependent-item-step-record-rust.cbor"
        cmp "$work/dependent-item-step-record-replayed.cbor" \
            "$work/dependent-item-step-record-rust.cbor"
        "$work/dependent-item-step-caller" emit-inline \
            > "$work/dependent-item-step-inline.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-item-step-inline.cbor"
        printf '%s' '.p' | "$cli" prove --portable \
            "p=$work/dependent-item-step-inline.cbor" \
            > "$work/dependent-item-step-inline-replayed.cbor"
        "$cli" prove \
            --unit "n=$work/dependent-standard-nat.sigmal" \
            --unit "l=$work/dependent-standard-list.sigmal" \
            < book/src/examples/selfhost-item-step-inline-record-source.sigmal \
            > "$work/dependent-item-step-inline-rust.cbor"
        cmp "$work/dependent-item-step-inline-replayed.cbor" \
            "$work/dependent-item-step-inline-rust.cbor"
        for proof_case in identity shifted interior result-arrow \
            definition applied-definition aliases levels empty-definition named-codomain \
            nat-definition local-block shadowed-name final-application applied-body \
            nested-arrow shifted-nested-arrow good-three top-sort \
            deep-arrow deep-lambda poly-nat nat-match \
            nat-match-application nat-match-nested nat-match-level \
            nat-match-outer nat-recursive nat-recursive-nested-match \
            nat-trailing nat-leading-trailing \
            nat-function-accumulator list-function-accumulator \
            list-head-accumulator \
            nat-recursive-inner-answer nat-recursive-current-subject \
            nat-recursive-subject \
            nat-recursive-pi nat-two-fixed nat-two-fixed-inner \
            nat-two-fixed-inner-two nat-two-fixed-generic \
            nat-generic-inner \
            nat-match-inner-lambda enum-left enum-right enum-three \
            enum-alias enum-match-zero enum-match-swapped \
            enum-match-lambda enum-match-open enum-match-recursive \
            enum-match-one enum-match-three enum-match-three-type \
            enum-match-three-recursive enum-match-four \
            enum-fields enum-fields-alias recursive-enum \
            recursive-enum-asymmetric recursive-enum-match \
            recursive-enum-match-two recursive-enum-match-mixed \
            recursive-enum-match-outer-type recursive-enum-fold-left \
            recursive-enum-fold-right recursive-enum-fold-successor \
            recursive-enum-fold-open recursive-enum-fold-inner-outer \
            recursive-enum-fold-accumulator \
            enum-fields-match enum-fields-match-swapped \
            enum-fields-match-single enum-fields-match-outer \
            enum-fields-match-recursive \
            nat-match-base-lambda; do
            "$work/dependent-source-emit" "$proof_case" \
                > "$work/dependent-source-$proof_case.cbor"
            case "$proof_case" in
                local-block)
                    "$work/dependent-proof-caller" --stdin \
                        < "$work/dependent-source-$proof_case.cbor" ;;
                enum-match-one|enum-match-three|enum-match-three-type|enum-match-three-recursive|enum-match-four|enum-fields|enum-fields-alias|recursive-enum|recursive-enum-asymmetric|recursive-enum-match|recursive-enum-match-two|recursive-enum-match-mixed|recursive-enum-match-outer-type|recursive-enum-fold-left|recursive-enum-fold-right|recursive-enum-fold-successor|recursive-enum-fold-open|recursive-enum-fold-inner-outer|recursive-enum-fold-accumulator|enum-fields-match|enum-fields-match-swapped|enum-fields-match-single|enum-fields-match-outer|enum-fields-match-recursive)
                    "$work/dependent-proof-caller" --stdin \
                        < "$work/dependent-source-$proof_case.cbor" ;;
            esac
            if test "$proof_case" = enum-match-three-type; then
                "$work/dependent-proof-caller" --stdin-enum-three \
                    < "$work/dependent-source-$proof_case.cbor"
            fi
            printf '.p' | "$cli" prove \
                --portable "p=$work/dependent-source-$proof_case.cbor" \
                > "$work/dependent-source-$proof_case-replayed.cbor"
            "$work/dependent-source-text" "$proof_case" \
                > "$work/dependent-source-$proof_case.sigmal"
            "$cli" prove --unit "nat=$work/dependent-standard-nat.sigmal" \
                --unit "list=$work/dependent-standard-list.sigmal" \
                < "$work/dependent-source-$proof_case.sigmal" \
                > "$work/dependent-source-$proof_case-reference.cbor"
            cmp "$work/dependent-source-$proof_case-replayed.cbor" \
                "$work/dependent-source-$proof_case-reference.cbor"
        done
        printf 3 | "$cli" prove > "$work/dependent-source-local-block-expected.cbor"
        cmp "$work/dependent-source-local-block-replayed.cbor" \
            "$work/dependent-source-local-block-expected.cbor"
        printf '%s' '.machine.U8' > "$work/dependent-standard-u8.sigmal"
        for proof_case in byte-list byte-append-trailing record-call-goal \
            record-local-goal; do
            "$work/dependent-source-emit" "$proof_case" \
                > "$work/dependent-source-$proof_case.cbor"
            "$work/dependent-proof-caller" --stdin \
                < "$work/dependent-source-$proof_case.cbor"
            printf '.p' | "$cli" prove \
                --portable "p=$work/dependent-source-$proof_case.cbor" \
                > "$work/dependent-source-$proof_case-replayed.cbor"
            "$work/dependent-source-text" "$proof_case" \
                > "$work/dependent-source-$proof_case.sigmal"
            "$cli" prove \
                --unit "b=$work/dependent-standard-u8.sigmal" \
                --unit "l=$work/dependent-standard-list.sigmal" \
                < "$work/dependent-source-$proof_case.sigmal" \
                > "$work/dependent-source-$proof_case-reference.cbor"
            cmp "$work/dependent-source-$proof_case-replayed.cbor" \
                "$work/dependent-source-$proof_case-reference.cbor"
        done
        "$work/dependent-source-emit" three-key \
            > "$work/dependent-source-three-key.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-source-three-key.cbor"
        printf '.p' | "$cli" prove \
            --portable "p=$work/dependent-source-three-key.cbor" \
            > "$work/dependent-source-three-key-replayed.cbor"
        "$work/dependent-source-text" three-key \
            > "$work/dependent-source-three-key.sigmal"
        "$cli" prove \
            --unit "b=$work/dependent-standard-u8.sigmal" \
            --unit "l=$work/dependent-standard-list.sigmal" \
            --unit "n=$work/dependent-standard-nat.sigmal" \
            < "$work/dependent-source-three-key.sigmal" \
            > "$work/dependent-source-three-key-reference.cbor"
        cmp "$work/dependent-source-three-key-replayed.cbor" \
            "$work/dependent-source-three-key-reference.cbor"
        for proof_case in enum-byte-field enum-mixed-fields; do
            "$work/dependent-source-emit" "$proof_case" \
                > "$work/dependent-source-$proof_case.cbor"
            "$work/dependent-proof-caller" --stdin \
                < "$work/dependent-source-$proof_case.cbor"
            printf '.p' | "$cli" prove --portable \
                "p=$work/dependent-source-$proof_case.cbor" \
                > "$work/dependent-source-$proof_case-replayed.cbor"
            "$work/dependent-source-text" "$proof_case" \
                > "$work/dependent-source-$proof_case.sigmal"
            "$cli" prove \
                --unit "b=$work/dependent-standard-u8.sigmal" \
                --unit "l=$work/dependent-standard-list.sigmal" \
                --unit "n=$work/dependent-standard-nat.sigmal" \
                < "$work/dependent-source-$proof_case.sigmal" \
                > "$work/dependent-source-$proof_case-reference.cbor"
            cmp "$work/dependent-source-$proof_case-replayed.cbor" \
                "$work/dependent-source-$proof_case-reference.cbor"
            case "$proof_case" in
                enum-byte-field) expected='7 : .machine.U8' ;;
                enum-mixed-fields) expected=3 ;;
            esac
            printf '%s' "$expected" | "$cli" prove \
                > "$work/dependent-source-$proof_case-expected.cbor"
            cmp "$work/dependent-source-$proof_case-replayed.cbor" \
                "$work/dependent-source-$proof_case-expected.cbor"
        done
        printf '.p' | "$cli" x86_64-exe run program --startup linux \
            --portable "p=$work/dependent-source-three-key.cbor" \
            > "$work/dependent-source-three-key-exe"
        chmod +x "$work/dependent-source-three-key-exe"
        printf '\007\000\377' | timeout 10 \
            "$work/dependent-source-three-key-exe" \
            > "$work/dependent-source-three-key-result"
        printf '\003' | cmp - "$work/dependent-source-three-key-result"
        "$work/dependent-source-emit" enum-fields-exe \
            > "$work/dependent-source-enum-fields-exe.cbor"
        "$work/dependent-proof-caller" --stdin \
            < "$work/dependent-source-enum-fields-exe.cbor"
        printf '.p' | "$cli" prove \
            --portable "p=$work/dependent-source-enum-fields-exe.cbor" \
            > "$work/dependent-source-enum-fields-exe-replayed.cbor"
        "$work/dependent-source-text" enum-fields-exe \
            > "$work/dependent-source-enum-fields-exe.sigmal"
        "$cli" prove --unit "b=$work/dependent-standard-u8.sigmal" \
            --unit "l=$work/dependent-standard-list.sigmal" \
            --unit "n=$work/dependent-standard-nat.sigmal" \
            < "$work/dependent-source-enum-fields-exe.sigmal" \
            > "$work/dependent-source-enum-fields-exe-reference.cbor"
        cmp "$work/dependent-source-enum-fields-exe-replayed.cbor" \
            "$work/dependent-source-enum-fields-exe-reference.cbor"
        printf '.p' | "$cli" x86_64-exe run program --startup linux \
            --portable "p=$work/dependent-source-enum-fields-exe.cbor" \
            > "$work/dependent-source-enum-fields-exe"
        chmod +x "$work/dependent-source-enum-fields-exe"
        timeout 10 "$work/dependent-source-enum-fields-exe" \
            < /dev/null > "$work/dependent-source-enum-fields-result"
        printf '\005' | cmp - "$work/dependent-source-enum-fields-result"
        "$cli" prove < book/src/examples/source-structural-choice.sigmal \
            > "$work/source-structural-choice.cbor"
        cmp "$work/source-structural-choice.cbor" \
            "$work/dependent-source-enum-left-reference.cbor"
        for proof_case in list-identity list-match list-match-tail \
            list-constructor list-append list-type-append \
            list-to-nat list-repeat list-generic-inner \
            list-generic-inner-two list-recursive-nested-match \
            list-two-fixed enum-list; do
            "$work/dependent-source-emit" "$proof_case" \
                > "$work/dependent-source-$proof_case.cbor"
            "$work/dependent-proof-caller" --stdin \
                < "$work/dependent-source-$proof_case.cbor"
            printf '.p' | "$cli" prove --portable \
                "p=$work/dependent-source-$proof_case.cbor" \
                > "$work/dependent-source-$proof_case-replayed.cbor"
            "$work/dependent-source-text" "$proof_case" \
                > "$work/dependent-source-$proof_case.sigmal"
            "$cli" prove \
                --unit "nat=$work/dependent-standard-nat.sigmal" \
                --unit "list=$work/dependent-standard-list.sigmal" \
                < "$work/dependent-source-$proof_case.sigmal" \
                > "$work/dependent-source-$proof_case-reference.cbor"
            cmp "$work/dependent-source-$proof_case-replayed.cbor" \
                "$work/dependent-source-$proof_case-reference.cbor"
        done
        eq_prefix='&{ Nat; } = .std.core; Eq = \ (T : $ { 0 }) (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq T x x; }; answer : Eq Nat (.p) '
        for proof_case in nat-recursive-nested-match \
            nat-recursive-inner-answer nat-recursive-current-subject \
            list-recursive-nested-match; do
            expected=2
            wrong=3
            if test "$proof_case" = nat-recursive-inner-answer; then
                expected=1
                wrong=0
            fi
            if test "$proof_case" = nat-recursive-current-subject; then
                expected=3
                wrong=4
            fi
            printf '%s%s = Eq.Refl Nat %s;' \
                "$eq_prefix" "$expected" "$expected" |
                "$cli" check --portable \
                    "p=$work/dependent-source-$proof_case.cbor"
            if printf '%s%s = Eq.Refl Nat %s;' \
                "$eq_prefix" "$wrong" "$wrong" |
                "$cli" check --portable \
                    "p=$work/dependent-source-$proof_case.cbor"; then
                exit 1
            fi
        done
        "$cli" x86_64-object kernelProbe program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            < book/src/examples/selfhost-kernel-interface.sigmal \
            > "$work/dependent-kernel-probe.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-dependent-kernel-caller.c \
            "$work/dependent-kernel-probe.o" \
            -o "$work/dependent-kernel-probe-caller"
        "$work/dependent-kernel-probe-caller"
        "$cli" wasm32-object simpleCheck program/1 \
            --check-steps 10000000 --check-nodes 1000000 \
            < book/src/examples/program-simple-check.sigmal > "$work/simple-check.wasm.o"
        wasm-validate "$work/simple-check.wasm.o"
        test -z "$("$llvm_nm" -u "$work/simple-check.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-simple-check-caller.c \
            -o "$work/simple-check-caller.wasm.o"
        "$cli" wasm32 --link-objects check_simple \
            --object "caller=$work/simple-check-caller.wasm.o" \
            --object "checker=$work/simple-check.wasm.o" \
            > "$work/simple-check-caller.wasm"
        test "$(wasm-interp "$work/simple-check-caller.wasm" -r check_simple)" = \
            'check_simple() => i32:0'
        "$cli" x86_64-object sourceCheck program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-source-check.sigmal > "$work/source-check.o"
        test -z "$("$llvm_nm" -u "$work/source-check.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-check-caller.c \
            "$work/source-check.o" -o "$work/source-check-caller"
        "$work/source-check-caller"
        "$cli" x86_64-ir sourceProof program/2 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheck=book/src/examples/program-source-check.sigmal \
            --unit dependentProof=book/src/examples/program-dependent-proof-check.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-source-proof-pipeline.sigmal \
            > "$work/source-proof-pipeline.ll"
        # shortcut: this composition uses external llc until the embedded object path handles its size.
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/source-proof-pipeline.o" "$work/source-proof-pipeline.ll"
        "$llvm_nm" -u "$work/source-proof-pipeline.o" > "$work/source-proof-pipeline-undefined.txt"
        test ! -s "$work/source-proof-pipeline-undefined.txt"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-proof-pipeline-caller.c \
            "$work/source-proof-pipeline.o" -o "$work/source-proof-pipeline-caller"
        "$work/source-proof-pipeline-caller"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            compiler/tests/program-source-check-caller.c \
            "$work/source-check.o" -o "$work/source-proof-emit"
        printf '.p' > "$work/source-proof-import.sigmal"
        for n in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23; do
            "$work/source-proof-emit" "$n" > "$work/source-proof-$n.cbor"
            "$cli" prove --portable "p=$work/source-proof-$n.cbor" \
                < "$work/source-proof-import.sigmal" > "$work/source-replayed-$n.cbor"
            "$work/dependent-proof-caller" --stdin < "$work/source-proof-$n.cbor"
            "$work/dependent-proof-caller" --stdin < "$work/source-replayed-$n.cbor"
            case $n in
                0) goal=nat; wrong=sort ;;
                9|12) goal=function; wrong=nat ;;
                16|18) goal=sort; wrong=nat ;;
                17) goal=unit; wrong=nat ;;
                *) goal= ;;
            esac
            if [ -n "$goal" ]; then
                "$work/dependent-proof-caller" --stdin-goals "$goal" "$wrong" \
                    < "$work/source-proof-$n.cbor"
                "$work/dependent-proof-caller" --stdin-goals "$goal" "$wrong" \
                    < "$work/source-replayed-$n.cbor"
            fi
        done
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            compiler/tests/program-source-proof-pipeline-caller.c \
            "$work/source-proof-pipeline.o" -o "$work/source-proof-pipeline-emit"
        "$work/source-proof-pipeline-emit" > "$work/source-proof-pipeline.cbor"
        cmp "$work/source-proof-pipeline.cbor" "$work/source-proof-9.cbor"
        "$cli" prove --portable "p=$work/source-proof-pipeline.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/source-proof-pipeline-replayed.cbor"
        "$cli" x86_64-ir sourceProof program/2 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheck=book/src/examples/program-source-check-dependent.sigmal \
            --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
            --unit dependentProof=book/src/examples/program-dependent-proof-check.sigmal \
            --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-source-proof-pipeline.sigmal \
            > "$work/source-proof-dependent-pipeline.ll"
        "$("${LLVM_CONFIG:-llvm-config-20}" --bindir)/llc" -O0 \
            -relocation-model=pic -filetype=obj \
            -o "$work/source-proof-dependent-pipeline.o" \
            "$work/source-proof-dependent-pipeline.ll"
        "$llvm_nm" -u "$work/source-proof-dependent-pipeline.o" \
            > "$work/source-proof-dependent-pipeline-undefined.txt"
        test ! -s "$work/source-proof-dependent-pipeline-undefined.txt"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_DEPENDENT_SOURCE \
            compiler/tests/program-source-proof-pipeline-caller.c \
            "$work/source-proof-dependent-pipeline.o" \
            -o "$work/source-proof-dependent-pipeline-caller"
        "$work/source-proof-dependent-pipeline-caller"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            -DSIGMAL_DEPENDENT_SOURCE \
            compiler/tests/program-source-proof-pipeline-caller.c \
            "$work/source-proof-dependent-pipeline.o" \
            -o "$work/source-proof-dependent-pipeline-emit"
        "$work/source-proof-dependent-pipeline-emit" \
            > "$work/source-proof-dependent-pipeline.cbor"
        cmp "$work/source-proof-dependent-pipeline.cbor" \
            "$work/dependent-source-poly-nat.cbor"
        "$cli" x86_64-object itemCheck program \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            < book/src/examples/program-item-check.sigmal > "$work/item-check.o"
        test -z "$("$llvm_nm" -u "$work/item-check.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-item-check-caller.c \
            "$work/item-check.o" -o "$work/item-check-caller"
        "$work/item-check-caller"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            compiler/tests/program-item-check-caller.c \
            "$work/item-check.o" -o "$work/item-proof-emit"
        "$work/item-proof-emit" > "$work/item-proof.cbor"
        cmp "$work/item-proof.cbor" "$work/source-proof-10.cbor"
        "$cli" prove --portable "p=$work/item-proof.cbor" \
            < "$work/source-proof-import.sigmal" > "$work/item-replayed.cbor"
        "$work/item-proof-emit" id > "$work/item-function-proof.cbor"
        cmp "$work/item-function-proof.cbor" "$work/source-proof-9.cbor"
        "$cli" prove --portable "p=$work/item-function-proof.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/item-function-replayed.cbor"
        "$work/item-proof-emit" unit > "$work/item-unit-proof.cbor"
        cmp "$work/item-unit-proof.cbor" "$work/source-proof-17.cbor"
        "$cli" prove --portable "p=$work/item-unit-proof.cbor" \
            < "$work/source-proof-import.sigmal" > "$work/item-unit-replayed.cbor"
        "$work/item-proof-emit" older > "$work/item-older-proof.cbor"
        "$cli" prove --portable "p=$work/item-older-proof.cbor" \
            < "$work/source-proof-import.sigmal" > "$work/item-older-replayed.cbor"
        "$cli" x86_64-object itemStep program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit itemCheck=book/src/examples/program-item-check.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-item-step.sigmal > "$work/item-step.o"
        test -z "$("$llvm_nm" -u "$work/item-step.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-item-step-caller.c \
            "$work/item-step.o" "$work/source-check.o" \
            -o "$work/item-step-caller"
        "$work/item-step-caller"
        for pair in 0:0 1:23 2:24 3:255 4:256 5:65535 6:65536 \
            7:4294967296 8:18446744073709551615 20:4294967295; do
            n=${pair%%:*}
            value=${pair#*:}
            printf '&{ Nat; } = .std.core; %s' "$value" | \
                "$cli" prove > "$work/source-reference-$n.cbor"
            cmp "$work/source-reference-$n.cbor" "$work/source-replayed-$n.cbor"
        done
        printf '%s' '&{ Nat; } = .std.core; \ (x : Nat) -> Nat = x' | \
            "$cli" prove > "$work/source-reference-id.cbor"
        cmp "$work/source-reference-id.cbor" "$work/source-replayed-9.cbor"
        cmp "$work/source-reference-id.cbor" "$work/source-replayed-12.cbor"
        cmp "$work/source-reference-id.cbor" \
            "$work/source-proof-pipeline-replayed.cbor"
        cmp "$work/source-proof-14.cbor" "$work/source-proof-21.cbor"
        printf '%s' '&{ Nat; } = .std.core; \ (x : Nat) (y : Nat) -> Nat = y' | \
            "$cli" prove > "$work/source-reference-multi-y.cbor"
        cmp "$work/source-reference-multi-y.cbor" \
            "$work/source-replayed-22.cbor"
        cmp "$work/source-reference-2.cbor" "$work/source-replayed-10.cbor"
        cmp "$work/source-reference-1.cbor" "$work/source-replayed-13.cbor"
        cmp "$work/source-reference-2.cbor" "$work/source-replayed-19.cbor"
        for n in 14 15 16 17 18; do
            case $n in
                14) reference_source='&{ Nat; } = .std.core; \ (x : Nat) -> Nat -> Nat = \ (y : Nat) -> Nat = x' ;;
                15) reference_source='&{ Nat; } = .std.core; \ (x : Nat -> Nat) -> Nat -> Nat = \ (x : Nat) -> Nat = x' ;;
                16) reference_source='&{ Nat; } = .std.core; Nat -> Nat' ;;
                17) reference_source='' ;;
                18) reference_source='&{ Nat; } = .std.core; Nat' ;;
            esac
            printf '%s' "$reference_source" | "$cli" prove \
                > "$work/source-reference-$n.cbor"
            cmp "$work/source-reference-$n.cbor" "$work/source-replayed-$n.cbor"
        done
        cmp "$work/item-older-replayed.cbor" "$work/source-reference-18.cbor"
        proof_size=$(wc -c < "$work/source-proof-12.cbor")
        dd if="$work/source-proof-12.cbor" \
            of="$work/source-proof-truncated.cbor" bs=1 \
            count=$((proof_size - 1)) 2> /dev/null
        if "$work/dependent-proof-caller" --stdin \
            < "$work/source-proof-truncated.cbor"; then
            exit 1
        else
            test $? -eq 2
        fi
        if "$cli" prove --portable "p=$work/source-proof-truncated.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/source-proof-truncated-out" 2> "$work/source-proof-truncated-err"; then
            exit 1
        fi
        test ! -s "$work/source-proof-truncated-out"
        "$cli" x86_64-object selfhostId 'Nat->Nat@program' \
            --portable "p=$work/source-proof-12.cbor" \
            < "$work/source-proof-import.sigmal" > "$work/source-proof-id.o"
        test -z "$("$llvm_nm" -u "$work/source-proof-id.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-proof-client.c \
            "$work/source-proof-id.o" -o "$work/source-proof-id-caller"
        "$work/source-proof-id-caller"
        "$cli" x86_64-object selfhostId 'Nat->Nat@program' \
            --portable "p=$work/source-proof-pipeline.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/source-proof-pipeline-id.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-proof-client.c \
            "$work/source-proof-pipeline-id.o" \
            -o "$work/source-proof-pipeline-id-caller"
        "$work/source-proof-pipeline-id-caller"
        "$cli" x86_64-object selfhostId 'Nat->Nat@program' \
            --portable "p=$work/source-proof-dependent-pipeline.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/source-proof-dependent-pipeline-id.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-proof-client.c \
            "$work/source-proof-dependent-pipeline-id.o" \
            -o "$work/source-proof-dependent-pipeline-id-caller"
        "$work/source-proof-dependent-pipeline-id-caller"
        "$cli" wasm32-object sourceCheck program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-source-check.sigmal > "$work/source-check.wasm.o"
        wasm-validate "$work/source-check.wasm.o"
        test -z "$("$llvm_nm" -u "$work/source-check.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-source-check-caller.c \
            -o "$work/source-check-caller.wasm.o"
        "$cli" wasm32 --link-objects check_source_check \
            --object "caller=$work/source-check-caller.wasm.o" \
            --object "checker=$work/source-check.wasm.o" \
            > "$work/source-check-caller.wasm"
        test "$(wasm-interp "$work/source-check-caller.wasm" -r check_source_check)" = \
            'check_source_check() => i32:0'
        "$cli" wasm32-object itemCheck program \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            < book/src/examples/program-item-check.sigmal > "$work/item-check.wasm.o"
        wasm-validate "$work/item-check.wasm.o"
        test -z "$("$llvm_nm" -u "$work/item-check.wasm.o")"
        "$cli" wasm32-object itemStep program/1 \
            --check-steps 100000000 --check-nodes 5000000 \
            --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
            --unit itemCheck=book/src/examples/program-item-check.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
            --unit itemParse=book/src/examples/program-item-parse.sigmal \
            < book/src/examples/program-item-step.sigmal \
            > "$work/item-step.wasm.o"
        wasm-validate "$work/item-step.wasm.o"
        test -z "$("$llvm_nm" -u "$work/item-step.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-item-check-caller.c \
            -o "$work/item-check-caller.wasm.o"
        "$cli" wasm32 --link-objects check_item_calls \
            --object "caller=$work/item-check-caller.wasm.o" \
            --object "checker=$work/item-check.wasm.o" \
            > "$work/item-check-caller.wasm"
        test "$(wasm-interp "$work/item-check-caller.wasm" -r check_item_calls)" = \
            'check_item_calls() => i32:0'
        "$cli" wasm32-object selfhostId 'Nat->Nat@program' \
            --portable "p=$work/source-proof-12.cbor" \
            < "$work/source-proof-import.sigmal" > "$work/source-proof-id.wasm.o"
        wasm-validate "$work/source-proof-id.wasm.o"
        test -z "$("$llvm_nm" -u "$work/source-proof-id.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-source-proof-client.c \
            -o "$work/source-proof-id-caller.wasm.o"
        "$cli" wasm32 --link-objects check_selfhost_id \
            --object "caller=$work/source-proof-id-caller.wasm.o" \
            --object "id=$work/source-proof-id.wasm.o" \
            > "$work/source-proof-id-caller.wasm"
        test "$(wasm-interp "$work/source-proof-id-caller.wasm" -r check_selfhost_id)" = \
            'check_selfhost_id() => i32:0'
        "$cli" wasm32-object selfhostId 'Nat->Nat@program' \
            --portable "p=$work/source-proof-pipeline.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/source-proof-pipeline-id.wasm.o"
        wasm-validate "$work/source-proof-pipeline-id.wasm.o"
        "$cli" wasm32 --link-objects check_selfhost_id \
            --object "caller=$work/source-proof-id-caller.wasm.o" \
            --object "id=$work/source-proof-pipeline-id.wasm.o" \
            > "$work/source-proof-pipeline-id-caller.wasm"
        test "$(wasm-interp "$work/source-proof-pipeline-id-caller.wasm" -r check_selfhost_id)" = \
            'check_selfhost_id() => i32:0'
        "$cli" wasm32-object selfhostId 'Nat->Nat@program' \
            --portable "p=$work/source-proof-dependent-pipeline.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/source-proof-dependent-pipeline-id.wasm.o"
        wasm-validate "$work/source-proof-dependent-pipeline-id.wasm.o"
        "$cli" wasm32 --link-objects check_selfhost_id \
            --object "caller=$work/source-proof-id-caller.wasm.o" \
            --object "id=$work/source-proof-dependent-pipeline-id.wasm.o" \
            > "$work/source-proof-dependent-pipeline-id-caller.wasm"
        test "$(wasm-interp "$work/source-proof-dependent-pipeline-id-caller.wasm" -r check_selfhost_id)" = \
            'check_selfhost_id() => i32:0'
        "$cli" x86_64-object unitStore program \
            --check-steps 100000000 --check-nodes 5000000 \
            < book/src/examples/program-unit-store.sigmal > "$work/unit-store.o"
        test -z "$("$llvm_nm" -u "$work/unit-store.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-unit-store-caller.c \
            "$work/unit-store.o" "$work/token-replay.o" \
            -o "$work/unit-store-caller"
        "$work/unit-store-caller"
        "$cli" x86_64-object unitLogProof program \
            --check-steps 100000000 --check-nodes 5000000 \
            < book/src/examples/program-unit-log-proof.sigmal \
            > "$work/unit-log-proof.o"
        test -z "$("$llvm_nm" -u "$work/unit-log-proof.o")"
        "$cc" -std=c11 -Wall -Wextra -Werror -DSIGMAL_PROOF_OUTPUT \
            compiler/tests/program-unit-store-caller.c \
            "$work/unit-store.o" "$work/token-replay.o" \
            "$work/unit-log-proof.o" \
            -o "$work/unit-log-proof-caller"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-source-raw-proof.c \
            "$work/source-check.o" -o "$work/source-raw-proof"
        printf 'id 24' | "$cli" eval book/src/examples/program-source-check-window.sigmal \
            --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
            > "$work/source-window-proof.cbor"
        cmp "$work/source-window-proof.cbor" "$work/source-proof-10.cbor"
        for n in 0 1 24 25; do
            "$work/unit-log-proof-caller" s "$n" > "$work/stored-source-$n.sigmal"
            "$work/unit-log-proof-caller" p "$n" > "$work/stored-proof-$n.cbor"
            "$work/source-raw-proof" < "$work/stored-source-$n.sigmal" \
                > "$work/stored-reference-$n.cbor"
            cmp "$work/stored-proof-$n.cbor" "$work/stored-reference-$n.cbor"
            "$cli" prove --portable "p=$work/stored-proof-$n.cbor" \
                < "$work/source-proof-import.sigmal" \
                > "$work/stored-replayed-$n.cbor"
        done
        for pair in 2:r 3:r 3:f 2:l 3:v 25:r 26:r; do
            n=${pair%%:*}
            shape=${pair#*:}
            "$work/unit-log-proof-caller" s "$n" "$shape" \
                > "$work/stored-source-$n-$shape.sigmal"
            "$work/unit-log-proof-caller" p "$n" "$shape" \
                > "$work/stored-proof-$n-$shape.cbor"
            "$work/source-raw-proof" < "$work/stored-source-$n-$shape.sigmal" \
                > "$work/stored-reference-$n-$shape.cbor"
            cmp "$work/stored-proof-$n-$shape.cbor" \
                "$work/stored-reference-$n-$shape.cbor"
            "$cli" prove --portable "p=$work/stored-proof-$n-$shape.cbor" \
                < "$work/source-proof-import.sigmal" \
                > "$work/stored-replayed-$n-$shape.cbor"
        done
        for pair in 0:n 1:n 1:a 25:a 25:z; do
            n=${pair%%:*}
            shape=${pair#*:}
            "$work/unit-log-proof-caller" s "$n" "$shape" \
                > "$work/stored-final-$n-$shape.sigmal"
            "$work/unit-log-proof-caller" p "$n" "$shape" \
                > "$work/stored-final-$n-$shape.cbor"
            "$work/source-raw-proof" < "$work/stored-final-$n-$shape.sigmal" \
                > "$work/stored-final-reference-$n-$shape.cbor"
            cmp "$work/stored-final-$n-$shape.cbor" \
                "$work/stored-final-reference-$n-$shape.cbor"
            "$cli" prove --portable "p=$work/stored-final-$n-$shape.cbor" \
                < "$work/source-proof-import.sigmal" \
                > "$work/stored-final-replayed-$n-$shape.cbor"
        done
        if cmp -s "$work/stored-proof-3-r.cbor" \
            "$work/stored-proof-3-f.cbor"; then
            exit 1
        fi
        "$work/unit-log-proof-caller" s 25 d > "$work/stored-distinct.sigmal"
        "$work/unit-log-proof-caller" p 25 d > "$work/stored-distinct.cbor"
        "$work/source-raw-proof" < "$work/stored-distinct.sigmal" \
            > "$work/stored-distinct-reference.cbor"
        cmp "$work/stored-distinct.cbor" \
            "$work/stored-distinct-reference.cbor"
        "$cli" prove --portable "p=$work/stored-distinct.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/stored-distinct-replayed.cbor"
        for value in 0 23 24 255 256 65535 65536 4294967295 \
            4294967296 18446744073709551615; do
            "$work/unit-log-proof-caller" s 1 "$value" \
                > "$work/stored-source-$value.sigmal"
            "$work/unit-log-proof-caller" p 1 "$value" \
                > "$work/stored-proof-$value.cbor"
            "$work/source-raw-proof" < "$work/stored-source-$value.sigmal" \
                > "$work/stored-reference-$value.cbor"
            cmp "$work/stored-proof-$value.cbor" \
                "$work/stored-reference-$value.cbor"
            "$cli" prove --portable "p=$work/stored-proof-$value.cbor" \
                < "$work/source-proof-import.sigmal" \
                > "$work/stored-replayed-$value.cbor"
        done
        "$work/unit-log-proof-caller" m 1 > "$work/stored-mutated.cbor"
        if cmp -s "$work/stored-mutated.cbor" "$work/stored-reference-1.cbor"; then
            exit 1
        fi
        "$cli" prove --portable "p=$work/stored-mutated.cbor" \
            < "$work/source-proof-import.sigmal" \
            > "$work/stored-mutated-replayed.cbor"
        "$cli" wasm32-object unitStore program \
            --check-steps 100000000 --check-nodes 5000000 \
            < book/src/examples/program-unit-store.sigmal > "$work/unit-store.wasm.o"
        wasm-validate "$work/unit-store.wasm.o"
        test -z "$("$llvm_nm" -u "$work/unit-store.wasm.o")"
        "$cli" wasm32-object unitLogProof program \
            --check-steps 100000000 --check-nodes 5000000 \
            < book/src/examples/program-unit-log-proof.sigmal \
            > "$work/unit-log-proof.wasm.o"
        wasm-validate "$work/unit-log-proof.wasm.o"
        test -z "$("$llvm_nm" -u "$work/unit-log-proof.wasm.o")"
        "${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 \
            -DSIGMAL_WASM -std=c11 -Wall -Wextra -Werror \
            -c compiler/tests/program-unit-store-caller.c \
            -o "$work/unit-store-caller.wasm.o"
        "$cli" wasm32 --link-objects check_unit_store,check_unit_log_proof \
            --object "caller=$work/unit-store-caller.wasm.o" \
            --object "resolver=$work/unit-store.wasm.o" \
            --object "scanner=$work/token-replay.wasm.o" \
            --object "proof=$work/unit-log-proof.wasm.o" \
            > "$work/unit-store-caller.wasm"
        test "$(wasm-interp "$work/unit-store-caller.wasm" -r check_unit_store)" = \
            'check_unit_store() => i32:0'
        test "$(wasm-interp "$work/unit-store-caller.wasm" -r check_unit_log_proof)" = \
            'check_unit_log_proof() => i32:0'
        "$cli" x86_64-object freeRetained retained \
            --unit free=book/src/examples/free.sigmal \
            < book/src/examples/program-free-retained.sigmal > "$work/free-retained.o"
        "$cc" -std=c11 -Wall -Wextra -Werror \
            compiler/tests/program-free-retained-caller.c "$work/free-retained.o" \
            -o "$work/free-retained-caller"
        "$work/free-retained-caller"
        "$cc" -std=c11 -Wall -Wextra -Werror compiler/tests/program-caller.c \
            "$work/reverse-program.o" "$work/list-length-program.o" \
            "$work/word-nat-result.o" "$work/list-wide-nat.o" "$work/word-program.o" \
            "$work/fallible-count.o" \
            "$work/two-word-program.o" \
            "$work/first-byte-program.o" \
            "$work/copy-program.o" "$work/escape-program.o" \
            "$work/tidy-program.o" "$work/choice-program.o" \
            "$work/option-program.o" "$work/filter-program.o" \
            "$work/fields-program.o" "$work/scalar-variant-program.o" \
            "$work/float-program.o" "$work/tree-program.o" \
            "$work/function-child-program.o" \
            "$work/record-function-child-program.o" \
            "$work/record-direct-child-program.o" \
            "$work/record-grouped-children-program.o" \
            "$work/record-grouped-function-program.o" \
            "$work/free-reverse-program.o" \
            "$work/free-bind-program.o" \
            "$work/free-replay-program.o" \
            "$work/decrease-program.o" \
            "$work/byte-value-program.o" \
            "$work/byte-bound-program.o" \
            "$work/result-program.o" \
            "$work/result-error-program.o" \
            "$work/tree-shared-program.o" "$work/tree-right-program.o" \
            "$work/record-choice-program.o" "$work/share-scalar-program.o" \
            "$work/type-constructor-program.o" \
            "$work/constructor-program.o" "$work/constructor-key-program.o" \
            "$work/share-branch-program.o" "$work/share-scalar-branch-program.o" \
            "$work/stop-at-zero-program.o" \
            "$work/stop-specialized-program.o" \
            "$work/stop-nested-program.o" \
            "$work/stop-nested-scalar-program.o" \
            "$work/share-older-env-program.o" "$work/nat-length-program.o" \
            "$work/nat-closed-program.o" "$work/nat-wide-program.o" \
            "$work/state-fold-program.o" \
            "$work/word-nat-lookalike.o" \
            "$work/vec-first-program.o" "$work/vec-roundtrip-program.o" \
            "$work/vec-nonempty-program.o" \
            -o "$work/reverse-program"
        "$work/reverse-program"
        ;;
esac
. ./compiler/tests/division.sh
division_objects
check_division
"$cli" wasm32 pick 1 > "$work/pick.wasm" <<'EOF'
&{ ... } = .machine;
choose = \ (x : U32) -> U8 = ^ eqWord x 0 { False => 128; True => 255; };
\ (n : U32) -> U32 = widen (choose n)
EOF
test "$(wasm-interp "$work/pick.wasm" -r pick -a i32:0)" = 'pick(i32:0) => i32:255'
test "$(wasm-interp "$work/pick.wasm" -r pick -a i32:1)" = 'pick(i32:1) => i32:128'
# llc supplies the symbol-free and wrong-width fixtures for the object checks.
llvm_bin=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
case $(uname -s):$(uname -m) in
    Linux:x86_64)
        # Give this test an accessor to the private literal without exporting it in the compiler.
        "$cli" x86_64-ir byteLabel program \
            < book/src/examples/program-byte-string-value.sigmal > "$work/literal-overlap.ll"
        literal=$(sed -n 's/.*ptrtoint ptr \(@sigmal\.program\.literal[0-9][0-9]*\) to i64.*/\1/p' \
            "$work/literal-overlap.ll" | sed -n '1p')
        test -n "$literal"
        printf '\ndefine ptr @literal_address() {\nentry:\n  ret ptr %s\n}\n' "$literal" \
            >> "$work/literal-overlap.ll"
        "$llvm_bin/llc" -filetype=obj -o "$work/literal-overlap.o" \
            "$work/literal-overlap.ll"
        "$cc" -no-pie -std=c11 -Wall -Wextra -Werror -x c - -x none \
            "$work/literal-overlap.o" -o "$work/literal-overlap" <<'EOF'
#include <stddef.h>
#include <stdint.h>
#include <string.h>
extern int byteLabel(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                     uint64_t *, size_t);
extern const uint8_t *literal_address(void);
int main(void) {
    const uint8_t expected[] = {0, 255, 'd', 'a', 't', 'a', '\n'};
    const uint8_t *literal = literal_address();
    uint8_t input = 'A', output[8] = {0xa5};
    uint64_t scratch[16384];
    size_t length = 99;
    if (memcmp(literal, expected, sizeof expected)) return 1;
    if (byteLabel(&input, 0, (uint8_t *)literal, 0, &length,
                  scratch, 16384) != 0 || length != 0) return 2;
    length = 99;
    if (byteLabel(&input, 1, (uint8_t *)literal, 7, &length,
                  scratch, 16384) != 2 || length != 99) return 3;
    if (byteLabel(&input, 1, output, 8, (size_t *)(void *)literal,
                  scratch, 16384) != 2 || output[0] != 0xa5) return 4;
    if (memcmp(literal, expected, sizeof expected)) return 5;
    if (byteLabel(&input, 1, output, 8, &length,
                  scratch, 16384) != 0 || length != sizeof expected ||
        memcmp(output, expected, sizeof expected)) return 6;
    return 0;
}
EOF
        "$work/literal-overlap"
        {
            printf '%s' '&{ List; bytes; } = .std.core; &{ U8; } = .machine; \ (xs : List U8) -> List U8 = ^ xs { Nil => bytes.toList b"'
            awk 'BEGIN { for (i = 0; i < 1024; i++) printf "A" }'
            printf '%s\n' '"; Cons _ _ => xs; }'
        } > "$work/long-literal.sigmal"
        "$cli" x86_64-ir longLiteral program \
            < "$work/long-literal.sigmal" > "$work/long-literal.ll"
        "$llvm_bin/llc" -filetype=obj -o "$work/long-literal.o" \
            "$work/long-literal.ll"
        "$cc" -no-pie -std=c11 -Wall -Wextra -Werror -x c - -x none \
            "$work/long-literal.o" -o "$work/long-literal" <<'EOF'
#include <stddef.h>
#include <stdint.h>
extern int longLiteral(const uint8_t *, size_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);
static uint64_t scratch[8192];
int main(void) {
    uint8_t input = 0, output[1024];
    size_t length = 99;
    for (size_t i = 0; i < sizeof output; i++) output[i] = 0xa5;
    if (longLiteral(&input, 0, output, sizeof output, &length,
                    scratch, 1) != 2 || length != 99) return 1;
    for (size_t i = 0; i < sizeof output; i++) if (output[i] != 0xa5) return 2;
    if (longLiteral(&input, 0, output, sizeof output, &length,
                    scratch, 8192) != 0 || length != sizeof output) return 3;
    for (size_t i = 0; i < sizeof output; i++) if (output[i] != 'A') return 4;
    return 0;
}
EOF
        "$work/long-literal"
        ;;
esac
printf '%s\n' '!<arch>' > "$work/empty.a"
for t in wasm32 x86_64 aarch64; do
    case $t in
        wasm32) arch=wasm32-unknown-unknown; wrong=wasm64-unknown-unknown ;;
        x86_64) arch=x86_64-unknown-linux-musl; wrong=i386-unknown-linux-musl ;;
        aarch64) arch=aarch64-none-elf; wrong=x86_64-unknown-linux-musl ;;
    esac
    "$llvm_bin/llc" -filetype=obj -mtriple="$arch" -o "$work/empty.o" </dev/null
    "$llvm_bin/llc" -filetype=obj -mtriple="$wrong" -o "$work/wrong.o" </dev/null
    "$cli" "$t-object" other 0 < book/src/examples/answer.sigmal > "$work/other.o"
    link_with_extra_object() {
        extra=$1
        shift
        PATH=/nonexistent "$cli" "$t" answer 0 --import-u32 other --object "provider=$work/other.o" \
            --object "@extra=$extra" "$@" < book/src/examples/return-word.sigmal
    }
    link_with_extra_object "$work/empty.o" > "$work/with-empty.$t"
    size=$(wc -c < "$work/with-empty.$t" | awk '{ print $1 }')
    link_with_extra_object "$work/empty.o" --max-link-bytes "$size" > "$work/exact"
    cmp "$work/with-empty.$t" "$work/exact"
    if link_with_extra_object "$work/empty.o" --max-link-bytes "$((size - 1))" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
    test ! -s "$work/unexpected"
    grep -q 'output byte limit' "$work/diag"
    for f in "$work/absent.o" "$work/empty.a" "$work/wrong.o" "$work/with-empty.$t"; do
        if link_with_extra_object "$f" > "$work/unexpected" 2> "$work/diag"; then echo "unexpected success $t $f"; exit 1; fi
        test ! -s "$work/unexpected"
        grep -q '@extra' "$work/diag"
    done
    "$cli" "$t-object" unused 0 < book/src/examples/answer.sigmal > "$work/unused.o"
    "$llvm_bin/llvm-ar" --format=gnu rcs "$work/helpers.a" "$work/other.o" "$work/unused.o"
    link_helper() {
        first_input=$1
        shift
        PATH=/nonexistent "$cli" "$t" answer 0 --import-u32 other --object "helper=$first_input" "$@" \
            < book/src/examples/return-word.sigmal
    }
    link_helper "$work/other.o" > "$work/direct.$t"
    link_helper "$work/helpers.a" > "$work/archived.$t"
    cmp "$work/direct.$t" "$work/archived.$t"
    if [ "$t" = x86_64 ]; then
        "$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/unused-call.o" <<'EOF'
__attribute__((visibility("hidden"))) extern unsigned missing(void);
unsigned unused(void) { return missing(); }
EOF
        "$llvm_bin/llvm-ar" --format=gnu rcs "$work/unused-call.a" "$work/other.o" "$work/unused-call.o"
        link_helper "$work/unused-call.a" > "$work/with-unused-call.so"
        cmp "$work/direct.$t" "$work/with-unused-call.so"
        cp "$work/unused.o" "$work/same.o"
        "$llvm_bin/llvm-ar" --format=gnu rcs "$work/dup-unused.a" "$work/other.o" "$work/same.o"
        "$llvm_bin/llvm-ar" --format=gnu qs "$work/dup-unused.a" "$work/same.o"
        link_helper "$work/dup-unused.a" > "$work/with-dup-unused.so"
        cmp "$work/direct.$t" "$work/with-dup-unused.so"
        cp "$work/other.o" "$work/selected.o"
        "$llvm_bin/llvm-ar" --format=gnu rcs "$work/dup-selected.a" "$work/selected.o"
        "$llvm_bin/llvm-ar" --format=gnu qs "$work/dup-selected.a" "$work/selected.o"
        if link_helper "$work/dup-selected.a" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
        test ! -s "$work/unexpected"
        grep -Fq 'selected archive member has a repeated name' "$work/diag"
        "$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/other-call.o" <<'EOF'
__attribute__((visibility("hidden"))) extern unsigned bad(void);
unsigned other(void) { return bad(); }
EOF
        "$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/bad-data.o" <<'EOF'
unsigned bad = 7;
EOF
        "$llvm_bin/llvm-ar" --format=gnu rcs "$work/call-data.a" "$work/other-call.o" "$work/bad-data.o"
        if link_helper "$work/call-data.a" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
        test ! -s "$work/unexpected"
        grep -Fq 'expected a function definition for bad' "$work/diag"
        "$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/other-start-section.o" <<'EOF'
__attribute__((section("mytext"))) unsigned helper(void) { return 7; }
__attribute__((visibility("hidden"))) extern unsigned __start_mytext(void);
unsigned other(void) { return __start_mytext(); }
EOF
        "$llvm_bin/llvm-ar" --format=gnu rcs "$work/call-start-section.a" "$work/other-start-section.o"
        if link_helper "$work/call-start-section.a" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
        test ! -s "$work/unexpected"
        grep -Fq 'expected a function definition for __start_mytext' "$work/diag"
        "$cc" -c -x assembler - -o "$work/hidden-start.o" <<'EOF'
.globl _start
.hidden _start
.type _start, @function
_start:
  mov $60, %eax
  xor %edi, %edi
  syscall
EOF
        "$cli" x86_64-exe run 0 --import-u32 other --object "start=$work/hidden-start.o" \
            --object "helper=$work/helpers.a" < book/src/examples/return-word.sigmal > "$work/hidden-start.elf"
        test -s "$work/hidden-start.elf"
    fi
    printf '%s\n' '&{ U32; } = .machine; x : U32 = 43; x' |
        "$cli" "$t-object" other 0 > "$work/other43.o"
    "$llvm_bin/llvm-ar" --format=gnu rcs "$work/other43.a" "$work/other43.o"
    link_helper "$work/other43.o" > "$work/direct43.$t"
    if cmp "$work/direct.$t" "$work/direct43.$t" >/dev/null 2>&1; then exit 1; fi
    link_helper "$work/helpers.a" --object "second=$work/other43.a" > "$work/first.$t"
    cmp "$work/direct.$t" "$work/first.$t"
    link_helper "$work/other43.a" --object "second=$work/helpers.a" > "$work/second.$t"
    cmp "$work/direct43.$t" "$work/second.$t"
    "$llvm_bin/llvm-ar" --format=gnu rcsT "$work/thin.a" "$work/other.o"
    "$llvm_bin/llvm-ar" --format=gnu rcs "$work/wrong.a" "$work/wrong.o"
    if link_helper "$work/helpers.a" --object "second=$work/wrong.a" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
    test ! -s "$work/unexpected"
    grep -q 'second' "$work/diag"
    "$llvm_bin/llvm-ar" --format=gnu rcS "$work/unindexed.a" "$work/other.o"
    printf '%s\n' 'define i32 @other() { ret i32 42 }' |
        "$llvm_bin/llvm-as" -o "$work/helper.bc"
    "$llvm_bin/llvm-ar" --format=gnu rcs "$work/bitcode.a" "$work/helper.bc"
    for f in "$work/thin.a" "$work/wrong.a" "$work/unindexed.a" "$work/bitcode.a"; do
        if link_helper "$f" > "$work/unexpected" 2> "$work/diag"; then echo "unexpected archive success $t $f"; exit 1; fi
        test ! -s "$work/unexpected"
        grep -q 'helper' "$work/diag"
    done
    cp "$work/helpers.a" "$work/bad-index.a"
    # GNU ar stores the first member offset at bytes 72 through 75.
    printf '\000\000\000\010' | dd of="$work/bad-index.a" bs=1 seek=72 conv=notrunc 2>/dev/null
    if link_helper "$work/bad-index.a" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
    test ! -s "$work/unexpected"
    grep -Fq 'archive index names an unvalidated member' "$work/diag"
    link_with_extra_object "$work/empty.o" > "$work/again.$t"
    cmp "$work/with-empty.$t" "$work/again.$t"
done
echo 'Ordered in-memory archives selected the first definition on Wasm and both ELF targets.'
"$llvm_bin/llvm-mc" -triple=aarch64-none-elf -filetype=obj \
    -o "$work/aarch64-entry.o" book/src/examples/aarch64-linux-entry.S
"$cli" aarch64-exe answer 0 --object "entry=$work/aarch64-entry.o" \
    < book/src/examples/answer.sigmal > "$work/aarch64.elf"
"$llvm_bin/llvm-readobj" --file-headers --program-headers "$work/aarch64.elf" > "$work/aarch64-header"
grep -Fq 'Type: Executable' "$work/aarch64-header"
grep -Fq 'Machine: EM_AARCH64' "$work/aarch64-header"
if grep -Eq 'Type: PT_INTERP|Type: PT_DYNAMIC' "$work/aarch64-header"; then exit 1; fi
if "$cli" aarch64-exe answer 0 --object "entry=$work/wrong.o" \
    < book/src/examples/answer.sigmal > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
test ! -s "$work/unexpected"
grep -Fq 'entry' "$work/diag"
# A private variable cannot satisfy or mask the function from a second
# object. A global data definition would override the weak function.
"$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/weak.o" <<'EOF'
__attribute__((weak)) unsigned end(void) { return 42; }
EOF
"$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/private.o" <<'EOF'
static unsigned end = 7;
__asm__(".hidden end");
unsigned saved(void) { return end; }
EOF
"$cc" -std=c11 -ffreestanding -fPIC -c -x c - -o "$work/data.o" <<'EOF'
unsigned end = 7;
EOF
link_boundary() {
    "$cli" x86_64 probe 0 --import-u32 end --object "provider=$work/weak.o" \
        --object "extra=$1" < book/src/examples/return-word.sigmal
}
link_boundary "$work/private.o" > "$work/valid.so"
if link_boundary "$work/data.o" > "$work/unexpected" 2> "$work/diag"; then exit 1; fi
test ! -s "$work/unexpected"
grep -q 'expected a function definition for end' "$work/diag"
# A stateful C provider catches duplicate or eliminated calls.
"$cc" -std=c11 -fPIC -ffreestanding -c -x c - -o "$work/other.o" <<'EOF'
#include <stdint.h>
static uint32_t n;
uint32_t other(void) { return 42 + n++; }
uint32_t calls(void) { return n; }
EOF
for body in 'wrapAdd x x' '7'; do
    printf '%s\n' "&{ ... } = .machine; \\ (x : U32) -> U32 = $body" |
        "$cli" x86_64 answer 0 --import-u32 other --object "@provider=$work/other.o" > "$work/libanswer.so"
    readelf -d "$work/libanswer.so" > "$work/dependencies"
    if grep NEEDED "$work/dependencies"; then exit 1; fi
    "$cc" -std=c11 -Wall -Wextra -Werror -x c - -L"$work" -lanswer -o "$work/probe" <<'EOF'
#include <stdint.h>
extern uint32_t answer(void), calls(void);
int main(int argc, char **argv) {
    (void)argv;
    if (calls() != 0 || answer() != (argc == 1 ? 84u : 7u) || calls() != 1) return 1;
    return answer() != (argc == 1 ? 86u : 7u) || calls() != 2;
}
EOF
    if [ "$body" = 7 ]; then set -- ignore; else set --; fi
    LD_LIBRARY_PATH=$work "$work/probe" "$@"
done
. ./compiler/tests/scalars.sh
check_record_exports x86_64
check_flags x86_64
check_sample_calls x86_64
check_actions x86_64
check_record_exports wasm32
check_flags wasm32
check_sample_calls wasm32
check_actions wasm32
check_binary32
check_binary32_products
check_byte_arithmetic x86_64
check_byte_arithmetic wasm32
check_word_arithmetic
check_conversions
check_sample
check_add_pair
check_sat_add8
check_byte_fold_agreement
check_sat_add_i8
check_sat_add
check_scalar_bits
. ./compiler/tests/packet.sh
check_packet
src=book/src/examples/compare-words.sigmal
PATH=/nonexistent "$cli" wasm32 compare 2 < "$src" > "$work/compare.wasm"
wasm-validate "$work/compare.wasm"
words='0 1 2147483647 2147483648 4294967295'
for x in $words; do
    for y in $words; do
        if [ "$x" -lt "$y" ]; then expected=0
        elif [ "$x" -eq "$y" ]; then expected=1
        else expected=2
        fi
        result=$(wasm-interp "$work/compare.wasm" -r compare -a "i32:$x" -a "i32:$y")
        test "$result" = "compare(i32:$x, i32:$y) => i32:$expected"
    done
done
"$cli" x86_64 compare 2 < "$src" > "$work/libcompare.so"

src=book/src/examples/vector-lookup-word.sigmal
"$cli" wasm32 lookupWord 3 < "$src" > "$work/lookup.wasm"
wasm-validate "$work/lookup.wasm"
for flag in 0 1 4294967295; do
    if [ "$flag" = 0 ]; then expected=17; else expected=42; fi
    result=$(wasm-interp "$work/lookup.wasm" -r lookupWord -a "i32:$flag" -a i32:17 -a i32:42)
    test "$result" = "lookupWord(i32:$flag, i32:17, i32:42) => i32:$expected"
done
"$cli" x86_64 lookupWord 3 < "$src" > "$work/liblookup.so"
src=book/src/examples/list-choice.sigmal
"$cli" wasm32 lookupWord 3 < "$src" > "$work/list.wasm"
"$cli" x86_64 lookupWord 3 < "$src" > "$work/list.so"
cmp "$work/list.wasm" "$work/lookup.wasm"
cmp "$work/list.so" "$work/liblookup.so"

set -- --unit Add=book/src/examples/add-dictionary.sigmal --unit complex=book/src/examples/complex-arithmetic.sigmal
src=book/src/examples/complex-real.sigmal
"$cli" wasm32 complexReal 4 "$@" < "$src" > "$work/complex.wasm"
wasm-validate "$work/complex.wasm"
check_real_part() {
    result=$(wasm-interp "$work/complex.wasm" -r complexReal -a "i32:$1" -a "i32:$2" -a "i32:$3" -a "i32:$4")
    test "$result" = "complexReal(i32:$1, i32:$2, i32:$3, i32:$4) => i32:$5"
}
check_real_part 7 2 8 7 42
check_real_part 1 2 3 4 4294967291
check_real_part 4294967295 2147483648 2 1 2147483646
"$cli" x86_64 complexReal 4 "$@" < "$src" > "$work/libcomplex.so"

ex=book/src/examples
set -- --unit "Add=$ex/add-dictionary.sigmal" --unit "complexArithmetic=$ex/complex-arithmetic.sigmal" \
    --unit "integers=$ex/signed-arithmetic.sigmal" --unit "rationalOps=$ex/rational-operations.sigmal" \
    --unit "divide=$ex/complex-division.sigmal"
src=$ex/complex-coordinate.sigmal
"$cli" wasm32 coordinate 2 "$@" < "$src" > "$work/coordinate.wasm"
wasm-validate "$work/coordinate.wasm"
for inputs in 40:1:42 0:2147483648:0 4294967295:2:3; do
    a=${inputs%%:*}
    rest=${inputs#*:}
    b=${rest%:*}
    result=$(wasm-interp "$work/coordinate.wasm" -r coordinate -a "i32:$a" -a "i32:$b")
    test "$result" = "coordinate(i32:$a, i32:$b) => i32:${rest#*:}"
done
"$cli" x86_64 coordinate 2 "$@" < "$src" > "$work/libcoordinate.so"

set -- --unit vector=book/src/examples/vector-family.sigmal --unit left=book/src/examples/fold-left.sigmal
"$cli" wasm32 append 2 "$@" < book/src/examples/fold-digits.sigmal > "$work/digits.wasm"
wasm-validate "$work/digits.wasm"
for pair in 4:42 0:2 4294967295:4294967288; do
    input=${pair%:*}
    output=${pair#*:}
    result=$(wasm-interp "$work/digits.wasm" -r append -a "i32:$input" -a i32:2)
    test "$result" = "append(i32:$input, i32:2) => i32:$output"
done
"$cli" x86_64 append 2 "$@" < book/src/examples/fold-digits.sigmal > "$work/libdigits.so"
set -- "$@" --unit revInto=book/src/examples/vector-reverse.sigmal
"$cli" check "$@" < book/src/examples/vector-reverse-proof.sigmal
"$cli" wasm32 append 2 "$@" < book/src/examples/reverse-digits.sigmal > "$work/reversed.wasm"
"$cli" x86_64 append 2 "$@" < book/src/examples/reverse-digits.sigmal > "$work/reversed.so"
cmp "$work/digits.wasm" "$work/reversed.wasm"
cmp "$work/libdigits.so" "$work/reversed.so"

for src in book/src/examples/add-two.sigmal book/src/examples/list-add-two.sigmal book/src/examples/default-add.sigmal book/src/examples/checked-unpack.sigmal book/src/examples/counted-add.sigmal book/src/examples/injected-name.sigmal book/src/examples/rational-add.sigmal book/src/examples/tree-change.sigmal book/src/examples/stack-add-two.sigmal book/src/examples/packet-client.sigmal; do
    set --
    if [ "$src" = book/src/examples/stack-add-two.sigmal ]; then
        set -- --unit stack=book/src/examples/typed-stack.sigmal
        "$cli" check "$@" < book/src/examples/typed-stack-proof.sigmal
    elif [ "$src" = book/src/examples/packet-client.sigmal ]; then
        "$cli" prove-library < book/src/examples/packet-read.sigmal > "$work/read.cbor"
        set -- --unit read=book/src/examples/packet-read-claim.sigmal --evidence "read=$work/read.cbor"
    elif [ "$src" = book/src/examples/counted-add.sigmal ]; then
        set -- --unit naturals=book/src/examples/naturals.sigmal --unit gcd=book/src/examples/bounded-euclid.sigmal
    fi
    "$cli" wasm32 addTwo 1 "$@" < "$src" > "$work/add.wasm"
    wasm-validate "$work/add.wasm"
    for pair in 40:42 41:43 4294967295:1; do
        input=${pair%:*}
        output=${pair#*:}
        result=$(wasm-interp "$work/add.wasm" -r addTwo -a "i32:$input")
        test "$result" = "addTwo(i32:$input) => i32:$output"
    done
    "$cli" x86_64 addTwo 1 "$@" < "$src" > "$work/libadd.so"
    "$cc" -std=c11 -Wall -Wextra -Werror compiler/tests/call.c -L"$work" -ladd -lcompare -ldigits -lcomplex -lcoordinate -lpacket -llookup -o "$work/call"
    LD_LIBRARY_PATH=$work${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH} "$work/call"
done
if [ "$features" = cli,llvm,llvm-uefi ]; then
    sh compiler/tests/windows.sh "$cli" "$work" "$llvm_bin"
fi
echo 'Rust, C, Wasm, x86-64 ELF and optional PE checks passed.'
