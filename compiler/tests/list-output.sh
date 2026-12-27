#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
set -eu
cli=${1:?usage: list-output.sh SIGMALC WORK}
work=${2:?usage: list-output.sh SIGMALC WORK}
source=book/src/examples/list-byte-escape.sigmal
caller=book/src/examples/check-list-output.c
"$cli" x86_64-object escape list < "$source" > "$work/list-output.o"
"$cli" x86_64-object copyBytes list < book/src/examples/list-byte-identity.sigmal \
    > "$work/list-identity.o"
"$cli" x86_64-object filterSuffix list < book/src/examples/list-byte-filter-suffix.sigmal \
    > "$work/list-filter.o"
"$cli" x86_64-object tidy list < book/src/examples/list-byte-tidy.sigmal \
    > "$work/list-tidy.o"
"$cli" x86_64-object mix list < book/src/examples/list-byte-state-fold.sigmal \
    > "$work/list-mix.o"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$caller" \
    "$work/list-output.o" "$work/list-identity.o" "$work/list-filter.o" "$work/list-tidy.o" \
    "$work/list-mix.o" -o "$work/list-output"
"$work/list-output"
"$cli" wasm32-object escape list < "$source" > "$work/list-output-wasm.o"
"$cli" wasm32-object copyBytes list < book/src/examples/list-byte-identity.sigmal \
    > "$work/list-identity-wasm.o"
"$cli" wasm32-object filterSuffix list < book/src/examples/list-byte-filter-suffix.sigmal \
    > "$work/list-filter-wasm.o"
"$cli" wasm32-object tidy list < book/src/examples/list-byte-tidy.sigmal \
    > "$work/list-tidy-wasm.o"
"$cli" wasm32-object mix list < book/src/examples/list-byte-state-fold.sigmal \
    > "$work/list-mix-wasm.o"
"${CLANG:-clang}" --target=wasm32-unknown-unknown -ffreestanding -O2 -std=c11 \
    -Wall -Wextra -Werror -DTEST_WASM -c "$caller" -o "$work/list-output-caller.o"
"$cli" wasm32 --link-objects check_list_output \
    --object "caller=$work/list-output-caller.o" \
    --object "escape=$work/list-output-wasm.o" \
    --object "identity=$work/list-identity-wasm.o" \
    --object "filter=$work/list-filter-wasm.o" \
    --object "tidy=$work/list-tidy-wasm.o" \
    --object "mix=$work/list-mix-wasm.o" > "$work/list-output.wasm"
test "$(wasm-interp "$work/list-output.wasm" -r check_list_output)" = \
    'check_list_output() => i32:0'
"$cli" wasm32-object list 1 < book/src/examples/add-two.sigmal > "$work/list-name.o"
"$cli" wasm32 --link-objects list --object "entry=$work/list-name.o" > "$work/list-name.wasm"
test "$(wasm-interp "$work/list-name.wasm" -r list -a i32:3)" = 'list(i32:3) => i32:5'

case $(uname -s):$(uname -m) in
    Linux:x86_64)
        tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
        for entry in 'escape:list-byte-escape' \
                     'copyBytes:list-byte-identity' \
                     'filterSuffix:list-byte-filter-suffix' \
                     'tidy:list-byte-tidy' \
                     'mix:list-byte-state-fold'; do
            name=${entry%%:*}
            source=${entry#*:}
            "$cli" windows-x86_64-ir "$name" list \
                < "book/src/examples/$source.sigmal" > "$work/list-$name-win64.ll"
            "$cli" x86_64-ir "$name" list \
                < "book/src/examples/$source.sigmal" > "$work/list-$name-sysv.ll"
            cmp "$work/list-$name-win64.ll" "$work/list-$name-sysv.ll"
            sed 's/^define i32 @/define win64cc i32 @/' \
                "$work/list-$name-win64.ll" > "$work/list-$name-win64-host.ll"
            grep -Fq "define win64cc i32 @$name" "$work/list-$name-win64-host.ll"
            "$tools/llc" -filetype=obj -relocation-model=pic \
                -mtriple=x86_64-unknown-linux-gnu \
                "$work/list-$name-win64-host.ll" -o "$work/list-$name-win64-host.o"
        done
        "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -DTEST_WIN64_ABI \
            "$caller" "$work"/list-*-win64-host.o -o "$work/list-win64-host"
        "$work/list-win64-host"
        ;;
esac
