#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
set -eu
cli=${1:?usage: list-output.sh SIGMALC WORK}
work=${2:?usage: list-output.sh SIGMALC WORK}
source=book/src/examples/list-byte-escape.sigmal
caller=book/src/examples/check-list-output.c
"$cli" x86_64-object escape list < "$source" > "$work/list-output.o"
"$cli" x86_64-object filterSuffix list < book/src/examples/list-byte-filter-suffix.sigmal \
    > "$work/list-filter.o"
"$cli" x86_64-object tidy list < book/src/examples/list-byte-tidy.sigmal \
    > "$work/list-tidy.o"
"$cli" x86_64-object mix list < book/src/examples/list-byte-state-fold.sigmal \
    > "$work/list-mix.o"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$caller" \
    "$work/list-output.o" "$work/list-filter.o" "$work/list-tidy.o" \
    "$work/list-mix.o" -o "$work/list-output"
"$work/list-output"
"$cli" wasm32-object escape list < "$source" > "$work/list-output-wasm.o"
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
    --object "filter=$work/list-filter-wasm.o" \
    --object "tidy=$work/list-tidy-wasm.o" \
    --object "mix=$work/list-mix-wasm.o" > "$work/list-output.wasm"
test "$(wasm-interp "$work/list-output.wasm" -r check_list_output)" = \
    'check_list_output() => i32:0'
"$cli" wasm32-object list 1 < book/src/examples/add-two.sigmal > "$work/list-name.o"
"$cli" wasm32 --link-objects list --object "entry=$work/list-name.o" > "$work/list-name.wasm"
test "$(wasm-interp "$work/list-name.wasm" -r list -a i32:3)" = 'list(i32:3) => i32:5'
