#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# On x86-64 Linux, compare complete artifacts for the book's three snapshots.
set -eu
case $#:${1-} in
    0:|1:--guest) ;;
    *) echo 'usage: sh compiler/tests/snapshot.sh [--guest]' >&2; exit 2 ;;
esac
bin=$(CDPATH='' cd "${CARGO_TARGET_DIR:-target}/release" && pwd)
cli=$bin/sigmalc
cc=${CC:-cc}
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-snapshot.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd)
mkdir "$work/db" "$work/files"
"$cc" -std=c11 -Wall -Wextra -Werror -Icompiler/c-api book/src/examples/compile-sqlite.c \
    "$bin/libsigmal_c_api.a" -lsqlite3 -lm -ldl -lpthread -static-libgcc -o "$work/build"
(
    cd "$work/db"
    PATH=/nonexistent "$work/build"
)
(
    cd "$work/files"
    printf '%s' '.impl' > entry
    printf '%s' '.machine.U32' > word
    printf '%s' '\ (x : .word) -> .word = x' > impl
    export LLD_VERSION=ambient LLD_REPRODUCE=ambient.tar
    "$cli" wasm32 id32 1 --unit word=word --unit impl=impl < entry > B.wasm
    "$cli" x86_64 id32 1 --unit impl=impl --unit word=word < entry > B.so
    test ! -e ambient.tar
)

for ext in wasm so; do
    cmp "$work/db/A.$ext" "$work/files/B.$ext"
    cmp "$work/db/A.$ext" "$work/db/retry.$ext"
    if [ "$#" -eq 1 ]; then
        target=wasm32
        if [ "$ext" = so ]; then target=x86_64; fi
        sh compiler/run-guest.sh "$target" id32 1 --unit "word=$work/files/word" \
            --unit "impl=$work/files/impl" < "$work/files/entry" > "$work/guest.$ext"
        cmp "$work/db/A.$ext" "$work/guest.$ext"
    fi
done
for image in db/A files/B db/C; do
    want=17
    if [ "$image" = db/C ]; then want=0; fi
    test "$(wasm-interp "$work/$image.wasm" -r id32 -a i32:17)" = "id32(i32:17) => i32:$want"
    "$cc" -std=c11 -Wall -Wextra -Werror -DEXPECTED="$want" -x c - -x none \
        "$work/$image.so" -o "$work/caller" <<'EOF'
#include <stdint.h>
extern uint32_t id32(uint32_t);
int main(void) { return id32(17) != EXPECTED; }
EOF
    "$work/caller"
    printf '%s returned %s on x86-64 and Wasm.\n' "$image" "$want"
done
echo 'The SQLite, file and restored builds match byte for byte on each target.'
