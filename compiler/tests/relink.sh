#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Each guest request starts with a fresh compiler and receives only its inputs.
set -eu
cli=$1
target=$2
kernel=${3-}
cc=${CC:-cc}
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-relink.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
examples=book/src/examples
build() (
    if [ -z "$kernel" ]; then
        "$cli" "$@"
    else
        fmt=$1 name=$2 spec=$3
        shift 3
        sh compiler/run-guest.sh "$fmt" "$name" "$spec" "$kernel" "$@"
    fi
)
reject() {
    reason=$1
    shift
    if build "$@" < /dev/null > "$work/bad" 2> "$work/err"; then
        echo "unexpected link for $*" >&2
        exit 1
    fi
    test ! -s "$work/bad"
    grep -Fq "$reason" "$work/err" || { cat "$work/err" >&2; exit 1; }
}

for n in 7 9 4294967295; do
    printf 'v : .machine.U32 = %s; v' "$n" |
        build "$target-object" other 0 > "$work/$n.o"
done
for n in 100 200; do
    printf 'n : .api.U32 = %s; n' "$n" > "$work/$n"
    build "$target-object" answer 0 --call-u32 other/0 --unit "bias=$work/$n" \
        --unit "api=$examples/revision-api.sigmal" --unit "entry=$examples/revision-entry.sigmal" \
        < "$examples/revision-answer.sigmal" > "$work/$n.o"
done

# Reuse the first entry with different foreign objects, including U32 maximum.
for pair in 100:7:107 200:9:209 100:9:109 100:4294967295:99; do
    bias=${pair%%:*}
    reply=${pair#*:}
    member=${reply%:*}
    expected=${reply#*:}
    "$cli" "$target" answer 0 --call-u32 other/0 --unit "bias=$work/$bias" \
        --unit "api=$examples/revision-api.sigmal" --unit "entry=$examples/revision-entry.sigmal" \
        --object "member.o=$work/$member.o" < "$examples/revision-answer.sigmal" > "$work/ref"
    size=$(wc -c < "$work/ref" | tr -d ' ')
    # A directory on stdin exposes an accidental read on Linux.
    build "$target" --link-objects answer --max-link-bytes "$size" \
        --object "part=$work/$bias.o" --object "part=$work/$member.o" \
        < "$work" > "$work/answer.$target"
    cmp "$work/ref" "$work/answer.$target"
    if [ "$target" = wasm32 ]; then
        result=$(wasm-interp "$work/answer.$target" -r answer)
        test "$result" = "answer() => i32:$expected"
    else
        "$cc" -std=c11 -Wall -Wextra -Werror -DEXPECTED="$expected" \
            -x c - -x none "$work/answer.$target" -o "$work/caller" <<'EOF'
#include <stdint.h>
extern uint32_t answer(void);
int main(void) { return answer() != EXPECTED; }
EOF
        "$work/caller"
    fi
done
# Link the saved caller and two different replies into independent kernels.
# Both results fit the seven exit bits that the QEMU host can observe.
if [ "$target" = x86_64 ] && [ -n "$kernel" ]; then
    "$cc" -Drun=answer -c compiler/native/qemu-pvh.S -o "$work/boot.o"
    for pair in 7:107 4294967295:99; do
        member=${pair%:*}
        expected=${pair#*:}
        build x86_64-exe --link-objects answer --object "entry=$work/100.o" \
            --object "member=$work/$member.o" --object "startup=$work/boot.o" > "$work/image"
        status=0
        timeout 15 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
            -nodefaults -nic none -display none -no-reboot -kernel "$work/image" \
            -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
        test "$status" -eq "$((expected * 2 + 1))"
    done
    echo 'Booted both saved links. The QEMU exit codes matched 107 and 99.'
fi
set -- --object "entry=$work/100.o" --object "member=$work/9.o"
reject 'output byte limit' "$target" --link-objects answer "$@" --max-link-bytes "$((size - 1))"
reject 'does not define an export named answer' "$target" --link-objects answer \
    --object "member=$work/9.o" --object "entry=$work/100.o"
reject 'does not define an export named other' "$target" --link-objects answer,other "$@"
reject 'duplicate export name' "$target" --link-objects answer,answer "$@"
reject 'requires an entry object' "$target" --link-objects answer
reject 'only objects' "$target" --link-objects answer "$@" --call-u32 other/0
if [ -z "$kernel" ]; then
    reject 'no source units' "$target" --link-objects answer "$@" --unit "extra=$work/missing"
    reject 'no source units or check allowances' "$target" --link-objects answer "$@" --check-nodes 5
    reject 'requires a linked output' "$target-object" --link-objects answer "$@"
fi
echo "Saved links on $target matched direct builds and returned 107, 209, 109 and 99."
