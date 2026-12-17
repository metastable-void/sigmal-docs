#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Boot a U32 -> U32 entry on stdin and optional dependencies.
set -eu

usage() {
    echo 'usage: sh compiler/run-guest.sh ir|wasm32|x86_64 [kernel] [--unit KEY=PATH]...' >&2
    exit 2
}

root=${CARGO_TARGET_DIR:-target}
bare=x86_64-unknown-none/release
case ${1-} in
    ir)
        ram=16
        image=$root/minimal/$bare/sigmal-kernel ;;
    wasm32|x86_64)
        ram=${SIGMAL_GUEST_RAM_MIB-128}
        image=$root/$bare/sigmal-kernel
        selected=${SIGMAL_GUEST_TARGET-both}
        if [ "$selected" != both ]; then image=$image-$selected; fi
        if [ "$ram" != 128 ]; then image=$image-${ram}M; fi ;;
    *) usage ;;
esac
format=$1
shift
if [ "$#" -gt 0 ] && [ "$1" != --unit ]; then
    image=${1:-$image}
    shift
fi
if [ ! -r "$image" ]; then
    echo "missing guest image $image" >&2
    exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-input.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# A single extra byte lets the guest reject oversized input without truncation.
copy_source() {
    # Preserve an existing key header even if the source is empty.
    dd bs=1 count=4097 conv=notrunc 2> "$work/error" || { cat "$work/error" >&2; exit 1; }
}

# Pass only generated ASCII names to QEMU. Each item starts with its
# UTF-8 key and a NUL, followed by the original source bytes.
left=$#
while [ "$left" -gt 0 ]; do
    [ "$1" = --unit ] && [ "$left" -ge 2 ] || usage
    case $2 in
        =*) usage ;;
        ?*=?*) ;;
        *) usage ;;
    esac
    key=${2%%=*}
    path=${2#*=}
    shift 2
    left=$((left - 2))
    printf '%s\000' "$key" > "$work/unit$left"
    copy_source < "$path" >> "$work/unit$left"
    set -- "$@" -fw_cfg "name=opt/sigmal/unit/$left,file=$work/unit$left"
done

copy_source > "$work/source"
if [ ! -s "$work/source" ]; then
    echo 'empty boot source' >&2
    exit 1
fi
status=0
timeout 60 qemu-system-x86_64 -accel tcg -cpu qemu64 -m "${ram}M" -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$image" \
    -fw_cfg "name=opt/sigmal/$format,file=$work/source" "$@" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon "file:$work/log" \
    -chardev "file,id=result,path=$work/output" -device isa-debugcon,iobase=0x580,chardev=result \
    || status=$?
if [ "$status" -ne 85 ] || [ ! -s "$work/output" ]; then
    if [ -s "$work/log" ]; then cat "$work/log" >&2; fi
    echo "guest compilation failed (QEMU status $status)" >&2
    exit 1
fi
cat "$work/output"
