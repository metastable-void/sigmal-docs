#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Boot a previously built image with a single U32 -> U32 unit on stdin.
set -eu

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
    *) echo "usage: sh compiler/run-guest.sh ir|wasm32|x86_64 [kernel]" >&2; exit 2 ;;
esac
image=${2:-$image}
if [ ! -r "$image" ]; then
    echo "missing guest image $image" >&2
    exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-input.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# A single extra byte lets the guest reject oversized input without truncation.
dd bs=1 count=4097 of="$work/source" 2> "$work/error" || { cat "$work/error" >&2; exit 1; }
if [ ! -s "$work/source" ]; then
    echo 'empty boot source' >&2
    exit 1
fi
status=0
timeout 60 qemu-system-x86_64 -accel tcg -cpu qemu64 -m "${ram}M" -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$image" \
    -fw_cfg "name=opt/sigmal/$1,file=$work/source" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon "file:$work/log" \
    -chardev "file,id=result,path=$work/output" -device isa-debugcon,iobase=0x580,chardev=result \
    || status=$?
if [ "$status" -ne 85 ] || [ ! -s "$work/output" ]; then
    if [ -s "$work/log" ]; then cat "$work/log" >&2; fi
    echo "guest compilation failed (QEMU status $status)" >&2
    exit 1
fi
cat "$work/output"
