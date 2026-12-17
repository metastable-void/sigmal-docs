#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run after SIGMAL_GUEST_TARGET=uefi sh compiler/check-guest.sh.
set -eu
: "${OVMF_CODE:?select a matching OVMF firmware image}"
: "${OVMF_VARS:?select its variable store template}"
: "${R_EFI_DIR:?point to the unpacked r-efi 5.3.0 crate}"

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-uefi.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd)
cli=${CARGO_TARGET_DIR:-target}/x86_64-unknown-linux-gnu/release/sigmalc
src=book/src/examples/firmware-status.sigmal
export SIGMAL_GUEST_TARGET=uefi
mkdir -p "$work/boot/EFI/BOOT"
cp book/src/examples/firmware-parent.rs "$work/"
cp "$OVMF_CODE" "$work/code.fd"
rustc --edition=2018 --target x86_64-unknown-uefi --crate-name r_efi \
    --crate-type rlib "$R_EFI_DIR/src/lib.rs" -o "$work/libr_efi.rlib"

boot() {
    expected=$1
    sh compiler/run-guest.sh x86_64-exe run 'U64->U64' --startup uefi > "$work/child.efi"
    rustc --edition=2024 --target x86_64-unknown-uefi -C opt-level=s -C panic=abort \
        --extern "r_efi=$work/libr_efi.rlib" "$work/firmware-parent.rs" \
        -o "$work/boot/EFI/BOOT/BOOTX64.EFI"
    cp "$OVMF_VARS" "$work/vars.fd"
    status=0
    (
        cd "$work"
        timeout 45 qemu-system-x86_64 -machine q35,accel=tcg -m 128M \
            -display none -serial none -monitor none -nic none -no-reboot \
            -drive if=pflash,format=raw,readonly=on,file=code.fd \
            -drive if=pflash,format=raw,file=vars.fd -drive format=raw,file=fat:rw:boot \
            -device isa-debug-exit,iobase=0xf4,iosize=4
    ) || status=$?
    if [ "$status" != "$expected" ]; then
        echo "expected OVMF test status $expected, got $status" >&2
        exit 1
    fi
}

boot 85 < "$src"
# The embedded driver must ignore host paths, environment flags and timestamps.
PATH=/nonexistent LINK=/out:other _LINK_=other.obj SOURCE_DATE_EPOCH=bad \
    LLD_REPRODUCE="$work/repro.tar" "$cli" x86_64-exe run 'U64->U64' --startup uefi \
    < "$src" > "$work/host.efi"
test ! -e "$work/repro.tar"
cmp "$work/child.efi" "$work/host.efi"
# Changing only the comparison must let the child load but change its status.
sed 's/2049_4249/2049_4248/' "$src" > "$work/wrong.sigmal"
boot 25 < "$work/wrong.sigmal"
echo 'OVMF ran both guest-built EFI applications. Only the correct signature returned EFI_ABORTED.'
