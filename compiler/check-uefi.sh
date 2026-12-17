#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run after SIGMAL_GUEST_TARGET=uefi sh compiler/check-guest.sh.
set -eu
. ./compiler/tests/guest/ovmf.sh

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-uefi.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd)
cli=${CARGO_TARGET_DIR:-target}/x86_64-unknown-linux-gnu/release/sigmalc
src=book/src/examples/firmware-status.sigmal
export SIGMAL_GUEST_TARGET=uefi
ovmf_prepare
cp book/src/examples/firmware-parent.rs "$work/"

boot() {
    expected=$1
    sh compiler/run-guest.sh x86_64-exe run 'U64->U64' --startup uefi > "$work/child.efi"
    ovmf_build "$work/firmware-parent.rs"
    status=0
    ovmf_boot 128 || status=$?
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
