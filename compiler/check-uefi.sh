#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run after SIGMAL_GUEST_TARGET=uefi sh compiler/check-guest.sh.
set -eu
export SIGMAL_GUEST_TARGET=uefi
. ./compiler/tests/guest/cli.sh
if [ ! -f "$guest_image.host" ] || ! grep -Fxq "$host" "$guest_image.host"; then
    echo "Rebuild the EFI kernel for $host with SIGMAL_GUEST_TARGET=uefi sh compiler/check-guest.sh ${1-}" >&2
    exit 1
fi
. ./compiler/tests/guest/ovmf.sh

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-uefi.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd)
src=book/src/examples/firmware-status.sigmal
ovmf_prepare
cp book/src/examples/firmware-parent.rs "$work/"

boot() {
    expected=$1
    shift
    sh compiler/run-guest.sh x86_64-exe run 'U64->U64' "$guest_image" --startup uefi "$@" > "$work/child.efi"
    if [ "$#" -gt 0 ]; then
        ovmf_build --cfg console_child "$work/firmware-parent.rs"
    else
        ovmf_build "$work/firmware-parent.rs"
    fi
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

src=book/src/examples/firmware-console.sigmal
boot 85 --callback 'outputChar=U32->U64' < "$src"
PATH=/nonexistent "$cli" x86_64-exe run 'U64->U64' --startup uefi \
    --callback 'outputChar=U32->U64' < "$src" > "$work/host.efi"
cmp "$work/child.efi" "$work/host.efi"
# OVMF sends boot messages to the same port. Require the complete final line.
printf 'Sigmal42\r\n' > "$work/expected"
tail -c 10 "$work/console" | cmp - "$work/expected"
echo 'The guest-built application wrote Sigmal42 through ConOut and returned EFI_SUCCESS.'
