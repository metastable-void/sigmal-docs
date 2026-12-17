#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run after check-minimal.sh, or pass a trusted image from check-guest.sh.
set -eu
. ./compiler/tests/guest/ovmf.sh

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-loader.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 1 ]; then
    echo 'usage: sh compiler/check-loader.sh [compiler-kernel]' >&2
    exit 2
fi
image=${1-${CARGO_TARGET_DIR:-target}/minimal/x86_64-unknown-none/release/sigmal-kernel}
case $image in /*) SIGMAL_KERNEL=$image ;; *) SIGMAL_KERNEL=$PWD/$image ;; esac
export SIGMAL_KERNEL
ovmf_prepare
ovmf_build --cfg stale_key compiler/tests/guest/loader.rs
status=0
ovmf_boot 384 || status=$?
cat "$work/log"
test "$status" -eq 85
grep -Fxq 'Refreshing the UEFI memory map' "$work/log"
grep -Fxq 'Left UEFI boot services' "$work/log"
export SIGMAL_GUEST_BOOT=ovmf
if grep -Fxq 'Sigmal bare Rust guest' "$work/log"; then
    grep -Fxq 'Vector proof replayed' "$work/log"
    grep -Fxq 'Payload sum is 42' "$work/log"
    examples=book/src/examples
    for boot in pvh ovmf; do
        SIGMAL_GUEST_BOOT=$boot sh compiler/run-guest.sh prove "$image" \
            < "$examples/closed-identity.sigmal" > "$work/$boot.proof"
    done
    cmp "$work/pvh.proof" "$work/ovmf.proof"
    sh compiler/run-guest.sh replay "$examples/identity-claim.sigmal" "$image" < "$work/pvh.proof"
    echo 'Both boot paths produced the same proof. The UEFI guest replayed it.'
else
    grep -Fxq 'Sigmal kernel ready' "$work/log"
    grep -Fxq 'Rust and C replayed identity, list, predecessor, vector and record proofs' "$work/log"
    grep -Eq '^(Native addTwo\(40\) returned 42 in the guest|Rust and C linked Wasm and rejected x86_64)$' "$work/log"
fi

# Send a new request after a normal handoff. Its reply has a separate port.
printf '.machine.wrapAdd 7\n' | sh compiler/run-guest.sh ir "$image" > "$work/plus.ll"
grep -Fq 'add i32 7, %arg0' "$work/plus.ll"
if printf 'missing\n' | sh compiler/run-guest.sh ir "$image" > "$work/bad" 2> "$work/error"; then
    exit 1
fi
test ! -s "$work/bad"
grep -Fq 'unbound name "missing"' "$work/error"
echo 'The firmware-booted kernel compiled a new function and rejected an unbound name.'

if grep -Eq '^Rust and C (agree on Wasm and ELF|linked Wasm and rejected x86_64)$' "$work/log"; then
    sh compiler/run-guest.sh wasm32 "$image" < book/src/examples/add-two.sigmal > "$work/add.wasm"
    result=$(wasm-interp "$work/add.wasm" -r apply -a i32:40)
    test "$result" = 'apply(i32:40) => i32:42'
    echo 'The guest-built Wasm function returned 42 for input 40.'
fi

if grep -Fxq 'Native addTwo(40) returned 42 in the guest' "$work/log"; then
    sh compiler/run-guest.sh x86_64-exe run 0 "$image" --startup qemu-pvh --call-u32 emitByte/1 \
        < book/src/examples/greeting.sigmal > "$work/greet.elf"
    status=0
    timeout 30 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
        -nodefaults -nic none -display none -no-reboot -kernel "$work/greet.elf" \
        -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio > "$work/greeting" || status=$?
    test "$status" -eq 85
    printf 'OK\n' | cmp - "$work/greeting"
    echo 'A fresh VM booted the linked program. It printed OK and returned 42.'
fi
