#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run from the workspace root on x86-64 Linux.
set -efu
. ./compiler/tests/guest/cli.sh

selected=${SIGMAL_GUEST_TARGET-both}
case $selected in
    both) backend=llvm ;;
    wasm32) backend=llvm-wasm; omitted=x86_64 ;;
    x86_64) backend=llvm-x86; omitted=wasm32 ;;
    uefi) selected=x86_64; backend=llvm-uefi; omitted=wasm32 ;;
    *) echo 'SIGMAL_GUEST_TARGET must be both, wasm32, x86_64 or uefi' >&2; exit 2 ;;
esac

# The boot directory maps one GiB in 2 MiB pages. The runtime replaces
# whole entries and reserves the top 32 MiB for mappings and headroom.
ram_mib=${SIGMAL_GUEST_RAM_MIB-128}
case $ram_mib in
    ''|0*|*[!0123456789]*|?????*) ram_mib=0 ;;
esac
if [ "$ram_mib" -le 32 ] || [ "$ram_mib" -gt 1024 ] || [ "$((ram_mib % 2))" -ne 0 ]; then
    echo 'SIGMAL_GUEST_RAM_MIB must be an even decimal integer from 34 through 1024 without leading zeros' >&2
    exit 2
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-guest.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd)
cc=${CC:-cc}
if [ "$host" = x86_64-unknown-linux-musl ]; then
    export CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER:-$cc}"
    "$cc" -E -x c - > /dev/null <<'EOF'
#include <features.h>
#ifdef __GLIBC__
#error "check-guest.sh --musl needs a musl C compiler. Set CC."
#endif
EOF
fi
. ./compiler/tests/option.sh
option_objects
. ./compiler/tests/ports.sh
port_objects
. ./compiler/tests/division.sh
division_objects
tools=$("${LLVM_CONFIG:-llvm-config-20}" --bindir)
guest=compiler/tests/guest
bare=x86_64-unknown-none

# The heap ends where the 28 MiB mapping window begins. Leave 4 MiB above it.
map_start=$(((ram_mib - 32) * 1024 * 1024))
printf 'const RAM: usize = %s << 20;\nconst MAP_START: usize = %s;\n' \
    "$ram_mib" "$map_start" > "$work/memory.rs"
printf 'ASSERT(ALIGN(_end, 4096) < %s, "guest kernel leaves no heap below the mapping window")\n' \
    "$map_start" > "$work/check.ld"

# Build the static CLI separately so the two hosts can compare results.
RUSTFLAGS="${RUSTFLAGS-} -Ctarget-feature=+crt-static -Crelocation-model=static" \
    cargo build --locked --offline --release --target "$host" -p sigmal --features "cli,$backend" --bin sigmalc
cargo build --locked --offline --release --target "$bare" -p sigmal -p sigmal-c-api --features "$backend" --lib
raw_archive=$target_dir/$bare/release/libsigmal_c_api.a
cksum "$raw_archive" > "$work/raw-archive-before"
sh compiler/prepare-bare-c-api.sh "$raw_archive"
cksum "$raw_archive" > "$work/raw-archive-after"
cmp "$work/raw-archive-before" "$work/raw-archive-after"
c_archive=${raw_archive%.a}-prepared.a
case $backend in
    llvm-x86|llvm-uefi) c_target=-DSIGMAL_TEST_X86 ;;
    *) c_target=-DSIGMAL_TEST_WASM ;;
esac
"$cc" -std=c11 -Wall -Wextra -Werror -O2 -static -no-pie -Icompiler/c-api \
    "$c_target" compiler/tests/guest/c-archive.c "$c_archive" \
    -ldl -lpthread -o "$work/c-archive"
"$work/c-archive"
"$cc" -std=c11 -Wall -Wextra -Werror -O2 -static -no-pie -Icompiler/c-api \
    "$c_target" -DSIGMAL_TEST_HOST_MATH compiler/tests/guest/c-archive.c \
    "$c_archive" -lm -ldl -lpthread \
    -o "$work/c-archive-math"
"$work/c-archive-math"
set -- --cfg "feature=\"$backend\""
if [ "$backend" = llvm-uefi ]; then set -- "$@" --cfg 'feature="llvm-x86"'; fi
WIRE_OBJECTS=$work rustc --edition=2024 -Dwarnings --target "$bare" --crate-type staticlib -Clto -Copt-level=2 \
    "$@" -Cpanic=abort -L "dependency=$target_dir/$bare/release" \
    --extern "sigmal=$target_dir/$bare/release/libsigmal.rlib" \
    --extern "sigmal_c_api=$target_dir/$bare/release/libsigmal_c_api.rlib" \
    "$guest/kernel.rs" -o "$work/kernel.a"

# Keep Rust's soft-float helpers private. The backend uses the hard-float
# ABI and must resolve its math calls against the selected C runtime.
"$tools/llvm-ar" p "$work/kernel.a" backend.o > "$work/backend.o"
"$tools/llvm-ar" d "$work/kernel.a" backend.o
# Pull each entry out of the archive and keep it visible to the C caller.
set --
for name in main host_call start_runtime sigmal_compile sigmal_replay \
    sigmal_proof_reference sigmal_replay_with sigmal_replay_resolved sigmal_build sigmal_build_calls \
    sigmal_build_operations sigmal_build_resolved sigmal_link_into sigmal_build_into \
    sigmal_build_scalars_into sigmal_build_typed_into sigmal_build_exports_into sigmal_build_bound_exports_into \
    sigmal_build_with_evidence_into sigmal_build_with_packages_into sigmal_build_with_interfaces_into sigmal_artifact_view \
    sigmal_artifact_release
do
    set -- "$@" -u "$name"
    printf '%s\n' "$name"
done > "$work/globals"
ld -r --force-group-allocation "$@" -o "$work/rust.o" "$work/kernel.a"
"$tools/llvm-objcopy" --keep-global-symbols="$work/globals" "$work/rust.o" "$work/private.o"
"$cc" -c -include compiler/native/boot.S -Dguest_mib="$ram_mib" "$guest/handoff.S" -o "$work/boot.o"
"$cc" -ffreestanding -Wall -Wextra -Werror -std=c11 -Icompiler/c-api \
    -c "$guest/caller.c" -o "$work/caller.o"
"$cc" -static -no-pie -s -Wl,--gc-sections -o "$work/kernel" \
    "$work/boot.o" "$work/caller.o" "$work/private.o" "$work/backend.o" "$work/check.ld"
for image in "$work/kernel" "$work/c-archive" "$work/c-archive-math" "$cli"; do
    readelf -ld "$image" > "$work/headers"
    if grep -E 'INTERP|NEEDED' "$work/headers"; then
        echo "unexpected dynamic dependency in $image" >&2
        exit 1
    fi
done
wc -c "$work/kernel"

status=0
# FAILED(2026-12-17): Debug output at 0x510 and 0x511 -> shadowed QEMU fw_cfg and stalled boot. Now: use 0x540 through 0x543 for the machine examples.
timeout 60 qemu-system-x86_64 -accel tcg -cpu max -m "${ram_mib}M" -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$work/kernel" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon "file:$work/log" \
    -chardev "file,id=wasm,path=$work/add.wasm" -device isa-debugcon,iobase=0xe8,chardev=wasm \
    -chardev "file,id=elf,path=$work/libadd.so" -device isa-debugcon,iobase=0xe7,chardev=elf \
    -chardev "file,id=answer,path=$work/answer.wasm" -device isa-debugcon,iobase=0xe6,chardev=answer \
    -chardev "file,id=sumwasm,path=$work/checksum.wasm" -device isa-debugcon,iobase=0xe4,chardev=sumwasm \
    -chardev "file,id=sumelf,path=$work/libchecksum.so" -device isa-debugcon,iobase=0xe3,chardev=sumelf \
    -chardev "file,id=opts,path=$work/guest-option.wasm" -device isa-debugcon,iobase=0xe2,chardev=opts \
    -chardev "file,id=optelf,path=$work/guest-option.so" -device isa-debugcon,iobase=0xe1,chardev=optelf \
    -chardev "file,id=packetwasm,path=$work/guest-packet.wasm" -device isa-debugcon,iobase=0xeb,chardev=packetwasm \
    -chardev "file,id=packetelf,path=$work/guest-packet.so" -device isa-debugcon,iobase=0xea,chardev=packetelf \
    -chardev "file,id=portwasm,path=$work/guest-transfer.wasm" -device isa-debugcon,iobase=0xec,chardev=portwasm \
    -chardev "file,id=portelf,path=$work/guest-transfer.so" -device isa-debugcon,iobase=0xed,chardev=portelf \
    -chardev "file,id=machine0,path=$work/guest-ram.so" -device isa-debugcon,iobase=0x540,chardev=machine0 \
    -chardev "file,id=machine1,path=$work/guest-device.so" -device isa-debugcon,iobase=0x541,chardev=machine1 \
    -chardev "file,id=machine2,path=$work/guest-ram.wasm" -device isa-debugcon,iobase=0x542,chardev=machine2 \
    -chardev "file,id=machine3,path=$work/guest-device.wasm" -device isa-debugcon,iobase=0x543,chardev=machine3 \
    -chardev "file,id=wordelf,path=$work/guest-reader.so" -device isa-debugcon,iobase=0x544,chardev=wordelf \
    -chardev "file,id=wordwasm,path=$work/guest-reader.wasm" -device isa-debugcon,iobase=0x545,chardev=wordwasm \
    -chardev "file,id=shiftelf,path=$work/guest-shifts.so" -device isa-debugcon,iobase=0x546,chardev=shiftelf \
    -chardev "file,id=shiftwasm,path=$work/guest-shifts.wasm" -device isa-debugcon,iobase=0x547,chardev=shiftwasm \
    -chardev "file,id=divelf,path=$work/guest-signed.so" -device isa-debugcon,iobase=0x548,chardev=divelf \
    -chardev "file,id=divwasm,path=$work/guest-signed.wasm" -device isa-debugcon,iobase=0x549,chardev=divwasm \
    -chardev "file,id=crcelf,path=$work/guest-crc.so" -device isa-debugcon,iobase=0x54a,chardev=crcelf \
    -chardev "file,id=crcwasm,path=$work/guest-crc.wasm" -device isa-debugcon,iobase=0x54b,chardev=crcwasm \
    -chardev "file,id=updateelf,path=$work/guest-update.so" -device isa-debugcon,iobase=0x54c,chardev=updateelf \
    -chardev "file,id=updatewasm,path=$work/guest-update.wasm" -device isa-debugcon,iobase=0x54d,chardev=updatewasm \
    -chardev "file,id=patchelf,path=$work/guest-patch.so" -device isa-debugcon,iobase=0x54e,chardev=patchelf \
    -chardev "file,id=patchwasm,path=$work/guest-patch.wasm" -device isa-debugcon,iobase=0x54f,chardev=patchwasm \
    -chardev "file,id=joinelf,path=$work/guest-join.so" -device isa-debugcon,iobase=0x550,chardev=joinelf \
    -chardev "file,id=joinwasm,path=$work/guest-join.wasm" -device isa-debugcon,iobase=0x551,chardev=joinwasm \
    -chardev "file,id=abself,path=$work/guest-abs.so" -device isa-debugcon,iobase=0x552,chardev=abself \
    -chardev "file,id=abswasm,path=$work/guest-abs.wasm" -device isa-debugcon,iobase=0x553,chardev=abswasm \
    -chardev "file,id=sampleelf,path=$work/guest-sample.so" -device isa-debugcon,iobase=0x554,chardev=sampleelf \
    -chardev "file,id=samplewasm,path=$work/guest-sample.wasm" -device isa-debugcon,iobase=0x555,chardev=samplewasm \
    -chardev "file,id=satelf,path=$work/guest-sat.so" -device isa-debugcon,iobase=0x556,chardev=satelf \
    -chardev "file,id=satwasm,path=$work/guest-sat.wasm" -device isa-debugcon,iobase=0x557,chardev=satwasm \
    -chardev "file,id=digestelf,path=$work/guest-digest.so" -device isa-debugcon,iobase=0x558,chardev=digestelf \
    -chardev "file,id=digestwasm,path=$work/guest-digest.wasm" -device isa-debugcon,iobase=0x559,chardev=digestwasm \
    -chardev "file,id=lookupelf,path=$work/guest-index.so" -device isa-debugcon,iobase=0x55a,chardev=lookupelf \
    -chardev "file,id=lookupwasm,path=$work/guest-index.wasm" -device isa-debugcon,iobase=0x55b,chardev=lookupwasm \
    -chardev "file,id=byteelf,path=$work/guest-byte.so" -device isa-debugcon,iobase=0x55c,chardev=byteelf \
    -chardev "file,id=bytewasm,path=$work/guest-byte.wasm" -device isa-debugcon,iobase=0x55d,chardev=bytewasm \
    -chardev "file,id=pairelf,path=$work/guest-pair.so" -device isa-debugcon,iobase=0x55e,chardev=pairelf \
    -chardev "file,id=pairwasm,path=$work/guest-pair.wasm" -device isa-debugcon,iobase=0x55f,chardev=pairwasm \
    -chardev "file,id=signedelf,path=$work/guest-sati8.so" -device isa-debugcon,iobase=0x560,chardev=signedelf \
    -chardev "file,id=signedwasm,path=$work/guest-sati8.wasm" -device isa-debugcon,iobase=0x561,chardev=signedwasm \
    -chardev "file,id=choiceelf,path=$work/guest-choice.so" -device isa-debugcon,iobase=0x562,chardev=choiceelf \
    -chardev "file,id=choicewasm,path=$work/guest-choice.wasm" -device isa-debugcon,iobase=0x563,chardev=choicewasm \
    -chardev "file,id=cstelf,path=$work/guest-terminated.so" -device isa-debugcon,iobase=0x564,chardev=cstelf \
    -chardev "file,id=cstwasm,path=$work/guest-terminated.wasm" -device isa-debugcon,iobase=0x565,chardev=cstwasm \
    -chardev "file,id=countelf,path=$work/guest-countdown.so" -device isa-debugcon,iobase=0x566,chardev=countelf \
    -chardev "file,id=countwasm,path=$work/guest-countdown.wasm" -device isa-debugcon,iobase=0x567,chardev=countwasm \
    -chardev "file,id=boundelf,path=$work/guest-bounded.so" -device isa-debugcon,iobase=0x568,chardev=boundelf \
    -chardev "file,id=boundwasm,path=$work/guest-bounded.wasm" -device isa-debugcon,iobase=0x569,chardev=boundwasm \
    -chardev "file,id=f32elf,path=$work/guest-binary32.so" -device isa-debugcon,iobase=0x56a,chardev=f32elf \
    -chardev "file,id=f32wasm,path=$work/guest-binary32.wasm" -device isa-debugcon,iobase=0x56b,chardev=f32wasm \
    -chardev "file,id=ops0,path=$work/guest-ops.so" -device isa-debugcon,iobase=0x56c,chardev=ops0 \
    -chardev "file,id=ops1,path=$work/guest-ops.wasm" -device isa-debugcon,iobase=0x56d,chardev=ops1 \
    -chardev "file,id=logelf,path=$work/log-x86_64" -device isa-debugcon,iobase=0x56e,chardev=logelf \
    -chardev "file,id=logwasm,path=$work/log-wasm32" -device isa-debugcon,iobase=0x56f,chardev=logwasm \
    -chardev "file,id=convertelf,path=$work/guest-convert.so" -device isa-debugcon,iobase=0x570,chardev=convertelf \
    -chardev "file,id=convertwasm,path=$work/guest-convert.wasm" -device isa-debugcon,iobase=0x571,chardev=convertwasm \
    -chardev "file,id=scanelf,path=$work/guest-scan.so" -device isa-debugcon,iobase=0x572,chardev=scanelf \
    -chardev "file,id=scanwasm,path=$work/guest-scan.wasm" -device isa-debugcon,iobase=0x573,chardev=scanwasm \
    -chardev "file,id=shared,path=$work/libanswer.so" -device isa-debugcon,iobase=0xe5,chardev=shared || status=$?
cat "$work/log"
# isa-debug-exit returns twice the guest's exit code plus one.
test "$status" -eq 85
grep -Fxq 'Verified standard brands and explicit conversions' "$work/log"
grep -Fxq 'Three vector readers matched their proofs and compiled to 42' "$work/log"
grep -Fxq 'Two payload words compiled to direct addition' "$work/log"
grep -Fxq 'Dependent fields agreed after selecting a Boolean default' "$work/log"
grep -Fxq 'Checked arbitrary-width residues and the byte adapter' "$work/log"
grep -Fxq 'Checked integer conversion limits and round trips' "$work/log"
grep -Fxq 'Checked 64-bit product limits and buffer sizes' "$work/log"
grep -Fxq 'Vector proof checked, fold and map returned 42' "$work/log"
grep -Fxq 'Vector reversal proved and linked digits matched' "$work/log"
grep -Fxq 'List and vector round trips and fold order proved' "$work/log"
grep -Fxq 'List and repacked record selections matched vector lookup' "$work/log"
grep -Fxq 'Byte string proofs checked and chooseByte linked' "$work/log"
grep -Fxq 'C string round trips proved and chooseByte matched' "$work/log"
grep -Fxq 'Symbol indices checked and chooseByte matched' "$work/log"
grep -Fxq 'Rust and C replayed identity, list, predecessor, vector and record proofs' "$work/log"
grep -Fxq 'Rust and C replayed 195 proof bytes and rejected a different claim' "$work/log"
grep -Fxq 'Rust and C checked a pinned proof import and refused changed bytes' "$work/log"
grep -Fxq 'Text scalars checked and chooseByte matched' "$work/log"
grep -Fxq 'Verified position 2047 at bound 2048' "$work/log"
grep -Fxq 'Bounded vector lookup proved and both positions checked' "$work/log"
grep -Fxq 'Both countdowns proved call counts for every reset value' "$work/log"
grep -Fxq 'Typed stack proofs and addTwo checked' "$work/log"
grep -Fxq 'Open and literal indices checked by predecessor and distance' "$work/log"
grep -Fxq 'Entry proofs checked and repeated-index reader returned 42' "$work/log"
grep -Fxq 'Successor proof checked and independent indices kept Same reachable' "$work/log"
grep -Fxq 'Short write proved the remaining suffix is [42]' "$work/log"
grep -Fxq 'Euclid computed gcd(21, 15) = 3 with a decrease proof' "$work/log"
SIGMAL_GUEST_RAM_MIB=$ram_mib sh "$guest/check-proofs.sh" "$work/kernel" "$cli"
# Pass the conversion library through fw_cfg with the two bindings
# that the compiler normally supplies. The unit spans several reads.
{
    echo 'core = .std.core; distance = { &{ Nat; Bool; } = core;'
    cat compiler/src/check/cases/coverage.sigmal
    echo '}.distance;'
    cat book/src/examples/integer-conversions.sigmal
} > "$work/convert"
sed 's/\.std\.low\.convert/.convert/' book/src/examples/checked-byte.sigmal > "$work/checked-byte"
twice_digest=2dab2175bff1a4bac440acd006391760a839366394d82ef52455e474f54f87b5
SIGMAL_GUEST_RAM_MIB=$ram_mib sh compiler/run-guest.sh prove-library "$work/kernel" \
    < book/src/examples/twice.sigmal > "$work/twice.lib"
SIGMAL_GUEST_RAM_MIB=$ram_mib sh compiler/run-guest.sh proof-reference \
    book/src/examples/twice-claim.sigmal "$work/kernel" < "$work/twice.lib" > "$work/twice.cbor"
boot_source=book/src/examples/inspected-field.sigmal
printf '%1048576s' '.machine.wrapAdd 2' > "$work/full.sigmal"
test "$(wc -c < "$work/full.sigmal")" -eq 1048576
for format in wasm32 x86_64; do
    if [ "$selected" != both ] && [ "$selected" != "$format" ]; then continue; fi
    sh compiler/run-guest.sh "$format" "$work/kernel" < "$boot_source" > "$work/apply.$format"
    "$cli" "$format" apply 1 < "$boot_source" > "$work/reference"
    cmp "$work/reference" "$work/apply.$format"
    sh compiler/run-guest.sh "$format" addTwo 1 "$work/kernel" \
        --unit twice=book/src/examples/twice-claim.sigmal --evidence "twice=$work/twice.cbor" \
        --package "$twice_digest=$work/twice.lib" < book/src/examples/twice-client.sigmal > "$work/twice.$format"
    "$cli" "$format" addTwo 1 < book/src/examples/add-two.sigmal > "$work/direct"
    cmp "$work/direct" "$work/twice.$format"
    if [ "$format" = wasm32 ]; then
        test "$(wasm-interp "$work/twice.wasm32" -r addTwo -a i32:40)" = 'addTwo(i32:40) => i32:42'
    fi
    # Pad a small expression to the exact source byte limit.
    sh compiler/run-guest.sh "$format" "$work/kernel" < "$work/full.sigmal" > "$work/full"
    "$cli" "$format" apply 1 < "$work/full.sigmal" > "$work/reference-full"
    cmp "$work/reference-full" "$work/full"
    sh compiler/run-guest.sh "$format" "$work/kernel" < book/src/examples/packet-tag.sigmal > "$work/tagged.$format"
    cmp "$work/reference" "$work/tagged.$format"
    sh compiler/run-guest.sh "$format" "$work/kernel" --unit gcd=book/src/examples/bounded-euclid.sigmal \
        --unit naturals=book/src/examples/naturals.sigmal \
        < book/src/examples/counted-add.sigmal > "$work/units.$format"
    cmp "$work/reference" "$work/units.$format"
    sh compiler/run-guest.sh "$format" "$work/kernel" < book/src/examples/left-branch.sigmal > "$work/left.$format"
    cmp "$work/reference" "$work/left.$format"

    sh compiler/run-guest.sh "$format" "$work/kernel" < book/src/examples/grid-level.sigmal > "$work/grid.$format"
    printf '.machine.wrapAdd 2\n' | "$cli" "$format" apply 1 > "$work/reference"
    cmp "$work/reference" "$work/grid.$format"

    # Each level uses a single checked subtree twice.
    tree=book/src/examples/shared-tree.sigmal
    sh compiler/run-guest.sh "$format" sumTree 1 "$work/kernel" < "$tree" > "$work/tree.$format"
    "$cli" "$format" sumTree 1 < "$tree" > "$work/reference"
    cmp "$work/reference" "$work/tree.$format"

    # Match the built-in Rust and C examples using only boot inputs.
    case $format in
        wasm32) ext=wasm; port=wasm ;;
        x86_64) ext=so; port=elf ;;
    esac
    # The guest has to infer the byte, while the host spells it out.
    sample=book/src/examples/inferred-reading.sigmal
    sh compiler/run-guest.sh "$format" readSample 1 "$work/kernel" < "$sample" > "$work/sample.$ext"
    sed 's/value = /value : U8 = /; s/keep _/keep U8/g' "$sample" |
        "$cli" "$format" readSample 1 > "$work/reference"
    cmp "$work/reference" "$work/sample.$ext"
    case $format in
        wasm32)
            for pair in 0:42 1:1 256:0 511:255; do
                x=${pair%:*}
                result=$(wasm-interp "$work/sample.wasm" -r readSample -a "i32:$x")
                test "$result" = "readSample(i32:$x) => i32:${pair#*:}"
            done ;;
        x86_64)
            "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none "$work/sample.so" -o "$work/sample" <<'EOF'
#include <stdint.h>
extern uint32_t readSample(uint32_t);
int main(void) {
    for (uint32_t i = 0; i < 65536; ++i)
        if (readSample(i) != (i == 0 ? 42 : (uint8_t)i)) return 1;
    return 0;
}
EOF
            "$work/sample" ;;
    esac

    nested=book/src/examples/nested-reading.sigmal
    sh compiler/run-guest.sh "$format" readMode 2 "$work/kernel" < "$nested" > "$work/mode.$ext"
    sed 's/value = /value : .machine.U8 = /; s/keep _/keep (.machine.U8)/g' "$nested" |
        "$cli" "$format" readMode 2 > "$work/reference"
    cmp "$work/reference" "$work/mode.$ext"

    sh compiler/run-guest.sh "$format" checkedByte 'I64->U16' "$work/kernel" \
        < book/src/examples/checked-byte.sigmal > "$work/boot"
    cmp "$work/guest-convert.$ext" "$work/boot"
    sh compiler/run-guest.sh "$format" checkedByte 'I64->U16' "$work/kernel" \
        --unit "convert=$work/convert" < "$work/checked-byte" > "$work/from-source"
    cmp "$work/guest-convert.$ext" "$work/from-source"

    update=book/src/examples/crc32-update.sigmal
    SIGMAL_GUEST_RAM_MIB=$ram_mib sh compiler/run-guest.sh "$format-ir" crcUpdate bytes/1 \
        "$work/kernel" < "$update" > "$work/boot.ll"
    "$cli" "$format-ir" crcUpdate bytes/1 < "$update" > "$work/reference"
    cmp "$work/reference" "$work/boot.ll"
    sh compiler/run-guest.sh "$format-object" crcUpdate bytes/1 "$work/kernel" \
        < "$update" > "$work/boot.o"
    "$cli" "$format-object" crcUpdate bytes/1 < "$update" > "$work/reference"
    cmp "$work/reference" "$work/boot.o"
    "$cli" "$format" crcUpdate bytes/1 < "$update" > "$work/reference"
    limit=$(wc -c < "$work/reference" | tr -d ' ')
    sh compiler/run-guest.sh "$format" crcUpdate bytes/1 "$work/kernel" \
        --max-link-bytes "$limit" < "$update" > "$work/boot"
    cmp "$work/reference" "$work/boot"
    sh compiler/run-guest.sh "$format" --link-objects crcUpdate "$work/kernel" \
        --object "entry=$work/boot.o" --max-link-bytes "$limit" > "$work/relinked"
    cmp "$work/reference" "$work/relinked"
    if sh compiler/run-guest.sh "$format" crcUpdate bytes/1 "$work/kernel" \
        --max-link-bytes "$((limit - 1))" < "$update" > "$work/bad" 2> "$work/rejected"; then
        exit 1
    fi
    test ! -s "$work/bad"
    grep -Fq 'output byte limit' "$work/rejected"

    if [ "$selected" = both ]; then
        cmp "$work/guest-update.$ext" "$work/boot"
        sh compiler/run-guest.sh "$format" readWord 4 "$work/kernel" \
            --load-u8 load --callback-u32 fail/1 < book/src/examples/read-word.sigmal > "$work/boot"
        cmp "$work/guest-reader.$ext" "$work/boot"
        sh compiler/run-guest.sh "$format" patchDelta 3 "$work/kernel" \
            --fold-u8 scan --store-u8 store < book/src/examples/fold-patch.sigmal > "$work/boot"
        cmp "$work/guest-patch.$ext" "$work/boot"
        sh compiler/run-guest.sh "$format" transfer 2 "$work/kernel" \
            --call-u32 samplePort/1 --call-u32 sendWord/2 --call-u32 finishTransfer/0 \
            --object "ports=$work/ports.$port.o" < book/src/examples/port-transfer.sigmal > "$work/boot"
        cmp "$work/guest-transfer.$ext" "$work/boot"
    fi

    sh compiler/tests/relink.sh "$cli" "$format" "$work/kernel"

    # Each object comes from a separate boot. Equal keys still identify
    # separate occurrences in the link plan.
    word=book/src/examples/return-word.sigmal
    sh compiler/run-guest.sh "$format-object" leaf 0 "$work/kernel" \
        < book/src/examples/answer.sigmal > "$work/leaf.o"
    "$cli" "$format-object" leaf 0 < book/src/examples/answer.sigmal > "$work/reference"
    cmp "$work/reference" "$work/leaf.o"
    sh compiler/run-guest.sh "$format-object" other 0 "$work/kernel" --import-u32 leaf \
        < "$word" > "$work/other.o"
    "$cli" "$format-object" other 0 --import-u32 leaf < "$word" > "$work/reference"
    cmp "$work/reference" "$work/other.o"
    set -- --import-u32 other --object "part=$work/other.o" --object "part=$work/leaf.o"
    sh compiler/run-guest.sh "$format" bootAnswer 0 "$work/kernel" "$@" < "$word" > "$work/linked.$format"
    "$cli" "$format" bootAnswer 0 "$@" < "$word" > "$work/reference"
    cmp "$work/reference" "$work/linked.$format"
    if sh compiler/run-guest.sh "$format" bootAnswer 0 "$work/kernel" --import-u32 other \
        < "$word" > "$work/bad" 2> "$work/rejected"; then exit 1; fi
    test ! -s "$work/bad"
    grep -Fq 'other' "$work/rejected"
    if [ "$format" = wasm32 ]; then
        test "$(wasm-interp "$work/linked.wasm32" -r bootAnswer)" = 'bootAnswer() => i32:42'
        test "$(wasm-interp "$work/tree.wasm32" -r sumTree -a i32:3)" = 'sumTree(i32:3) => i32:3221225472'
        test "$(wasm-interp "$work/tree.wasm32" -r sumTree -a i32:4)" = 'sumTree(i32:4) => i32:0'
    else
        "$cc" -std=c11 -Wall -Wextra -Werror -x c - -x none \
            "$work/linked.x86_64" "$work/tree.x86_64" -o "$work/call" <<'EOF'
#include <stdint.h>
extern uint32_t bootAnswer(void);
extern uint32_t sumTree(uint32_t);
int main(void) {
    return bootAnswer() != 42 || sumTree(3) != UINT32_C(3221225472) || sumTree(4) != 0;
}
EOF
        "$work/call"
    fi
done
if [ "$selected" != x86_64 ]; then
    result=$(wasm-interp "$work/apply.wasm32" -r apply -a i32:40)
    test "$result" = 'apply(i32:40) => i32:42'
fi
format=$selected
if [ "$selected" = both ]; then format=x86_64; fi
if printf '42\n' | sh compiler/run-guest.sh "$format" "$work/kernel" > "$work/bad" 2> "$work/rejected"; then
    exit 1
fi
test ! -s "$work/bad"
grep -Fq 'export expects more parameters' "$work/rejected"
echo 'Boot sources and objects matched the static CLI. Separate links returned 42. Failed requests produced no bytes.'

save_kernel() {
    # An interrupted replacement must not leave a stale runtime label.
    : > "$guest_image.host"
    mv "$work/kernel" "$guest_image"
    printf '%s\n' "$host" > "$guest_image.host"
    printf 'Verified kernel image at %s\n' "$guest_image"
}

. ./compiler/tests/scalars.sh
if [ "$selected" = wasm32 ]; then
    if printf '.missing' | sh compiler/run-guest.sh x86_64-exe run 0 "$work/kernel" \
        --startup linux > "$work/bad" 2> "$work/rejected"; then exit 1; fi
    test ! -s "$work/bad"
    grep -Fq 'x86_64 backend unavailable' "$work/rejected"
else
    if [ "$backend" = llvm-uefi ]; then
        grep -Fxq 'Rust and C linked EFI after refusing the output buffer' "$work/log"
        src=book/src/examples/firmware-status.sigmal
        sh compiler/run-guest.sh x86_64-exe run 'U64->U64' "$work/kernel" --startup uefi < "$src" > "$work/application.efi"
        "$cli" x86_64-exe run 'U64->U64' --startup uefi < "$src" > "$work/host.efi"
        cmp "$work/host.efi" "$work/application.efi"
        echo 'Guest EFI application matches the static CLI.'
    fi
    # The guest receives only the source units and their bindings.
    check_startup() (
        program=$1
        expected=$2
        shift 2
        set -- --call-u32 emitByte/1 "$@"
        for adapter in linux qemu-pvh; do
            sh compiler/run-guest.sh x86_64-exe run 0 "$work/kernel" --startup "$adapter" "$@" \
                < "$program" > "$work/$adapter"
            "$cli" x86_64-exe run 0 --startup "$adapter" "$@" < "$program" > "$work/ref"
            cmp "$work/$adapter" "$work/ref"
        done
        chmod +x "$work/linux"
        status=0
        timeout 10 "$work/linux" > "$work/message" || status=$?
        test "$status" -eq 42
        printf '%s\n' "$expected" | cmp - "$work/message"
        status=0
        (
            CDPATH='' cd "$work" || exit 1
            timeout 15 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
                -nodefaults -nic none -display none -no-reboot -kernel qemu-pvh \
                -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon file:console
        ) || status=$?
        test "$status" -eq 85
        cmp "$work/message" "$work/console"
        echo "Linux and QEMU both printed $expected and returned 42."
    )
    ex=book/src/examples
    check_startup "$ex/greeting.sigmal" OK
    cp "$work/qemu-pvh" "$work/greeting"
    check_startup "$ex/vector-greeting.sigmal" OK
    cmp "$work/greeting" "$work/qemu-pvh"
    check_startup "$ex/reverse-print.sigmal" 427 \
        --unit "vector=$ex/vector-family.sigmal" --unit "revInto=$ex/vector-reverse.sigmal" \
        --unit "left=$ex/fold-left.sigmal" --unit "right=$ex/fold-right.sigmal" \
        --unit "order=$ex/reverse-fold-proof.sigmal"

    check_program() {
        status=0
        timeout 15 qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
            -nodefaults -nic none -display none -no-reboot -kernel "$work/program" \
            -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
        test "$status" -eq "$(($1 * 2 + 1))"
    }

    # Boot the output as a kernel in its own right. Only the Sigmal function
    # changes between boots. The same startup code calls it with 40.
    "$cc" -c "$guest/program.S" -o "$work/start.o"
    sh compiler/run-guest.sh x86_64-exe addTwo 1 "$work/kernel" --object "entry=$work/start.o" \
        --unit twice=book/src/examples/twice-claim.sigmal --evidence "twice=$work/twice.cbor" \
        --package "$twice_digest=$work/twice.lib" < book/src/examples/twice-client.sigmal > "$work/program"
    check_program 42
    echo 'Booted the program compiled with the imported twice function.'

    SIGMAL_GUEST_RAM_MIB=$ram_mib sh compiler/run-guest.sh prove-library "$work/kernel" \
        < book/src/examples/add-two.sigmal > "$work/add"
    printf '.machine.U32 -> .machine.U32' > "$work/add-type"
    printf '.add' | sh compiler/run-guest.sh x86_64-exe addTwo 1 "$work/kernel" --object "entry=$work/start.o" \
        --unit "add=$work/add-type" --evidence "add=$work/add" > "$work/program"
    check_program 42
    echo 'Booted the program compiled with the imported addTwo function.'

    # QEMU reports only the low seven bits. Compare the full word inside the guest.
    printf '.machine.U32 -> .machine.U8' > "$work/byte-type"
    printf '.machine.lowByte' |
        SIGMAL_GUEST_RAM_MIB=$ram_mib sh compiler/run-guest.sh prove-library "$work/kernel" > "$work/byte"
    sh compiler/run-guest.sh x86_64-exe addTwo 1 "$work/kernel" --object "entry=$work/start.o" \
        --unit "byte=$work/byte-type" --evidence "byte=$work/byte" > "$work/program" <<'SIGMAL'
&{ U32; eqWord; widen; wrapAdd; } = .machine;
\ (x : U32) -> U32 = ^ eqWord (widen (.byte (wrapAdd x 258))) 42 {
    True => 42;
    False => 1;
}
SIGMAL
    check_program 42
    echo 'Booted the program compiled with the imported lowByte function.'
    printf '.machine.wrapAdd 3\n' > "$work/plus3"
    for program in book/src/examples/add-two.sigmal book/src/examples/grid-level.sigmal "$work/plus3"; do
        answer=42
        if [ "$program" = "$work/plus3" ]; then answer=43; fi
        sh compiler/run-guest.sh x86_64-exe addTwo 1 "$work/kernel" --object "entry=$work/start.o" \
            < "$program" > "$work/program"
        "$cli" x86_64-exe addTwo 1 --object "entry=$work/start.o" < "$program" > "$work/ref"
        cmp "$work/program" "$work/ref"
        sh compiler/run-guest.sh x86_64-object addTwo 1 "$work/kernel" < "$program" > "$work/code.o"
        sh compiler/run-guest.sh x86_64-exe --link-objects addTwo "$work/kernel" \
            --object "code=$work/code.o" --object "startup=$work/start.o" > "$work/relinked"
        cmp "$work/program" "$work/relinked"
        check_program "$answer"
    done
    printf '%s\n' '.section .interp,"a",@progbits' '.asciz "/unwanted"' |
        "$cc" -c -x assembler - -o "$work/interp.o"
    if sh compiler/run-guest.sh x86_64-exe addTwo 1 "$work/kernel" \
        --object "entry=$work/start.o" --object "interp=$work/interp.o" \
        < "$program" > "$work/bad" 2> "$work/rejected"; then exit 1; fi
    test ! -s "$work/bad"
    grep -Fq 'static executable cannot use an interpreter' "$work/rejected"
    echo 'Booted three ELF executables built in the guest. The original and grid programs returned 42 and the control returned 43.'
    (
        # Link a freestanding Rust caller and three Sigmal functions in the guest.
        "$cc" -c compiler/native/qemu-pvh.S -o "$work/pvh.o"
        rustc --edition=2024 --target "$bare" --crate-type=lib --emit=obj -O -Cpanic=abort \
            -Crelocation-model=static "$guest/checksums.rs" -o "$work/checksums.o"
        set -- --export update=bytes/1 --export combine=2 --object "start=$work/pvh.o" --object "rust=$work/checksums.o"
        sh compiler/run-guest.sh x86_64-exe --export sum=bytes "$work/kernel" "$@" \
            < "$ex/checksum-exports.sigmal" > "$work/program"
        "$cli" x86_64-exe --export sum=bytes "$@" < "$ex/checksum-exports.sigmal" > "$work/ref"
        cmp "$work/program" "$work/ref"
        check_program 42
        echo 'Booted the Rust caller. Whole, resumed and combined checksums all returned 314.'
    )
    check_record_exports x86_64 "$work/kernel"
    check_flags x86_64 "$work/kernel"
    grep -Fxq 'Native Boolean, byte and word flags matched Rust' "$work/log"
    check_sample_calls x86_64 "$work/kernel"
    check_actions x86_64 "$work/kernel"
    grep -Fxq 'Native logSample preserved both replies across typed callbacks' "$work/log"
    grep -Fxq 'Native checkedByte distinguished 256 bytes and both range errors' "$work/log"
    "$cli" x86_64 checkedByte 'I64->U16' < book/src/examples/checked-byte.sigmal > "$work/checked.so"
    cmp "$work/checked.so" "$work/guest-convert.so"
    check_byte_arithmetic x86_64 guest-
    grep -Fxq 'All 393728 byte arithmetic cases matched Rust' "$work/log"
    grep -Fxq 'Native binary32 addition matched the Rust reference' "$work/log"
    grep -Fxq 'Both countdowns matched callback counts for 256 inputs' "$work/log"
    grep -Fxq 'Native satAddI8 matched Rust for all 65536 pairs' "$work/log"
    grep -Fxq 'Native addPair folded every byte pair at three starting sums' "$work/log"
    grep -Fxq 'Native satAdd8 matched Rust for all 65536 pairs' "$work/log"
    grep -Fxq 'Native cStringStatus checked all 65536 byte pairs' "$work/log"
fi
if [ "$selected" != x86_64 ]; then
    check_record_exports wasm32 "$work/kernel"
    check_flags wasm32 "$work/kernel"
    check_sample_calls wasm32 "$work/kernel"
    check_actions wasm32 "$work/kernel"
    "$cli" wasm32 checkedByte 'I64->U16' < book/src/examples/checked-byte.sigmal > "$work/checked.wasm"
    cmp "$work/checked.wasm" "$work/guest-convert.wasm"
    for pair in 18446744073709551615:256 0:0 255:255 256:257 4294967296:257; do
        value=${pair%:*}
        result=$(wasm-interp "$work/guest-convert.wasm" -r checkedByte -a "i64:$value")
        test "$result" = "checkedByte(i64:$value) => i32:${pair#*:}"
    done
    check_byte_arithmetic wasm32 guest-
    test "$(wasm-interp "$work/guest-binary32.wasm" -r add_binary32 -a i32:8388608 -a i32:2155872255)" = 'add_binary32(i32:8388608, i32:2155872255) => i32:1'
    test "$(wasm-interp "$work/guest-terminated.wasm" -r cStringStatus -a i32:65536 -a i32:0)" = 'cStringStatus(i32:65536, i32:0) => i32:0'
    test "$(wasm-interp "$work/guest-choice.wasm" -r chooseByte -a i32:0)" = 'chooseByte(i32:0) => i32:255'
    test "$(wasm-interp "$work/guest-choice.wasm" -r chooseByte -a i32:1)" = 'chooseByte(i32:1) => i32:42'
    test "$(wasm-interp "$work/guest-sati8.wasm" -r satAddI8 -a i32:4294967168 -a i32:4294967295)" = 'satAddI8(i32:4294967168, i32:4294967295) => i32:4294967168'
    test "$(wasm-interp "$work/guest-pair.wasm" -r addPair -a i32:65535 -a i32:0 -a i32:1)" = 'addPair(i32:65535, i32:0, i32:1) => i32:1'
    test "$(wasm-interp "$work/guest-byte.wasm" -r satAdd8 -a i32:128 -a i32:128)" = 'satAdd8(i32:128, i32:128) => i32:255'
fi

if [ "$selected" != both ]; then
    case $selected in
        wasm32)
            grep -Fxq 'Rust and C linked Wasm and rejected x86_64' "$work/log"
            test ! -s "$work/libadd.so"
            test "$(wasm-interp "$work/add.wasm" -r addTwo -a i32:40)" = 'addTwo(i32:40) => i32:42'
            test "$(wasm-interp "$work/answer.wasm" -r answer)" = 'answer() => i32:42'
            add=add.wasm; answer=answer.wasm ;;
        x86_64)
            grep -Fxq 'Rust and C linked ELF and rejected wasm32' "$work/log"
            grep -Fxq 'Native addTwo(40) returned 42 in the guest' "$work/log"
            test ! -s "$work/add.wasm"
            add=libadd.so; answer=libanswer.so ;;
    esac
    for command in "$omitted" "$omitted-object"; do
        if "$cli" "$command" answer 0 --unit x="$work/missing" < /dev/null > "$work/unexpected" 2> "$work/error"; then
            exit 1
        fi
        test ! -s "$work/unexpected"
        grep -Fq "$omitted backend unavailable" "$work/error"
        if printf '.missing' | sh compiler/run-guest.sh "$command" answer 0 "$work/kernel" \
            > "$work/unexpected" 2> "$work/error"; then
            exit 1
        fi
        test ! -s "$work/unexpected"
        grep -Fq "$omitted backend unavailable" "$work/error"
    done
    "$cli" "$selected" addTwo 1 < book/src/examples/add-two.sigmal > "$work/reference"
    cmp "$work/reference" "$work/$add"
    "$cli" "$selected-object" other 0 < book/src/examples/answer.sigmal > "$work/provider.o"
    "$cli" "$selected" answer 0 --import-u32 other --object "provider=$work/provider.o" \
        < book/src/examples/return-word.sigmal > "$work/reference"
    cmp "$work/reference" "$work/$answer"
    echo "Guest $selected results match the static CLI."
    save_kernel
    exit 0
fi

grep -Fxq 'Two handled requests compiled to addTwo on both targets' "$work/log"
grep -Fxq 'Rust and C agree on Wasm and ELF' "$work/log"
grep -Fxq 'Native addTwo(40) returned 42 in the guest' "$work/log"
grep -Fxq 'Native readPacket(298) returned 42 and both widths passed' "$work/log"
grep -Fxq 'Port proofs checked and Rust and C linked conditional calls' "$work/log"
grep -Fxq 'Native store deltas 0 and 25, second read 42 at position 2' "$work/log"
grep -Fxq 'Native word decoder passed both byte orders, bounds and alignment' "$work/log"
grep -Fxq 'Native shifts and rotations passed at variable counts' "$work/log"
grep -Fxq 'Native CRC-32 passed for eight digits and eight zeros' "$work/log"
grep -Fxq 'Native CRC-32 matched at every split of nine digits' "$work/log"
grep -Fxq 'Native checked lookup returned both words and the fallback' "$work/log"
grep -Fxq 'Native byteDigest selected the loop and empty seed' "$work/log"
grep -Fxq 'Native checksum returned 314 and empty input returned 0' "$work/log"
check_ports "$work/guest-transfer.so" "$work/guest-transfer.wasm"
grep -Fxq 'Native byte folds saw deltas 25 and 0 across a store, empty range skipped' "$work/log"
grep -Fxq 'Checked 4096 levels of shared function types' "$work/log"
grep -Fxq 'Proved equality of reordered records at 4096 levels' "$work/log"
grep -Fxq 'Compared all 4096 vector elements after substitution' "$work/log"
grep -Fxq 'Resumed 4096 requests through function fields' "$work/log"
grep -Fxq 'Block hash agreed with the vector proof and 256 byte steps' "$work/log"
. ./compiler/tests/machine.sh
check_machine guest-
grep -Fxq 'Checked signed division proofs and linked both arithmetic callers' "$work/log"
check_division guest-
. ./compiler/tests/packet.sh
check_packet
cmp "$work/libpacket.so" "$work/guest-packet.so"
cmp "$work/packet.wasm" "$work/guest-packet.wasm"
test "$(wasm-interp "$work/guest-packet.wasm" -r readPacket -a i32:298)" = 'readPacket(i32:298) => i32:42'

grep -Fxq 'Rust and C compiled checksum for Wasm and ELF' "$work/log"
sh book/src/examples/check-checksum.sh --compiler "$cli" "$work/checksum.wasm" "$work/libchecksum.so"
grep -Fxq 'Checked the Option proof and linked the two-byte codec' "$work/log"
check_option "$work/guest-option.so" "$work/guest-option.wasm"
grep -Fxq 'Rust and C linked streamed objects at the exact byte limit' "$work/log"
grep -Fxq 'Native sampleOr preserved binary64 payloads from both arguments' "$work/log"
check_binary32 "$work/guest-binary32.so" "$work/guest-binary32.wasm"
check_binary32_products "$work/kernel"
check_sample "$work/guest-sample.so" "$work/guest-sample.wasm"
grep -Fxq 'Native satAdd64 matched Rust for 64 pairs' "$work/log"
check_sat_add "$work/guest-sat.so" "$work/guest-sat.wasm"
check_add_pair "$work/guest-pair.so" "$work/guest-pair.wasm"
check_sat_add_i8 "$work/guest-sati8.so" "$work/guest-sati8.wasm"
check_sat_add8 "$work/guest-byte.so" "$work/guest-byte.wasm"
grep -Fxq 'Native absBits cleared signs and preserved NaN payloads' "$work/log"
src=book/src/examples/float-literals.sigmal
"$cli" wasm32 absBits 1 < "$src" > "$work/abs.wasm"
"$cli" x86_64 absBits 1 < "$src" > "$work/abs.so"
cmp "$work/abs.wasm" "$work/guest-abs.wasm"
cmp "$work/abs.so" "$work/guest-abs.so"
wasm-validate "$work/guest-abs.wasm"
for bits in 0 1 1065353216 2139095040 2139099700 2143311480; do
    input=$((bits + 2147483648))
    result=$(wasm-interp "$work/guest-abs.wasm" -r absBits -a "i32:$input")
    test "$result" = "absBits(i32:$input) => i32:$bits"
done
src=book/src/examples/add-two.sigmal
"$cli" wasm32 addTwo 1 < "$src" > "$work/reference.wasm"
"$cli" x86_64 addTwo 1 < "$src" > "$work/reference.so"
cmp "$work/reference.wasm" "$work/add.wasm"
cmp "$work/reference.so" "$work/libadd.so"
wasm-validate "$work/add.wasm"
result=$(wasm-interp "$work/add.wasm" -r addTwo -a i32:40)
test "$result" = 'addTwo(i32:40) => i32:42'
for target in wasm32 x86_64; do
    "$cli" "$target-object" other 0 < book/src/examples/answer.sigmal > "$work/provider.o"
    "$cli" "$target" answer 0 --import-u32 other --object "provider=$work/provider.o" \
        < book/src/examples/return-word.sigmal > "$work/$target.result"
done
cmp "$work/wasm32.result" "$work/answer.wasm"
cmp "$work/x86_64.result" "$work/libanswer.so"
wasm-validate "$work/answer.wasm"
test "$(wasm-interp "$work/answer.wasm" -r answer)" = 'answer() => i32:42'
"$cc" -std=c11 -Wall -Wextra -Werror -x c - -L"$work" -ladd -lanswer -x none "$work/apply.x86_64" "$work/guest-packet.so" "$work/guest-abs.so" -o "$work/observe" <<'EOF'
#include <stdint.h>
extern uint32_t apply(uint32_t);
extern uint32_t addTwo(uint32_t);
extern uint32_t answer(void);
extern uint32_t readPacket(uint32_t);
extern uint32_t absBits(uint32_t);
int main(void) {
    return absBits(0x80000000) != 0 || absBits(0xff801234) != 0x7f801234 ||
           apply(40) != 42 || apply(UINT32_MAX) != 1 ||
           answer() != 42 || addTwo(40) != 42 || addTwo(UINT32_MAX) != 1 ||
           readPacket(298) != 42 || readPacket(512) != 513 || readPacket(UINT32_MAX) != 0;
}
EOF
LD_LIBRARY_PATH=$work "$work/observe"
echo 'Guest Wasm and ELF match the static CLI. answer(), addTwo(40) and readPacket(298) return 42. The three-byte checksum is 314.'
save_kernel
