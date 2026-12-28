#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Supply a source unit or a binary proof package on stdin.
set -eu

usage() {
    echo 'usage: sh compiler/run-guest.sh check|prove|prove-library|interface [kernel] [--unit KEY=PATH]...
       sh compiler/run-guest.sh replay EXPECTED.sigmal [kernel] [--unit KEY=PATH]... [--package SHA256=PATH]...
       sh compiler/run-guest.sh proof-reference EXPECTED.sigmal [kernel] [--unit KEY=PATH]...
       sh compiler/run-guest.sh ir|wasm32|x86_64|x86_64-exe|wasm32-object|x86_64-object|wasm32-ir|x86_64-ir
        [EXPORT ARITY] [kernel] [--unit KEY=PATH]... [--import-u32 NAME | OPERATION ...]
        [--object KEY=PATH]... [--max-link-bytes N]
       sh compiler/run-guest.sh wasm32|x86_64|x86_64-exe --link-objects NAME[,NAME...]
        [kernel] --object ENTRY=PATH [--object KEY=PATH]... [--max-link-bytes N]
       sh compiler/run-guest.sh ir|wasm32|x86_64|x86_64-exe|wasm32-object|x86_64-object|wasm32-ir|x86_64-ir
        --export NAME=SPEC [kernel] [OPERATION ...] [--export NAME=SPEC [OPERATION ...]]...
        [--unit KEY=PATH]... [--object KEY=PATH]...
prove-library exports its final definition. proof-reference checks its library and writes a pinned reference.
For any source request, pair --evidence ID=PACKAGE with --unit ID=CLAIM to import a checked value.
Use --portable ID=PACKAGE to import a package at its checked claim without source.
Supply its imports with --package SHA256=PATH.
Pair --interface ID=PATH with --unit ID=SOURCE to check a saved interface.
Each field SPEC is an arity, a scalar signature or bytes[/ARITY]. Operations apply to the preceding scalar field.
Use target-specific IR for byte folds.
For built-in startup use x86_64-exe run 0 --startup linux|qemu-pvh [--call-u32 emitByte/1].
For EFI use x86_64-exe run "U64->U64" --startup uefi with SIGMAL_GUEST_TARGET=uefi.
Add --callback "outputChar=U32->U64" for EFI console output.
Set SIGMAL_GUEST_BOOT=ovmf to start the kernel via firmware.
Only supply relocatable objects from trusted toolchains on final links.' >&2
    exit 2
}

root=${CARGO_TARGET_DIR:-target}
bare=x86_64-unknown-none/release
checking=no
case ${1-} in
    check|prove|prove-library|interface|replay|proof-reference) checking=yes
        ram=16
        image=$root/minimal/$bare/sigmal-kernel ;;
    ir|wasm32-ir|x86_64-ir)
        ram=16
        image=$root/minimal/$bare/sigmal-kernel ;;
    wasm32|x86_64|x86_64-exe|wasm32-object|x86_64-object)
        ram=${SIGMAL_GUEST_RAM_MIB-128}
        image=$root/$bare/sigmal-kernel
        selected=${SIGMAL_GUEST_TARGET-both}
        if [ "$selected" != both ]; then image=$image-$selected; fi
        if [ "$ram" != 128 ]; then image=$image-${ram}M; fi ;;
    *) usage ;;
esac
format=$1
shift
symbol=apply
arity=1
import=
if [ "$format" = replay ] || [ "$format" = proof-reference ]; then
    case ${1-} in --*|'') usage ;; esac
    claim=$1
    shift
elif [ "$checking" = no ]; then
    # A lone positional argument still selects a previously built kernel.
    case ${1-} in
        --export|--link-objects) [ "$#" -ge 2 ] || usage; symbol=$1; arity=$2; shift 2 ;;
        --*|'') ;;
        *) case ${2-} in
            --*|'') ;;
            *) symbol=$1; arity=$2; shift 2 ;;
        esac ;;
    esac
fi
case ${1-} in
    --*|'') ;;
    *) image=$1; shift
       ram=${SIGMAL_GUEST_RAM_MIB-$ram} ;;
esac
case $image in /*) ;; *) image=$PWD/$image ;; esac
if [ ! -r "$image" ]; then
    echo "missing guest image $image" >&2
    exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-input.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# Stage the compiler's default 1 MiB plus one byte to detect overflow.
# Count input bytes so a short read from a pipe cannot truncate a unit.
copy_input() {
    if head -c 1 < /dev/null 2>/dev/null; then
        head -c 1048577
    else
        dd ibs=1 obs=65536 count=1048577 conv=notrunc 2> "$work/error" ||
            { cat "$work/error" >&2; exit 1; }
    fi
}

# Pass only generated ASCII names to QEMU. Each item starts with its
# UTF-8 key and a NUL, followed by the original source bytes.
: > "$work/options"
left=$#
slot=0
while [ "$left" -gt 0 ]; do
    [ "$left" -ge 2 ] || usage
    option=$1
    value=$2
    shift 2
    left=$((left - 2))
    case $option in
        --import-u32)
            [ "$checking" = no ] || usage
            [ -z "$import" ] && [ -n "$value" ] || usage
            import=$value
            continue ;;
        --export|--call|--callback|--call-u32|--callback-u32|--load-u8|--store-u8|--read-register-u32|--write-register-u32|--fold-u8|--repeat|--max-link-bytes|--startup)
            [ "$checking" = no ] || usage
            printf '\000%s\000%s' "$option" "$value" >> "$work/options"
            continue ;;
        --unit|--evidence|--portable|--interface|--package) [ "$symbol" != --link-objects ] || usage; kind=${option#--} ;;
        --object)
            case $format in wasm32|x86_64|x86_64-exe) kind=object ;; *) usage ;; esac ;;
        *) usage ;;
    esac
    case $value in
        =*) usage ;;
        ?*=?*) ;;
        *) usage ;;
    esac
    key=${value%%=*}
    path=${value#*=}
    slot=$((slot + 1))
    printf '%s\000' "$key" > "$work/input$slot"
    if [ "$kind" = object ]; then
        cat < "$path" >> "$work/input$slot"
    else
        copy_input < "$path" >> "$work/input$slot"
    fi
    set -- "$@" -fw_cfg "name=opt/sigmal/$kind/$slot,file=input$slot"
done

if [ "$format" = replay ] || [ "$format" = proof-reference ]; then
    copy_input < "$claim" > "$work/source"
    copy_input > "$work/proof"
    set -- "$@" -fw_cfg name=opt/sigmal/proof,file=proof
elif [ "$symbol" = --link-objects ]; then
    : > "$work/source"
else
    copy_input > "$work/source"
fi
if [ "$checking" = no ]; then
    printf '%s\000%s\000%s' "$symbol" "$arity" "$import" > "$work/binding"
    cat "$work/options" >> "$work/binding"
    set -- "$@" -fw_cfg name=opt/sigmal/binding,file=binding
    if [ "$symbol" != --link-objects ] && [ ! -s "$work/source" ]; then
        echo 'empty boot source' >&2
        exit 1
    fi
fi
# Each numbered input needs a directory entry in addition to QEMU's own
# firmware files and the request. Running out of slots can abort QEMU.
if [ "$slot" -gt 0 ]; then
    set -- -global "fw_cfg_io.x-file-slots=$((32 + slot))" "$@"
fi
set -- -fw_cfg "name=opt/sigmal/$format,file=source" "$@" \
    -chardev file,id=result,path=output -device isa-debugcon,iobase=0x580,chardev=result
status=0
case ${SIGMAL_GUEST_BOOT-pvh} in
    pvh)
        (
            # QEMU treats commas in file options as separators, even in TMPDIR.
            CDPATH='' cd "$work" || exit 1
            timeout 60 qemu-system-x86_64 -accel tcg -cpu qemu64 -m "${ram}M" -smp 1 \
                -nodefaults -nic none -display none -no-reboot -kernel "$image" \
                -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon file:log "$@"
        ) || status=$? ;;
    ovmf)
        . ./compiler/tests/guest/ovmf.sh
        ovmf_prepare
        SIGMAL_KERNEL=$image
        export SIGMAL_KERNEL
        ovmf_build compiler/tests/guest/loader.rs
        ovmf_boot 384 "$@" || status=$? ;;
    *) echo 'SIGMAL_GUEST_BOOT must be pvh or ovmf' >&2; exit 2 ;;
esac
if [ "$status" -ne 85 ] || [ ! -s "$work/output" ]; then
    if [ -s "$work/log" ]; then cat "$work/log" >&2; fi
    echo "guest compilation failed (QEMU status $status)" >&2
    if [ "${SIGMAL_GUEST_BOOT-pvh}" = pvh ] && [ "$status" -eq 0 ] &&
        [ ! -s "$work/log" ] && [ ! -s "$work/output" ]; then
        echo "No reply from the kernel. Check that SIGMAL_GUEST_RAM_MIB matches the image. QEMU started with $ram MiB." >&2
    fi
    exit 1
fi
case $format in
    check|replay)
        # The built-in tests also exit 85. Require an explicit reply.
        if ! printf 'ok' | cmp -s - "$work/output"; then
            echo 'missing guest acknowledgment' >&2
            exit 1
        fi ;;
    *) cat "$work/output" ;;
esac
