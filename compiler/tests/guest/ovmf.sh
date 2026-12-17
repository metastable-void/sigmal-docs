# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# The caller owns a fresh work directory and cleans it up after QEMU.
ovmf_images() {
    : "${work:?create a scratch directory for OVMF}"
    : "${OVMF_CODE:?select a matching OVMF firmware image}"
    : "${OVMF_VARS:?select its variable store template}"
    mkdir -p "$work/boot/EFI/BOOT"
    cp "$OVMF_CODE" "$work/code.fd"
    cp "$OVMF_VARS" "$work/template.fd"
}

ovmf_prepare() {
    : "${R_EFI_DIR:?point to the unpacked r-efi 5.3.0 crate}"
    ovmf_images
    rustc --edition=2018 --target x86_64-unknown-uefi --crate-name r_efi \
        --crate-type rlib "$R_EFI_DIR/src/lib.rs" -o "$work/libr_efi.rlib"
}

ovmf_build() {
    rustc --edition=2024 --target x86_64-unknown-uefi -Dwarnings -C opt-level=s -C panic=abort \
        --extern "r_efi=$work/libr_efi.rlib" "$@" -o "$work/boot/EFI/BOOT/BOOTX64.EFI"
}

ovmf_boot() (
    memory=$1
    shift
    CDPATH='' cd "$work" || exit 1
    cp template.fd vars.fd || exit 1
    timeout 75 qemu-system-x86_64 -machine q35,accel=tcg -cpu max -smp 1 -m "${memory}M" \
        -display none -serial file:console -monitor none -nic none -no-reboot \
        -drive if=pflash,format=raw,readonly=on,file=code.fd \
        -drive if=pflash,format=raw,file=vars.fd -drive format=raw,file=fat:rw:boot \
        -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon file:log "$@"
)
