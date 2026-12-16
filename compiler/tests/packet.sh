# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Shared by the host and the QEMU checks.
check_packet() (
    src=book/src/examples/read-packet.sigmal
    "$cli" x86_64 readPacket 1 < "$src" > "$work/libpacket.so"
    "$cli" wasm32 readPacket 1 < "$src" > "$work/packet.wasm"
    wasm-validate "$work/packet.wasm"
    for pair in 0:0 298:42 511:255 512:513 4294967295:0; do
        input=${pair%:*}
        output=${pair#*:}
        result=$(wasm-interp "$work/packet.wasm" -r readPacket -a "i32:$input")
        test "$result" = "readPacket(i32:$input) => i32:$output"
    done
)
