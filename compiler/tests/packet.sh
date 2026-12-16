# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Shared by the host and the QEMU checks.
check_packet() (
    src=book/src/examples/read-packet.sigmal
    "$cli" x86_64 readPacket 1 < "$src" > "$work/libpacket.so"
    "$cli" wasm32 readPacket 1 < "$src" > "$work/packet.wasm"
    set -- --unit vector=book/src/examples/vector-family.sigmal --unit entries=book/src/examples/indexed-entry.sigmal
    "$cli" check "$@" < book/src/examples/indexed-entry-proof.sigmal
    for target in x86_64 wasm32; do
        "$cli" "$target" readPacket 1 "$@" < book/src/examples/indexed-packet.sigmal > "$work/packet-$target"
    done
    cmp "$work/packet-x86_64" "$work/libpacket.so"
    cmp "$work/packet-wasm32" "$work/packet.wasm"
    wasm-validate "$work/packet.wasm"
    for pair in 0:0 298:42 511:255 512:513 4294967295:0; do
        input=${pair%:*}
        output=${pair#*:}
        result=$(wasm-interp "$work/packet.wasm" -r readPacket -a "i32:$input")
        test "$result" = "readPacket(i32:$input) => i32:$output"
    done
)
