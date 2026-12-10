# Foreign function interface

The foreign function interface (FFI) is the boundary at which Sigmal code and code outside Sigmal exchange calls or data. It can be used by a hosted program calling an OS library, by a freestanding program calling a board vendor's routine, or by foreign code calling an exported Sigmal function.

An effectful foreign call follows the [handler rule](effects.md). For example, a Sigmal wrapper around a foreign device routine that returns a byte can expose a computation of type `M U8`. Constructing that computation is pure. The target invokes the foreign routine when it executes the computation and passes the returned byte to the continuation. The foreign calling convention still governs how the routine returns that byte.

## ABI contract

Both sides of a call must agree on the target application binary interface (ABI). It specifies how to identify an external symbol, pass arguments, and return results. For data that crosses the boundary it must also specify the representation, including field offsets, alignment, and constructor tags where applicable. The standard library name `.std.abi` refers to the target's ABI interface.

A source import obtains the value of a [compile unit](compile-units.md) through a resolver. A foreign import refers to an external entity supplied by a linker or host. A compile unit can return a type or proof regardless of what representations a particular ABI can export.

## Selecting a foreign export

The build takes an explicit export description. Each entry selects a checked Sigmal function or adapter, gives its external name, and specifies the target calling convention and the representation of its arguments and result. A compile unit can return a function directly or expose it in a record. The build chooses which function to export in either case. The description is a build input and can come from any storage the build uses.

Export entries can use explicitly represented scalars and borrowed buffers. For a scalar, the description gives its target type and how to interpret its bits. For a buffer, it identifies the memory, the start and length representations, the length unit, the permitted accesses, and the duration of the borrow. The build rejects an export whose signature it cannot represent. An adapter can expose a record through scalars or a borrowed buffer. Passing a record directly requires an [explicit foreign record layout](#foreign-record-layout).

### Exporting a checksum

Suppose a compile unit returns a function that sums the bytes of a read-only buffer modulo 2³². Two builds select that function and give it the external name `checksum`.

| Target | Caller-visible signature | Buffer contract |
| --- | --- | --- |
| Native target using its C ABI | `uint32_t checksum(const uint8_t *data, size_t len)` | `len` counts bytes starting at `data`. For a nonempty input, the caller supplies that many live, readable bytes. |
| Bare wasm32 | `(param i32 i32) (result i32)` | The parameters are an unsigned byte offset and byte count in the instance’s linear memory exported as `memory`. The result bits represent an unsigned 32-bit sum. |

For either export the caller keeps the bytes readable and unmodified until return. The function retains no access afterward. Bytes `17, 42, 255` yield `314`. An empty input yields `0` without a load, so the native example accepts a null pointer with length zero. For the Wasm example with memory size `s` in bytes, a valid range satisfies `offset ≤ s` and `len ≤ s − offset` in mathematical integers. This admits an empty range at a representable end offset and excludes ranges whose end would wrap in 32-bit arithmetic.

## Foreign record layout

A foreign interface that exposes a record directly must select a layout for the target. The layout maps each exposed field by its Sigmal key to a foreign representation and byte offset. It determines the record’s size, alignment, and padding. The interface can name an ABI type that determines these facts, such as a C struct on a specified target. For a by-value parameter or result, the calling convention must also support passing that aggregate. For a borrowed record, the interface still specifies access and lifetime.

For example, `&{ tag : U8; len : U32; }` and `&{ len : U32; tag : U8; }` are the same [Sigmal record type](core/type-system.md#records-and-dependent-fields). Suppose the foreign interface selects this C layout on the x86-64 System V ABI.

```c
struct Header {
    uint8_t tag;
    uint32_t len;
};
```

The record occupies eight bytes with four-byte alignment. Byte 0 holds `tag`, bytes 1 through 3 are padding with no Sigmal field value, and bytes 4 through 7 hold `len` in little-endian order. Either Sigmal spelling maps `tag` to offset 0 and `len` to offset 4. Reversing the two fields in the C declaration preserves the size and alignment but changes both offsets, so that declaration is incompatible with this interface.

The build rejects a direct record binding if the layout is missing or the field mapping cannot be represented on the target. Internal code can use a different representation and convert fields at the boundary. The concrete layout and export-description syntax, declarations for foreign imports, and compatibility guarantees across compiler versions remain open.
