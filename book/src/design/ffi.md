# Foreign function interface

The foreign function interface (FFI) is the boundary at which Sigmal code and code outside Sigmal exchange calls or data. It can be used by a hosted program calling an OS library, by a freestanding program calling a board vendor's routine, or by foreign code calling an exported Sigmal function.

An effectful foreign call follows the [handler rule](effects.md). For example, a Sigmal wrapper around a foreign device routine that returns a byte can expose a computation of type `M U8`. Constructing that computation is pure. The target invokes the foreign routine when it executes the computation and passes the returned byte to the continuation. The foreign calling convention still governs how the routine returns that byte.

## ABI contract

Both sides of a call must agree on the target application binary interface (ABI). It specifies how to identify an external symbol, pass arguments, and return results. For data that crosses the boundary it must also specify the representation, including field offsets, alignment, and constructor tags where applicable. The standard library name `.std.abi` refers to the target's ABI interface.

A source import obtains the value of a [compile unit](compile-units.md) through a resolver. A foreign import refers to an external entity supplied by a linker or host. A compile unit can return a type or proof regardless of what representations a particular ABI can export.

A [C-string literal](core/syntax.md#literals) supplies a pure value. To pass `c"foo"` to a C parameter of type `const char *`, the caller explicitly obtains a pointer to its terminated bytes in target memory. All four bytes, including the terminator, must remain readable for as long as the foreign code may use the pointer.

## Binding a foreign import

On targets with a C ABI, Sigmal can import and export ordinary C ABI functions whose signatures it can represent. The Sigmal caller describes the external name, target calling convention, argument and result representations, and any borrow or ownership conditions. If the caller requires a published ABI version, the import description states it. Omitting the version uses the target’s ordinary lookup for that name. A library with a matching ABI links unchanged, without a wrapper or Sigmal metadata.

For example, suppose a C library already exports the [checksum function](#exporting-a-checksum) as `uint32_t checksum(const uint8_t *data, size_t len)`. Its Sigmal import names `checksum`, selects the target C ABI, and describes `data` as readable for `len` bytes for the duration of the call. The native linker can resolve that name directly from the library. In the other direction, if Sigmal exports the same name and contract, a C caller can use the same prototype. The corresponding Rust declaration uses the target C ABI.

```rust
unsafe extern "C" {
    fn checksum(data: *const u8, len: usize) -> u32;
}
```

The same contract applies when Rust implements the C ABI export. Rust’s default native ABI has no cross-version stability guarantee. [Rust Reference on calling conventions](https://doc.rust-lang.org/reference/items/external-blocks.html#abi)

The target maps a requested version to a binding it can distinguish, for example a versioned native symbol or a Wasm import module and name. Binding fails before the call if the target cannot satisfy the request. For an unversioned symbol, the author of the import is responsible for matching the provider’s declaration and safety contract. An effectful call still executes through the [effect handler](effects.md#interpretation).

## Selecting a foreign export

The build takes an explicit export description. Each entry selects a checked Sigmal function or adapter, gives its external name, and specifies the target calling convention and the representation of its arguments and result. A compile unit can return a function directly or expose it in a record. The build chooses which function to export in either case. The description is a build input and can come from any storage the build uses.

Export entries can use explicitly represented scalars and borrowed buffers. For a scalar, the description gives its target type and how to interpret its bits. For a buffer, it identifies the memory, the start and length representations, the length unit, the permitted accesses, and the duration of the borrow. The build rejects an export whose signature it cannot represent. An adapter can expose a record through scalars or a borrowed buffer. Passing a record directly requires an [explicit foreign record layout](#foreign-record-layout).

### Logical binding description

A build can receive the following information as structured values. A producer can store those values in a database, pass them through an API, or decode them from a file. The same checks apply in each case.

| Part | Meaning |
| --- | --- |
| Direction and endpoint | For an export, identify a checked compile-unit value and any field projections and static arguments selecting the adapter. For an import, identify the checked local declaration the external implementation will supply. |
| Target and external binding | Identify the target ABI, calling convention, external name, and optional version. A Wasm host import also identifies its import module. |
| Ordered signature | Give the external parameter representations in calling order and the result representation. Associate them with the adapter's checked parameter and result types. |
| Grants | For each borrowed range, give its memory identity or source, start argument, length argument and unit, required access, and lifetime. State the empty-range rule. |
| Execution | Identify the checked adapter or supplied handler responsible for converting a target call into the selected computation, and for returning its ABI result. |

Here are three instances. `sum` denotes the checked adapter for the checksum function and its byte-reading handler. For the native import, the local wrapper describes the foreign call as an effect and supplies its result to the continuation when executed. All three bindings use unversioned lookup.

| Part | Native export | Native import | Bare wasm32 export |
| --- | --- | --- | --- |
| Endpoint | Export `sum` | Supply local foreign declaration `foreignSum` | Export `sum` |
| External binding | x86-64 System V C ABI, `checksum` | x86-64 System V C ABI, `checksum` | Wasm function export `checksum` |
| Arguments and result | `const uint8_t *data, size_t len` returning `uint32_t` | Same C declaration | `i32 offset, i32 len` returning `i32`, all interpreted as unsigned bits |
| Memory | Per-call pointer, beginning at `data` | Lend the memory named by `data` for this call | Instance linear memory defined and exported as `memory`, beginning at `offset` |
| Grant | Read `len` bytes until return. Permit null when `len = 0`. | Same grant, with no retention after return | Read `len` bytes until return under the [range rule](#exporting-a-checksum), including an empty range at a representable end offset. |

Resolve the endpoint and check its static arguments before comparing the ABI signature. Check that each grant refers to arguments and a memory present in that binding. Reject a missing selector, incompatible argument or result representation, or two competing definitions of the same external export in the same target namespace. For example, selecting a proof of a byte-range property where the descriptor requires a function returning a 32-bit word fails before linking. A valid unversioned native import still requires its author to match the foreign implementation's actual signature and memory contract.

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

The build rejects a direct record binding if the layout is missing or the field mapping cannot be represented on the target. A new compiler can change the internal representation and convert fields at the boundary to preserve a published layout.

## Published ABI versions

For a given target, a published ABI version fixes the mapping from each exposed field key to its foreign representation and byte offset, together with the record’s size and alignment. Every implementation offering that version must honor those mappings for both arguments and results. Reordering independent fields in Sigmal is compatible if the foreign layout stays the same. Moving a field in the published layout requires a distinct ABI version.

For the header above, suppose version 1 puts `len` at offset 4 and version 2 puts it at offset 0. Both records still occupy eight bytes with four-byte alignment. A library can offer both versions. Its version 1 adapter reads the old argument layout, passes the named values to the new implementation, and writes the result in the old layout.

When a caller requires a version, its [foreign import description](#binding-a-foreign-import) selects it. For example, a target can use distinct external names such as `update_header_v1` and `update_header_v2`. An old caller can then link to the adapter under its original name. A successful name lookup alone cannot verify the field offsets of a foreign binary that claims to implement that version.

A published calling contract also protects an existing caller's use of the function. Changing a calling convention, strengthening a precondition, or weakening a promised lifetime guarantee can break a caller even when all the scalar widths stay the same. For example, a provider that used to finish reading a borrowed buffer before returning cannot start retaining its pointer under the old contract. To keep offering that version, use an adapter that meets the original lifetime guarantee. Otherwise publish the incompatible contract under a distinguishable version.

The serialized syntax for binding and layout descriptions and the version-binding mechanisms supported on each target remain open.
