# Foreign function interface

The foreign function interface (FFI) is the boundary at which Sigmal code and code outside Sigmal exchange calls or data. It can be used by a hosted program calling an OS library, by a freestanding program calling a board vendor's routine, or by foreign code calling an exported Sigmal function.

An effectful foreign call follows the [handler rule](effects.md). For example, a Sigmal wrapper around a foreign device routine that returns a byte can expose a computation of type `M U8`. Constructing that computation is pure. The target invokes the foreign routine when it executes the computation and passes the returned byte to the continuation. The foreign calling convention still governs how the routine returns that byte.

## ABI contract

Both sides of a call must agree on the target application binary interface (ABI). It specifies how to identify an external symbol, pass arguments, and return results. For data that crosses the boundary it must also specify the representation, including field offsets, alignment, and constructor tags where applicable. The standard library name `.std.abi` refers to the target's ABI interface.

Structural equality in the core does not establish binary compatibility. For instance, two independently written Sigmal record types can compare equal after reordering independent fields. A foreign consumer still needs to know the offset of each field in any exposed representation.

A source import obtains the value of a [compile unit](compile-units.md) through a resolver. A foreign import refers to an external entity supplied by a linker or host. A compile unit can return a type or proof regardless of what representations a particular ABI can export.

The per-target declarations for imports and exports, supported external types, and compatibility guarantees across compiler versions remain open.
