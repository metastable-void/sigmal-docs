# Sigmal specification

Sigmal’s four layers let a programmer move from C-level machine operations through Rust-style ownership to Haskell-style functional programming and proofs in the tradition of Lean and Coq. The design goal is to carry purity and proof down to code that works directly with the machine, even below the ownership layer. Every well-typed expression at that layer follows the same pure, total evaluation rules as a term in a proof. Typed capabilities connect pure descriptions of operations to their execution on a target. A program depends only on the facilities it uses.

| Layer | Responsibility |
| --- | --- |
| 1. [Unsafe machine access](machine-and-memory.md) | Describe operations on explicitly supplied memory, CPU facilities, and devices. The caller upholds each operation’s safety conditions. |
| 2. [Ownership and allocation](ownership.md) | Manage storage and check moves and borrows on the ordinary typed term. Each safe interface publishes the obligations that its callers must satisfy. |
| 3. [Typed capabilities and effects](effects.md) | Supply the operations a caller can request, specify their result types, and sequence them. A handler interprets requests in a model or on a target. |
| 4. [Pure computation and reasoning](core/index.md) | Compute with values and types, and express proofs. A function can operate directly on supplied data without acquiring it from a device. |

Each upper layer can be written in Sigmal using one or more lower layers, or the host environment can supply its implementation directly. Both implementations must satisfy the same interface and semantics. Host code is [opaque to the type checker by default](core/index.md#host-implementations-and-definitional-equality). For example, a freestanding allocator can manage a region of raw memory, while a host can supply an allocator backed by its own memory manager. In either case, code that allocates receives the allocator explicitly.

Consider an [HTTP server](effects.md#unbounded-repetition) on a freestanding target. Its driver describes reads from a network device. The ownership layer keeps the receive buffer live while it is borrowed, and a network handler sequences the reads. The parser takes the resulting bytes and returns a request or a parse error. A proof about how the parser handles malformed input refers to the very function the server calls. Checking that proof requires no device or network handler.

## Language reference

- [Type system](core/type-system.md) covers universes, dependent functions, structural records, and inductive families.
- [Surface syntax](core/syntax.md) defines notation and its expansion.
- [Compile units and imports](compile-units.md) describes unit values and resolver-supplied imports.
- [Typeclasses](typeclasses.md) defines explicit dictionaries for library abstractions.
- [Collections](collections.md) covers lists, length-indexed vectors, owned buffers, borrowed slices, and ordered folds.
- [Errors and abort](errors.md) covers recoverable error values and explicit abort capabilities.

## Targets and external interfaces

[OS-specific libraries](operating-systems.md) can implement capabilities on a hosted target. A freestanding target can supply its own implementations. Either can use the [foreign function interface](ffi.md) to call code outside Sigmal. [Compilation and artifacts](compilation.md) describes how LLVM emits native and WebAssembly objects and how each target links them.

The [decision history](open-questions.md#decision-history) records the agreed rules. The [implementation gaps](implementation-gaps.md) describe the remaining work and its conformance cases.
