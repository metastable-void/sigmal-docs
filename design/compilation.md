# Compilation and artifacts

Sigmal supports ahead-of-time compilation. Elaboration translates surface notation to the pure core. Type checking uses normalization where the language requires it. Lowering and target code generation must preserve the meaning of the checked program, including the caller's choice of dictionaries and capabilities. To make a Sigmal function callable from foreign code, the build supplies an [export description](ffi.md#selecting-a-foreign-export) for that target. The same function can have different native and WebAssembly descriptions.

## Machine objects

Sigmal emits machine object files through LLVM. A target linker can combine these objects with other objects and libraries. Depending on the target and link configuration, the result can be a shared object, a PE or ELF executable, or an EFI application. These are examples of possible artifacts. A compile unit does not imply an executable, a process, or a predefined entry function.

A caller can enter a shared object through an exported function. An OS loader can start an executable, and firmware can invoke an EFI application. Each entry point follows its target’s calling convention and declares its [memory contract](machine-and-memory.md#memory-at-entry). A loader or firmware can supply resources through its own startup interface. A callable export can receive a buffer as an ordinary argument.

## Bare WebAssembly

A bare WebAssembly module is an initial output target, including for `wasm32-unknown-unknown`. It can expose functions to its host and use linear memory without an OS. Host-provided facilities are explicit imports. A bare module has no implicit dependency on WASI, a filesystem, or a default allocator.

The choice of how to emit bare WebAssembly remains open. A WebAssembly module is an output artifact. Source-level dependencies are [compile units and imports](compile-units.md).

## Code generation

Backends must give records deterministic representations and support pattern matching on inductive constructors. Symbols may use interned names, identifiers, or handles provided their equality remains structural. Universe levels are compile-time information. A target's [ABI](ffi.md) governs any representation visible outside Sigmal.

A compiler may inline or specialize functions, eliminate unused values, or fuse operation descriptions. These transformations must preserve observable behavior and the termination of pure evaluation. For example, a backend can share the description of a [device read](machine-and-memory.md). If execution sequences that read twice, the generated code must perform both accesses in order whenever both are reached, even if the first result is unused. A backend must also preserve reads through [overlapping regions](machine-and-memory.md#storage-identity-and-overlapping-regions). Distinct parameters alone do not establish that the underlying bytes are disjoint.

For identical source, resolved inputs, foreign import and export descriptions, implementation settings, and target, compilation must produce semantically equivalent artifacts. Byte-for-byte reproducibility across toolchains remains open.
