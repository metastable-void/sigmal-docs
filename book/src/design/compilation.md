# Compilation and artifacts

Sigmal supports ahead-of-time compilation. Elaboration translates surface notation to the pure core. Type checking uses normalization where the language requires it. Lowering and target code generation must preserve the meaning of the checked program, including the caller's choice of dictionaries and capabilities. To make a Sigmal function callable from foreign code, the build supplies an [export description](ffi.md#selecting-a-foreign-export) for that target. The same function can have different native and WebAssembly descriptions.

## Machine objects

Sigmal emits machine object files through LLVM. A target linker can combine these objects with other objects and libraries. Depending on the target and link configuration, the result can be a shared object, a PE or ELF executable, or an EFI application. These are examples of possible artifacts. A compile unit does not imply an executable, a process, or a predefined entry function.

A caller can enter a shared object through an exported function. An OS loader can start an executable, and firmware can invoke an EFI application. Each entry point follows its target’s calling convention and declares its [memory contract](machine-and-memory.md#memory-at-entry). A loader or firmware can supply resources through its own startup interface. A callable export can receive a buffer as an ordinary argument.

## Bare WebAssembly

For `wasm32-unknown-unknown`, the first compiler lowers checked Sigmal code to LLVM IR. LLVM’s WebAssembly backend emits relocatable Wasm objects. LLD’s WebAssembly linker (`wasm-ld`) links them into a bare module with the exports selected by the build. Host-provided facilities are explicit imports. A bare module has no implicit dependency on WASI, a filesystem, or a default allocator.

For the [checksum export](ffi.md#exporting-a-checksum), the module defines and exports its linear memory. A host can instantiate it with no imports and call `checksum(offset, len)` immediately. This example has no start function. Linking with `--no-entry` lets the build omit the conventional `_start` symbol. [LLD WebAssembly port](https://lld.llvm.org/WebAssembly.html)

The linked module is an output artifact. The resolver supplies Sigmal’s source-level dependencies as [compile units](compile-units.md).

## Code generation

Backends must give records deterministic representations and support pattern matching on inductive constructors. Symbols may use interned names, identifiers, or handles provided their equality remains structural. Universe levels are compile-time information. A target's [ABI](ffi.md) governs any representation visible outside Sigmal.

A compiler may inline or specialize functions, eliminate unused values, or fuse operation descriptions. These transformations must preserve observable behavior and the termination of pure evaluation. For example, a backend can share the description of a [device read](machine-and-memory.md). If execution sequences that read twice, the generated code must perform both accesses in order whenever both are reached, even if the first result is unused. A backend must also preserve reads through [overlapping regions](machine-and-memory.md#storage-identity-and-overlapping-regions). Distinct parameters alone do not establish that the underlying bytes are disjoint.

For identical source, resolved inputs, foreign import and export descriptions, implementation settings, and target, compilation must produce semantically equivalent artifacts.

## Reproducible builds

Reproducible mode is opt-in. For each supported target and artifact, two builds with identical inputs and the same pinned toolchain must produce identical bytes in the linker’s output. For bare WebAssembly, this covers the complete `.wasm`, including every emitted custom section.

The inputs include the logical identities and values of the entry unit and its resolved dependencies, target and feature set, ABI and foreign binding descriptions, trusted reduction rules, build options, and any linked objects or libraries. Pin the compiler, its LLVM backend, and the linker. Changing a toolchain component changes the inputs to the comparison.

The resolver may obtain the same units from files, object storage, or database rows. Changing the storage backend or working directory must preserve the output bytes when those logical inputs agree. If the build embeds a timestamp or source location, it must take that value as an explicit input. Debug information can use a declared logical source location. Reading the wall clock or capturing the build directory would make the artifact depend on undeclared input.

### Native linker output

The first native artifact covered by reproducible mode is an x86-64 ELF shared library. Compare the entire `.so` as the linker writes it, including ELF headers, section contents and ordering, padding, and any emitted build ID, debug information, or timestamps. For the [checksum export](ffi.md#exporting-a-checksum), the acceptance test compares the two files byte for byte and calls each library from the same C program.

Packaging and signing are separate steps with their own inputs. Reproducibility guarantees for their outputs, for native executables, and for other targets such as PE and EFI remain open.
