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

### Erasure and storage at an entry point

Lowering may remove an argument or field when all uses that survive specialization can be implemented without its runtime value. Check this at the uses. A `Nat` parameter can classify a universe in one expression and be the function's returned integer in another. A field containing a type can determine the layout or calling convention of a retained value. A dictionary can select which arithmetic or device operation executes. Removing their source representations is valid only when the generated program still makes each required choice.

For example, specializing `identity 0 Nat` can remove its type argument. Specializing a function that returns its level argument at 3 must still return the number 3. Projecting the `default` field of a checked `HasDefault` must produce the stored payload in its actual representation. An equality proof used only to type a transport can be erased if lowering preserves the value and its required representation on both sides. A compiler cannot drop a branch or a computationally used field solely because its author described it as a proof.

An entry contract must account for the storage its generated code uses. A backend may place a nonescaping closure in granted stack space, statically reserve finite storage, or use an explicitly supplied allocator. An escaping value must outlive its last use. If the selected implementation needs a storage service the entry cannot supply, that implementation cannot produce a conforming artifact for the entry. A lowering that fits the available resources remains possible. Resource exhaustion during execution follows the declared target contract. It cannot justify returning a truncated `Int` or providing a proof in the checker.

### Lowering selected arithmetic and memory operations

At the `I8` boundary, adding 1 to 127 must yield `Err` for checked addition, −128 for wrapping addition, and 127 for saturating addition. LLVM offers an addition-with-overflow intrinsic for the first behavior and a signed saturating addition intrinsic for the third. Plain eight-bit addition supplies the wrapping bits. Attaching `nsw` to an operation that can overflow would produce LLVM poison on that input, so a backend needs a proof that overflow is impossible on the path where it sets that flag. Similar obligations apply to unsigned no-wrap flags. [LLVM addition](https://llvm.org/docs/LangRef.html#add-instruction) · [LLVM overflow intrinsics](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics) · [LLVM saturation intrinsics](https://llvm.org/docs/LangRef.html#saturation-arithmetic-intrinsics)

For a store via a subregion followed by a load of the same byte via its parent, preserve the identity of the underlying storage during lowering. Two syntactically distinct handles supply no proof of disjointness. For a register that consumes one byte per read, two sequenced reads must consume two bytes even if the first result is discarded. If the target implements the register with LLVM volatile accesses, it must still provide any separate synchronization required by its device or concurrency contract. [LLVM volatile accesses](https://llvm.org/docs/LangRef.html#volatile-memory-accesses) · [Machine observations](machine-and-memory.md#machine-operations)

## Reproducible builds

Reproducible mode is opt-in. For each supported target and artifact, two builds with identical inputs and the same pinned toolchain must produce identical bytes in the linker’s output. For bare WebAssembly, this covers the complete `.wasm`, including every emitted custom section.

The inputs include the logical identities and values of the entry unit and its resolved dependencies, target and feature set, ABI and foreign binding descriptions, trusted reduction rules, build options, and any linked objects or libraries. Pin the compiler, its LLVM backend, and the linker. Changing a toolchain component changes the inputs to the comparison.

The resolver may obtain the same units from files, object storage, or database rows. Changing the storage backend or working directory must preserve the output bytes when those logical inputs agree. If the build embeds a timestamp or source location, it must take that value as an explicit input. Debug information can use a declared logical source location. Reading the wall clock or capturing the build directory would make the artifact depend on undeclared input.

### Comparing build inputs

A reproducible build identifies a finite snapshot before accepting its output. For each dependency consulted during elaboration or linking, the snapshot records its logical identity and the exact input supplied under that identity. For a source unit this can be its source bytes. For a checked input it can be its identified core representation together with the corresponding dependencies and kernel profile. A host implementation selected for code generation also needs an identifiable executable or lowering input. A provider that cannot identify or reproduce a required input cannot claim reproducible output for that build.

Compare named entries by logical key and ordered arguments in their specified order. This matters for linker arguments and linked objects. Include any tool defaults that can alter the bytes in the pinned toolchain or in the explicit settings. Two builders can establish input agreement by comparing the input data, or by resolving content identifiers to that same data. They need no decision procedure for whether two arbitrary function bodies compute the same function. Input identity and an artifact's observable result can be tested independently.

For example, the following snapshot exports an identity function on 32-bit unsigned words. The table gives exact source contents between backticks, without a trailing newline. The resolver root supplies the same checked unsigned 32-bit type at `.word` in each build. Logical keys in this table describe the inputs and prescribe no storage layout.

| Logical unit | Source in snapshot A | Source in snapshot B |
| --- | --- | --- |
| entry | `.impl` | `.impl` |
| impl | `\ (x : .word) -> .word = x` | `\ (x : .word) -> .word = x` |

Supply A from database rows and B from files in a different working directory. Give each pair of builds the same pinned toolchain, kernel profile, logical source locations, options, and external inputs. Select the entry function under the external name `id32`. On bare wasm32 its signature takes and returns an `i32` carrying unsigned bits. On the x86-64 C ABI it takes and returns a `uint32_t`. For each target separately, the complete linked outputs from A and B must match byte for byte, and calling either with 17 must return 17.

For snapshot C change the body of `impl` to `0`. Now the same call must return zero. If the provider changes a required entry while materializing a pinned snapshot, the build must obtain the pinned contents or report the unavailable input. It may retry with a newly identified snapshot. It cannot label a mixture of revisions as the original snapshot. The [checksum export](ffi.md#exporting-a-checksum) exercises the same comparison with an explicit memory grant.

### Native linker output

The first native artifact covered by reproducible mode is an x86-64 ELF shared library. Compare the entire `.so` as the linker writes it, including ELF headers, section contents and ordering, padding, and any emitted build ID, debug information, or timestamps. For the [checksum export](ffi.md#exporting-a-checksum), the acceptance test compares the two files byte for byte and calls each library from the same C program.

Packaging and signing are separate steps with their own inputs. Reproducibility guarantees for their outputs, for native executables, and for other targets such as PE and EFI remain open.
