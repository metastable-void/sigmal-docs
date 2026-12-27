# Compilation and artifacts

The [Rust reference compiler](running-compiler.md) uses LLVM for ahead-of-time code generation. For the supported subset, Rust and C hosts can request object bytes or invoke the embedded LLD linker for a final artifact. [Embedding the reference compiler](compiler-library.md)

Elaboration translates surface notation to the pure core. Type checking uses normalization where the language requires it. Lowering and target code generation must preserve the meaning of the checked program, including the caller's choice of dictionaries and capabilities. To make a Sigmal function callable from foreign code, the build supplies an [export description](ffi.md#selecting-a-foreign-export) for that target. The same function can have different native and WebAssembly descriptions.

## Machine objects

Sigmal emits machine object files through LLVM. A target linker can combine these objects with other objects and libraries. Depending on the target and link configuration, the result can be a shared object, a PE or ELF executable, or an EFI application. These are examples of possible artifacts. A compile unit does not imply an executable, a process, or a predefined entry function.

Native and cross builds use the same compile request. The host runs the compiler. The selected target determines the data layout, calling conventions, OS bindings, object format, and linker. A build can use the same checked target-independent function with several target adapters. A dependency that assumes a particular target must satisfy the selected profile. A missing binding or link input is a build error on either host.

A caller can enter a shared object through an exported function. An OS loader can start an executable, and firmware can invoke an EFI application. Each entry point follows its target’s calling convention and declares its [memory contract](machine-and-memory.md#memory-at-entry). A loader or firmware can supply resources through its own startup interface. A callable export can receive a buffer as an ordinary argument. [An EFI application loaded from memory](operating-systems.md#an-x86-64-uefi-application-loaded-from-memory) · [A static Linux process entry](operating-systems.md#a-static-x86-64-linux-executable)

The first runtime `Nat` export profile uses caller-supplied input, output, and scratch buffers with target-width lengths. Each value crosses that boundary as its shortest little-endian byte sequence; zero has length zero. Scratch exhaustion returns a distinct status and leaves the output bytes and output length unchanged, so the caller can retry with more storage. This byte layout belongs to the export description, not to `Nat` in the core. [Buffered `Nat` entry and statuses](running-compiler.md#passing-an-arbitrary-runtime-nat)

The reference linker exports growable memory by default for bare Wasm modules, except when the selected profile fixes its size. A host can obtain disjoint storage by growing that memory and placing buffers only in the new pages; it must check for growth failure. [Buffered Wasm memory](running-compiler.md#passing-an-arbitrary-runtime-nat)

### Cross-linking Windows and macOS without a vendor SDK

For the Windows and macOS interfaces a Sigmal target profile supports, a build must work without Visual Studio, the Windows SDK, Xcode, or the macOS SDK installed on the build host. The profile supplies the ABI declarations for the selected architecture and OS version, including calling conventions, data layouts, symbol names, and link inputs. Sigmal can maintain these descriptions or a caller can provide them through the build provider. For additional foreign code, the build also needs any libraries or startup objects that code references. [Supplying logical build inputs](compiler-library.md#a-compile-request-in-a-kernel)

The [cross-link fixture](../examples/hosted-target-inputs.txt) exports `read_pid` from two shared libraries. On x86-64 Windows it calls `GetCurrentProcessId`. A short definition naming the DLL and its export supplies the import library. On arm64 macOS it calls `getpid`. A text stub gives the linker the target, the install name of `libSystem`, and the external symbol. The target OS supplies the actual function when the library runs. Each library returns to its caller and needs no application startup code. [Windows process ID API](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-getcurrentprocessid) · [Apple process ID API](https://developer.apple.com/library/archive/documentation/System/Conceptual/ManPages_iPhoneOS/man2/getpid.2.html) · [LLVM text stubs](https://llvm.org/devmtg/2019-10/slides/Lotfi-ClangInterfaceStubs.pdf)

Run these commands with LLVM and LLD in a scratch directory. The commands use files. The [embedded Mach-O test](embedded-backend-tests.md#linking-an-arm64-macos-library-from-buffers) runs the macOS library build with the object, text stub, and output in memory.

```sh
split-file hosted-target-inputs.txt inputs
cd inputs
llc -filetype=obj windows.ll -o windows.obj
llvm-dlltool -m i386:x86-64 -d kernel32.def -l kernel32.lib
lld-link /dll /noentry /nodefaultlib /machine:x64 /export:read_pid /implib:probe.lib /out:probe.dll windows.obj kernel32.lib
llvm-readobj --coff-imports --coff-exports probe.dll

llc -filetype=obj macos.ll -o macos.o
ld64.lld -arch arm64 -platform_version macos 13.0 13.0 -dylib -fixup_chains -Z \
  -install_name @rpath/libprobe.dylib -o libprobe.dylib macos.o system.tbd
llvm-objdump --macho --dylibs-used libprobe.dylib
llvm-nm -m libprobe.dylib
```

On Linux the Windows image exported `read_pid` and imported `KERNEL32.dll!GetCurrentProcessId`. The Mach-O image exported `_read_pid` and recorded `_getpid` from `/usr/lib/libSystem.B.dylib`. Removing the named function from either link description makes that link fail. The [Windows console executable](operating-systems.md#an-x86-64-windows-console-executable) calls the DLL export and compares its result with the direct platform call. It has been exercised under Wine. The [arm64 macOS executable](operating-systems.md#an-arm64-macos-executable) links a C caller against the dylib and records where to load it. Native execution on each OS remains open. [LLD for Windows](https://lld.llvm.org/windows_support.html) · [LLD for Mach-O](https://lld.llvm.org/MachO/index.html)

### Runtime helpers introduced by LLVM

A target profile also has to account for external routines introduced during code generation. For example, `copy.ll` in the same fixture copies a caller-supplied number of bytes between disjoint buffers. The IR uses an LLVM intrinsic. With LLVM 20 at `-O=2`, the Windows object referenced `memcpy` and the macOS object referenced `_memcpy`. Inspect the objects from the same directory.

```sh
llc -O=2 -mtriple=x86_64-pc-windows-msvc -filetype=obj copy.ll -o win-copy.obj
llc -O=2 -mtriple=arm64-apple-macosx13.0.0 -filetype=obj copy.ll -o mac-copy.o
llvm-nm -u win-copy.obj mac-copy.o
```

When the copy is reachable from an export, the link plan must supply a compatible implementation or an explicitly selected target library that provides it. The process-ID descriptions above supply neither symbol. A backend may also lower the copy inline. The actual external references depend on the target, toolchain version, and code-generation options. The same rule applies to compiler runtime routines such as arithmetic helpers. [LLVM memory intrinsics](https://llvm.org/docs/LangRef.html#llvm-memcpy-intrinsic) · [LLVM compiler runtime](https://compiler-rt.llvm.org/)

The fixture supplies one implementation in `copy-support.ll` for targets with 64-bit `size_t`. It copies initialized bytes of ordinary RAM and returns the original destination pointer. At length zero it performs no load or store. Each target compiles that body under its own ABI. With the two copy objects built above, the links select only `copy_bytes` as a public export.

```sh
llc -O=2 -mtriple=x86_64-pc-windows-msvc -filetype=obj copy-support.ll -o win-support.obj
lld-link /dll /noentry /nodefaultlib /machine:x64 /export:copy_bytes /out:win-copy.dll win-copy.obj win-support.obj
llc -O=2 -mtriple=arm64-apple-macosx13.0.0 -filetype=obj copy-support.ll -o mac-support.o
ld64.lld -arch arm64 -platform_version macos 13.0 13.0 -dylib -fixup_chains -Z \
  -install_name @rpath/libcopy.dylib -exported_symbol _copy_bytes -o libcopy.dylib mac-copy.o mac-support.o system.tbd
```

On x86-64 Linux, the same PIC object can use the private helper or the application’s libc. The C caller in the fixture also calls libc’s own `memcpy` to produce its expected bytes. It compares the entire destination, including the bytes around the requested range, for each length from 0 through 64.

```sh
llc -O=2 -mtriple=x86_64-unknown-linux-gnu -relocation-model=pic -filetype=obj copy.ll -o copy-linux.o
llc -O=2 -mtriple=x86_64-unknown-linux-gnu -relocation-model=pic -filetype=obj copy-support.ll -o support-linux.o
ld.lld -shared -z defs copy-linux.o support-linux.o -o libcopy-private.so
cc -shared -Wl,-z,defs copy-linux.o -o libcopy-host.so
for provider in private host; do
    cc -std=c99 check-copy.c "./libcopy-$provider.so" -o "check-$provider"
    "./check-$provider" || exit 1
done
```

Both callers passed. The private library had no dynamic import or export of `memcpy`, and the hosted library imported it from libc. In the three private-helper builds, disassembly showed a byte loop that returned directly. Check the generated helper when changing the optimization pipeline. A recursive call back to `memcpy` could resolve at link time and still fail to copy a single byte.

## Bare WebAssembly

For `wasm32-unknown-unknown`, the first compiler lowers checked Sigmal code to LLVM IR. LLVM’s WebAssembly backend emits relocatable Wasm objects. LLD’s embedded WebAssembly driver links them into a bare module with the exports selected by the build. Host-provided facilities are explicit imports. A bare module has no implicit dependency on WASI, a filesystem, or a default allocator.

For the [checksum export](ffi.md#exporting-a-checksum), the module defines and exports its linear memory. A host can instantiate it with no imports and call `checksum(offset, len)` immediately. This example has no start function. Linking with `--no-entry` lets the build omit the conventional `_start` symbol. [LLD WebAssembly port](https://lld.llvm.org/WebAssembly.html)

The linked module is an output artifact. The resolver supplies Sigmal’s source-level dependencies as [compile units](compile-units.md).

### A memory contract for the checksum fixture

Use one defined, unshared wasm32 memory for this fixture, with minimum and maximum both one 65,536-byte page. Export only `memory` and `checksum : (i32, i32) -> i32`. The module has no imports or start function. Its code and any linked support must fit the selected features and storage grants. [WebAssembly memory instances](https://webassembly.github.io/spec/core/exec/runtime.html#memory-instances) · [LLD memory options](https://lld.llvm.org/WebAssembly.html)

| Half-open byte range | Use in this build |
| --- | --- |
| `[0, 32768)` | Reserved for the implementation's linear-memory stack, statics, and any scratch data. Any segments used for those purposes must fit here. |
| `[32768, 65536)` | Caller-owned exchange buffer. The caller can fill it between calls. The function receives read access to the specified slice until return. |

After instantiation, write bytes 17, 42, and 255 at offsets 32768 through 32770. Call `checksum(32768, 3)` and expect 314. Call `checksum(32769, 2)` and expect 297. The call `checksum(65536, 0)` returns zero. A one-byte input at 65536 is outside memory. A one-byte input at 32767 is inside memory but outside the caller's grant. Both violate the call precondition. The host must leave the lent bytes stable during the call. The artifact's exposed memory size alone cannot establish ownership of a nonempty range.

A WebAssembly test script can make the three calls without an OS import. Place these commands immediately after instantiating the linked module under test. The caller imports that instance's memory and initializes the three bytes in its granted range. The three assertions call the actual exported function through the caller's re-export. [WebAssembly linking tests](https://github.com/WebAssembly/spec/blob/main/test/core/linking.wast)

```wast
{{#include ../examples/check-checksum.wast}}
```

The page limit and split belong to this example's build inputs. A larger stack requires a different contract or code that fits this one. Another module can import its memory, support growth, or receive a different exchange range.

## Code generation

Backends must give records deterministic representations and support pattern matching on inductive constructors. A symbol representation must preserve [symbol identity](core/symbols.md#symbols-and-static-keys), including the originating site of a local symbol. Classifying a universe uses a level at compile time. A target's [ABI](ffi.md) governs any representation visible outside Sigmal.

A compiler may inline or specialize functions, eliminate unused values, or fuse operation descriptions. These transformations must preserve observable behavior and the termination of pure evaluation. For example, a backend can share the description of a [device read](machine-and-memory.md). If execution sequences that read twice, the generated code must perform both accesses in order whenever both are reached, even if the first result is unused. A backend must also preserve reads through [overlapping regions](machine-and-memory.md#storage-identity-and-overlapping-regions). Distinct parameters alone do not establish that the underlying bytes are disjoint.

For identical source, resolved inputs, foreign import and export descriptions, implementation settings, and target, compilation must produce semantically equivalent artifacts.

### Preserving projections and matches

A record projection selects the checked key and returns the payload at its dependent field type. For example, a producer returns `&{ right = 42; left = 17; }`. A separately compiled consumer expecting fields in the order `left, right` must get 17 from `r.left`. The build may use a shared layout or insert a conversion between agreed layouts at the boundary. Interpreting the first stored field as `left` solely because the consumer listed it first would return 42.

A match selects the branch for the checked family's constructor key and passes that constructor's fields in their checked order. If one unit lists `Nil` first in its vector family and another lists `Cons` first in the same structural family, a produced `Nil` must enter the `Nil` arm on either side. A tag derived from declaration order needs a compatible mapping at their boundary. An adapter that exposes tags to foreign code also needs an explicit ABI layout. [Family comparison](core/kernel-inductives.md#comparing-separately-declared-families) · [Foreign records](ffi.md#foreign-record-layout)

For a [nominal wrapper](core/kernel-inductives.md#destructuring-at-a-fixed-brand), lowering can represent a one-field value directly by its payload when all uses allow that representation. Projecting `value` from the example `UserId` still returns 7. The caller must first pass the nominal type and ownership checks. Identical machine representations cannot authorize a conversion or an extra move.

### Erasure and storage at an entry point

The first profile has no binder marker that demands erasure. A binder has the same checked meaning whether a target retains its value or omits it. Proof replay checks that meaning; it does not need a target's erasure choices. An implementation decides what to retain for a requested artifact under the rules below.

Lowering may remove an argument or field when all uses that survive specialization can be implemented without its runtime value. Check this at the uses. A `Nat` parameter can classify a universe in one expression and be the function's returned integer in another. A field containing a type can determine the layout or calling convention of a retained value. A dictionary can select which arithmetic or device operation executes. Removing their source representations is valid only when the generated program still makes each required choice.

A checked [static argument](ownership.md#writing-and-publishing-a-usage-contract) supplies no runtime access. Even if a call survives specialization, lowering must implement it without reading that argument or decline to emit the entry. For example, a delayed call to `stamp (tag h)` must never read `h` if `stamp` takes a static argument. An explicit foreign signature still fixes the number and types of ABI slots. A function exported with an unused word parameter keeps that slot. Separately compiled callers use the published runtime calling contract or an adapter; changing the producer's body cannot silently change their slots. If a target contract forbids retaining a value and lowering cannot justify its omission, artifact generation fails without changing source typing.

For example, specializing `identity 0 Nat` can remove its type argument. Specializing a function that returns its level argument at 3 must still return the number 3. Projecting the `default` field of a checked `HasDefault` must produce the stored payload in its actual representation. An equality proof used only to type a transport can be erased if lowering preserves the value and its required representation on both sides. A compiler cannot drop a branch or a computationally used field solely because its author described it as a proof. A [proof for Euclid’s algorithm](core/well-founded-recursion.md#two-witnesses-for-the-same-input) shows how to establish independence from an accessibility witness at every input. In the [membership example](core/type-system.md#two-proofs-of-membership-in-one-list), the same member and list give positions 0 and 1 when the caller supplies different evidence. The [level-report example](argument-erasure.md) uses the same payload at levels zero and one, then returns a level that exceeds a 64-bit word.

If a safe scope closes an owned handle on normal exit, the generated code must preserve the close requested through its handler even when the returned `Unit` value is unused. Building a description without executing it has no such observable close. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) The [usage check](ownership.md#one-typing-judgment-with-usage-information) accounts for transfers and cleanup before dead-code elimination. A [pair of permits with empty payloads](argument-erasure.md#erasing-a-permit-that-still-owes-a-return) can still require a runtime choice of issuer when the caller releases its result.

An entry contract must account for the storage its generated code uses. A backend may place a nonescaping closure in granted stack space, statically reserve finite storage, or use an explicitly supplied allocator. An escaping value must outlive its last use. If the selected implementation needs a storage service the entry cannot supply, that implementation cannot produce a conforming artifact for the entry. A lowering that fits the available resources remains possible. Resource exhaustion during execution follows the declared target contract. It cannot justify returning a truncated `Int` or providing a proof in the checker.

### Lowering selected arithmetic and memory operations

At the `I8` boundary, adding 1 to 127 must yield `Err` for checked addition, −128 for wrapping addition, and 127 for saturating addition. LLVM offers an addition-with-overflow intrinsic for the first behavior and a signed saturating addition intrinsic for the third. Plain eight-bit addition supplies the wrapping bits. Attaching `nsw` to an operation that can overflow would produce LLVM poison on that input, so a backend needs a proof that overflow is impossible on the path where it sets that flag. Similar obligations apply to unsigned no-wrap flags. [LLVM addition](https://llvm.org/docs/LangRef.html#add-instruction) · [LLVM overflow intrinsics](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics) · [LLVM saturation intrinsics](https://llvm.org/docs/LangRef.html#saturation-arithmetic-intrinsics)

For a store via a subregion followed by a load of the same byte via its parent, preserve the identity of the underlying storage during lowering. Two syntactically distinct handles supply no proof of disjointness. For a register that consumes one byte per read, two sequenced reads must consume two bytes even if the first result is discarded. If the target implements the register with LLVM volatile accesses, it must still provide any separate synchronization required by its device or concurrency contract. [LLVM volatile accesses](https://llvm.org/docs/LangRef.html#volatile-memory-accesses) · [Machine observations](machine-and-memory.md#machine-operations)

Each caller exercises an operation at a specified entry. A Sigmal backend can use the same inputs and expected observations to check its lowering.

| Operation | What the caller can observe |
| --- | --- |
| <a id="computing-an-exact-successor-in-caller-supplied-storage"></a>[Exact integer successor](llvm-lowering.md#computing-an-exact-successor-in-caller-supplied-storage) | A 256-bit carry can need another word. An entry that reports insufficient capacity must preserve the input it promises to return. |
| <a id="checking-the-optimized-operations"></a>[Overlapping views and consuming reads](llvm-lowering.md#checking-the-optimized-operations) | A store through a view can change a later load through its parent. Each consuming read advances its handler. |
| <a id="checking-all-three-integer-policies-on-two-targets"></a>[Fixed-width arithmetic](llvm-lowering.md#checking-all-three-integer-policies-on-two-targets) | The caller observes the selected checked, wrapping, or saturating result. |
| <a id="checking-a-shared-counter"></a>[Atomic updates](llvm-lowering.md#checking-a-shared-counter) | Discarding a ticket still increments the shared counter. |
| <a id="checking-publication-across-two-memory-locations"></a>[Publishing a word](llvm-lowering.md#checking-publication-across-two-memory-locations) | A reader that sees the published flag must also see the published value. |
| <a id="passing-floating-point-bit-patterns"></a>[Floating-point bit patterns](llvm-lowering.md#passing-floating-point-bit-patterns) | A bit-preserving adapter returns signed zeros and NaN payloads exactly. |
| [Binary32 addition](llvm-lowering.md#adding-binary32-with-a-specified-nan-result) | A dictionary can specify the bits of a NaN result and distinguish the two signed zeros. |
| <a id="preserving-a-wasm-trap"></a>[Discarded Wasm loads](llvm-lowering.md#preserving-a-wasm-trap) | A promised trap remains observable when the loaded value is unused. |
| <a id="observing-wasm-memory-growth"></a>[Wasm memory growth](llvm-lowering.md#observing-wasm-memory-growth) | The request returns the previous size or the failure sentinel and can change a later size query. |
| <a id="checking-wasm-integer-operations-through-llvm"></a>[Wasm division, remainder, and shifts](llvm-lowering.md#checking-wasm-integer-operations-through-llvm) | Division and remainder have different outcomes at signed overflow. Shifts use the target’s masked count. |

## Reproducible builds

Reproducible mode is opt-in. For each supported target and artifact, two builds with identical inputs and the same pinned toolchain must produce identical bytes in the linker’s output. For bare WebAssembly, this covers the complete `.wasm`, including every emitted custom section.

The inputs include the logical identities and values of the entry unit and its resolved dependencies, target and feature set, ABI and foreign binding descriptions, trusted reduction rules, build options, and any linked objects or libraries. Pin the compiler, its LLVM backend, and the linker. Changing a toolchain component changes the inputs to the comparison.

Earlier requests in one compiler process are not build inputs. The embedded backend resets LLVM code-generation options for each object because a Wasm emission otherwise changes the jump-table threshold used by a later x86 emission. The C embedding test emits Wasm first, then checks that its x86 object matches a fresh CLI build of the same source and export description.

The resolver may obtain the same units from files, object storage, or database rows. Changing the storage backend or working directory must preserve the output bytes when those logical inputs agree. If the build embeds a timestamp or source location, it must take that value as an explicit input. Debug information can use a declared logical source location. Reading the wall clock or capturing the build directory would make the artifact depend on undeclared input.

This byte comparison includes linker metadata such as the ELF `.comment` section. A host that wants its own version label embedded must supply it as part of the build. The same request must work in a process with environment variables and in a kernel with no process environment. The [hosted backend test](embedded-backend-tests.md#changing-the-host-process-environment) varies the linker's version label and archive destination in the surrounding process.

### Comparing build inputs

A reproducible build identifies a finite snapshot before accepting its output. For each dependency consulted during elaboration or linking, the snapshot records its logical identity and the exact input supplied under that identity. When the absence of an optional input affects resolution, the snapshot also fixes that lookup’s missing result. A [failed storage lookup](compiler-library.md#when-the-provider-cannot-finish-a-lookup) leaves that observation unresolved. Adding the input to the live store cannot change a replay of the pinned snapshot. For a source unit the supplied input can be its source bytes, including when a provider [resumes an interrupted read](compiler-library.md#resuming-a-source-read-at-a-byte-offset). For a checked input it can be its identified core representation together with the corresponding dependencies and kernel profile. A host implementation selected for code generation also needs an identifiable executable or lowering input. A provider that cannot identify or reproduce a required input cannot claim reproducible output for that build. Reformatting can change this snapshot while preserving every [local brand](core/symbols.md#identity-of-a-local-symbol). The build still records the source it actually used.

Compare named entries by logical key and ordered arguments in their specified order. The snapshot also fixes which identity each consulted resolver key selects in its root. This includes selections made in transitive dependencies. [Swapping two redirects](compile-units.md#when-a-resolver-redirects-a-dependency) can change the result even when the set of unit identities and their source bytes stays the same. For linker inputs the build also fixes the requested role. A buffer supplied as an archive or a final artifact can fail when the build requires a relocatable object. [Required object inputs](compiler-library.md#when-a-build-requires-a-relocatable-object) Include any tool defaults that can alter the bytes in the pinned toolchain or in the explicit settings. Two builders can establish input agreement by comparing the input data, or by resolving content identifiers to that same data. They need no decision procedure for whether two arbitrary function bodies compute the same function. Input identity and an artifact's observable result can be tested independently.

A storage provider can keep one copy of the bytes for two distinct logical units. Suppose both return `&{ local = &@{} { value : Nat; }; shared = .imported; }` with the same standard `Nat` and the same imported type. Their `local` types are distinct. Their `shared` fields return the very same type. A cache can share the source buffer, but replay must preserve the unit that introduced each site, including sites reached through imports. Two aliases for one logical unit agree on both fields. [Identity of sites in exported fields](core/symbols.md#exchanging-fields-that-introduce-nominal-types)

If a snapshot selects the base unit, replay still uses that selection after an override appears in the live table. A new snapshot that selects a different unit must use that unit’s identity even if a mirror supplies identical source bytes. In the example above, the new selection changes `local` and preserves `shared`. A saved result keyed only by the root field would use the wrong brand. [Selecting a unit before fetching its source](compile-units.md#selecting-a-unit-before-fetching-its-source)

For example, the following snapshot exports an identity function on 32-bit unsigned words. The table gives exact source contents between backticks, without a trailing newline. The resolver root supplies the same checked unsigned 32-bit type at `.word` in each build. Logical keys in this table describe the inputs and prescribe no storage layout.

| Logical unit | Source in snapshot A | Source in snapshot B |
| --- | --- | --- |
| entry | `.impl` | `.impl` |
| impl | `\ (x : .word) -> .word = x` | `\ (x : .word) -> .word = x` |

Supply A from database rows and B from files in a different working directory. Give each pair of builds the same pinned toolchain, kernel profile, logical source locations, options, and external inputs. Select the entry function under the external name `id32`. On bare wasm32 its signature takes and returns an `i32` carrying unsigned bits. On the x86-64 C ABI it takes and returns a `uint32_t`. For each target separately, the complete linked outputs from A and B must match byte for byte, and calling either with 17 must return 17.

For snapshot C change the body of `impl` to `0`. Now the same call must return zero. If the provider changes a required entry while materializing a pinned snapshot, the build must obtain the pinned contents or report the unavailable input. It may retry with a newly identified snapshot. It cannot label a mixture of revisions as the original snapshot. The [checksum export](ffi.md#exporting-a-checksum) exercises the same comparison with an explicit memory grant.

#### Checking the same program from SQLite, files and a boot image

The [C caller](../examples/compile-sqlite.c) keeps the entry, `impl` and `word` in an in-memory SQLite database. The source of `word` is `.machine.U32`. Each request saves the current revision before reading the entry. After the resolver selects the ID `impl`, the fixture switches the live revision from A to C. The pending read still uses A. The next request sees C.

A second run removes the bytes for A’s `impl` between selection and reading. Its binding still exists. The provider reports `SIGMAL_PROVIDER_FAILED` and the receiver gets no artifact. Restoring those bytes and requesting A again reproduces the first image.

Run the following commands from the repository root on x86-64 Linux. The test uses a C compiler, SQLite 3 headers and library, and WABT with named function invocation. Only the test caller links SQLite. See [Building the embedded backends](running-compiler.md#building-the-embedded-backends) for the compiler’s own requirements.

```sh
cargo build --locked --offline --release --workspace --features cli,llvm
sh compiler/tests/snapshot.sh
```

The script builds B with the CLI in a separate directory. It sets `LLD_VERSION` and `LLD_REPRODUCE` in that process and checks that no archive appears. For each target it compares all bytes from A, B and the retry, then runs A, B and C. The observed results for input 17 were 17, 17 and 0 on both targets. After [building the compiler kernel](running-compiler.md#booting-a-rust-kernel-in-qemu) with both backends, run `sh compiler/tests/snapshot.sh --guest` to compare A with both images compiled in QEMU.

### One snapshot from resolution through linking

A build can read a compile unit long before the linker requests a foreign object. Once the request selects a snapshot, each stage uses that snapshot for its inputs. Consider this entry unit.

```sigmal
{{#include ../examples/revision-entry.sigmal}}
```

The [API unit](../examples/revision-api.sigmal) supplies the types and `other : M U32`, a description of a call to the foreign function `other()`. The entry takes a function `combine`. It uses `mapWord` to apply that function to the bias and the returned word, in that order. The [export unit](../examples/revision-answer.sigmal) selects wrapping addition with `.entry (.machine.wrapAdd)`. The compiler binds the resulting description to a nullary foreign call through `--call-u32 other/0`. Both versions of the foreign object define the same symbol with the same 32-bit result ABI. [Foreign calls and handlers](ffi.md)

Keep the entry source, API, target, and toolchain fixed. The resolver maps `.bias` to the logical unit `Bias`, whose source is `n : .api.U32 = 100; n` or `n : .api.U32 = 200; n`. Each snapshot also identifies the exact contents of the required linker input `member.o` for that target.

| Snapshot | Value of `.bias` | Result of foreign `other()` | Exported `answer()` |
| --- | ---: | ---: | ---: |
| A | 100 | 7 | 107 |
| B | 200 | 9 | 209 |
| C | 100 | 9 | 109 |

Start a request on A and emit its entry object. Now point the live resolver at B and replace the live `member.o`. A request started on B can finish while A is waiting. To finish A, the compiler needs the object A selected or an already verified result covering the same build inputs. If neither is available, report the unavailable input. A copy of B’s object under the right logical name cannot satisfy A. Restoring A’s object lets a retry reproduce A’s complete artifact, even while the live resolver points to B.

C deliberately pairs A’s source with B’s object. Its result of 109 is correct for C and would be an error under A. A host can identify this pair in a build description even when it keeps its source rows and foreign objects in separate stores. Each input must match the request that selected it. [Replay with in-memory LLVM and LLD](embedded-backend-tests.md#switching-revisions-between-object-emission-and-linking)

#### Checking the call and the selected revision

The [trace handler](../examples/revision-trace.sigmal) records a call before passing the reply to the continuation. The [proof](../examples/revision-proof.sigmal) covers every reply `x` and every function `combine`. The trace must contain exactly one call followed by the result of `combine (.bias) x`. Even swapping the arguments would break this law, since `combine` need not be commutative.

```sigmal
{{#include ../examples/revision-proof.sigmal}}
```

The [verifier’s claim](../examples/revision-claim.sigmal) connects that law to the executable. The binding `_ = …;` checks a function that takes any proof of `Law` and applies it to wrapping addition. The result has to describe the verifier’s own `.answer` for every reply. The checker discards the function after checking its body. The final expression `Law` is the type the package must prove.

```sigmal
{{#include ../examples/revision-claim.sigmal}}
```

Changing `.answer` to use `wrapSub` fails while checking the function. Changing the bias from 100 to 200 still gives a valid function, but the saved proof for 100 fails the comparison with the new `Law`.

The [QEMU test](running-compiler.md#checking-a-proof-across-boots) also specializes the proof to two concrete replies. With a bias of 100, the reply 7 gives 107 and the largest `U32` gives 99 after wrapping. The proof describes what happens given a reply. The native and Wasm tests check which reply a particular object supplies.

The Rust test starts B from A’s object provider. B finishes before the provider resumes A. The provider checks the object against A’s pinned SHA-256 digest. Even if the provider has already offered every chunk, its final failure prevents linking. A retry with the saved bytes reproduces A. The caller chooses the digest and verifies it. The compiler enforces the provider’s result.

After [building both backends](running-compiler.md#building-the-embedded-backends), compare [saved links](running-compiler.md#relinking-a-saved-entry) with direct builds for A, B, C and the wraparound case.

```sh
cargo test --locked --offline -p sigmal --features llvm --test link a_pending_build
sh compiler/tests/relink.sh target/release/sigmalc wasm32
sh compiler/tests/relink.sh target/release/sigmalc x86_64
```

The [kernel test](running-compiler.md#booting-a-rust-kernel-in-qemu) also emits and relinks these objects across separate boots.

### When both archives define the requested function

Suppose `entry.o` exports `answer()` and calls `other()`. Two ordinary archives each contain one object defining `other`. The member in `first.a` returns 42, and the one in `second.a` returns 43. All three logical inputs and their contents stay fixed across the following links.

| Ordered arguments after `entry.o` | Observed result with LLD 20.1.8 |
| --- | --- |
| `first.a second.a` | `answer()` returns 42. |
| `second.a first.a` | `answer()` returns 43. |
| `--whole-archive first.a second.a` | Both members are included. The link reports a duplicate definition of `other`. |

An in-process test supplied both archives from memory and checked these outcomes for a bare wasm32 module and an x86-64 ELF shared object. Repeating the first request after the duplicate-definition error reproduced its linked bytes on each target. A build description can use a map to store the inputs by name. It must also preserve their argument order. [Optional Wasm archive inputs](compiler-library.md#optional-import-lists-for-wasm-archives)

### When an archive refers to an external member

An ordinary archive contains its member objects. A GNU thin archive stores references to them. If a target profile accepts a thin archive, every external member the linker reads must resolve through the build’s input provider. Record the member’s logical identity and exact contents in the snapshot. A database-backed provider can resolve the pair of archive identity and member name to a row. A missing member fails the link even if a file of that name happens to exist on the compiler host. [GNU archive formats](https://sourceware.org/binutils/docs/binutils/ar.html)

For a conformance case, let the entry object call `other()` in an archive member. Build once with that member returning 42. Keep the thin archive bytes unchanged and replace the member with one returning 43. A build pinned to the first snapshot must still produce the 42 result or report that its pinned input is unavailable. A new snapshot using the replacement produces 43. With an ordinary archive containing the first member, removing the loose object still permits the 42 build.

A hosted adapter tested this case with one GNU thin archive held in memory. It read the member name from the archive header, looked up the member in the snapshot for that archive, and assembled an ordinary archive buffer for LLD. On wasm32 and x86-64 ELF, independent callers observed 42 with the original snapshot and 43 with the replacement. Omitting the member failed even with a loose `member.o` present in the working directory. Replaying the first snapshot reproduced the original bytes, as did supplying the corresponding ordinary archive directly. From member resolution through linking, neither target made a filesystem call. [LLVM archive member handling](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/lib/Object/Archive.cpp#L514-L554)

### Native linker output

The first native artifact covered by reproducible mode is an x86-64 ELF shared library. Compare the entire `.so` as the linker writes it, including ELF headers, section contents and ordering, padding, and any emitted build ID, debug information, or timestamps. For the [checksum export](ffi.md#exporting-a-checksum), the acceptance test compares the two files byte for byte and calls each library from the same C program.

For the [static greeting programs](running-compiler.md#running-one-program-on-linux-and-qemu), the compiler guest and static CLI produced identical ELF bytes for each startup adapter. In a separate comparison, two distributions of LLD 20.1.8 put different linker names in `.comment`. The complete images differed even though the machine instructions agreed. Pin the linker build and startup object along with the source.

Packaging and signing are separate steps with their own inputs. Reproducibility guarantees for their outputs, for native executables, and for other targets such as PE and EFI remain open.

#### An explicit timestamp in a firmware image

The [x86-64 EFI child](operating-systems.md#an-x86-64-uefi-application-loaded-from-memory) also gives a small test of a PE linker input. In two independent directories, compile the child with LLVM 20.1.8 and link each object with LLD 23.1.5 using the commands below. The timestamp applies to the child image’s COFF header. [PE/COFF file header](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#coff-file-header-object-and-image)

```sh
llc -filetype=obj firmware-entry.ll -o child.obj
lld-link /subsystem:efi_application /entry:efi_main /nodefaultlib \
  /machine:x64 /timestamp:0 /out:child.efi child.obj
```

The complete 1,024-byte unsigned images matched at timestamp zero. Both builds also matched each other with `/timestamp:1`. Comparing the two timestamps changed one byte, in the header field. The [firmware parent](operating-systems.md#replaying-the-parent-and-child-in-qemu) loaded a child with each timestamp and observed the expected return from both. This measures the unsigned fixture under the specified tools. Packaging, signing, and a reproducibility guarantee for EFI artifacts remain open.

#### Calling the native checksum

For the native fixture, emit position-independent x86-64 code through LLVM and link an ELF64 shared object for the System V LP64 C ABI. The ordinary loader of a compatible host process maps the object and resolves the unversioned function symbol `checksum`. The caller supplies a valid call stack and the borrowed input range on each call. The shared object exports one application function and needs no external functions, shared-library dependencies, allocator, initialization routine, or process entry point for this computation. The test executable may itself use its usual C runtime. [x86-64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI) · [ELF dynamic linking](https://gabi.xinuos.com/elf/08-dynamic.html)

Inspect the linked object for the x86-64 machine type, shared-object type, defined public function, and absence of required external definitions or `DT_NEEDED` dependencies. Then link this ordinary caller against the library. It returns zero on success. The empty call must work without dereferencing or doing arithmetic on a null pointer.

```c
{{#include ../examples/check-checksum.c}}
```

The bare Wasm caller supplies the same three logical inputs through the [exchange buffer](#a-memory-contract-for-the-checksum-fixture). The two targets must agree on those results. Reproducibility compares the two builds of *each* target independently.

#### Running the checksum from Sigmal source

After [building the reference compiler](running-compiler.md#building-the-embedded-backends), run `sh book/src/examples/check-checksum.sh --compiler target/release/sigmalc`. This runs the C and Wasm callers against the [byte-slice adapter](running-compiler.md#folding-a-borrowed-byte-slice). The compiler reads [the resolver unit](../examples/checksum-inputs.sigmal) and [the checksum](../examples/checksum.sigmal) as Sigmal. It emits both objects and links both images using the embedded LLVM and LLD libraries. The [QEMU test](running-compiler.md#booting-a-rust-kernel-in-qemu) supplies the first pair of images from the guest and builds the second pair with the static CLI.

To compare the results with the independent source reader, run `sh book/src/examples/check-checksum.sh` from the repository root on an x86-64 Linux host with a C compiler, `readelf`, WABT, and Rust with the `wasm32-unknown-unknown` target. The script uses Rust’s bundled LLD or the linker named by `LLD`. It reads the Sigmal unit printed in the FFI chapter. [Checksum source](../examples/checksum.sigmal)

The reader opens the seven fields supplied by `.checksumInputs` and checks the step and export against their declared types. It accepts a consistent renaming of the step and its parameters. Removing the parentheses around `widen byte` passes `widen` where `wrapAdd` needs a `U32`. Declaring that the fold returns `U32` conflicts with its result type `M U32`. Writing `widen acc` gives the reader a `U32` where `widen` needs a `U8`. Rust would accept `u32::from(acc)`, so this last case tests that the Sigmal reader itself rejects the source. [Source reader](../examples/read-checksum.rs)

Applying the checked export constructs a fold containing the step, seed, and input. The handler supplies the byte reader when it runs that fold. One test lends three bytes under a logical key and runs the same description twice. Each run requests offsets 0, 1, and 2 in order and returns 314. The native and Wasm adapters use the same handler with the caller’s address. For an empty input, the test supplies no storage or allocator and uses a reader that fails on any call. The fold returns the seed. The native caller also checks a null base, and the Wasm caller passes an offset just past the last byte of memory. [Fold handler](../examples/checksum-handler.rs)

In this mode the script translates the two checked bodies to Rust, emits relocatable objects through LLVM, and links them with LLD. It runs the ordinary C and Wasm callers against two builds in separate directories. With rustc 1.100.0 and LLVM/LLD 23.1.5, the complete linked bytes matched for each target, and both builds returned 314, 297, and 0. A native caller also passed 16,843,009 bytes of value 255 and obtained `0xffffffff`. One more such byte gave 254. The Wasm fixture’s 32,768-byte exchange buffer is too small to exercise that wrap with the original sum. [Replay script](../examples/check-checksum.sh)

A second source unit changes the step body to `wrapAdd (wrapAdd acc acc) (widen byte)`. It also changes the seed to one. The empty slice now yields 1, and the bytes 17, 42, 255 yield 415. Reading them backward would give 1129. On both targets, 32 bytes of value 255 give `0xffffff01`, the low 32 bits of `2³² + 255 × (2³² − 1)`. These cases check both the selected source operation and the traversal order. The reader accepts the two annotated lambdas used here, word names, decimal whole numbers, field projection, and applications of the supplied operations. Both paths run the same order and overflow checks. In the original Wasm build the caller also writes `128` to the last byte. That byte alone gives `128`, and the entire 32 KiB buffer gives `442`. The reference compiler also accepts a partial application of the fold and steps with runtime comparisons.
