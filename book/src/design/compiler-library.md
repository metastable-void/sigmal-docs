# Embedding the reference compiler

A freestanding kernel can have a heap and a table of compile units in its boot image before it has a filesystem, a console, or a scheduler. The first Sigmal compiler must be usable in that setting. It will be a Rust library with a C ABI to the same compiler. Both callers can check a unit, emit a relocatable object with LLVM, or obtain a final artifact linked by LLD. The compiler, the selected LLVM target backend, and the corresponding LLD driver can all be linked into the host image.

## A compile request in a kernel

Consider a kernel that wants a bare Wasm module exporting `answer`. The Sigmal entry calls a foreign function `other` that returns 42. The boot image contains a relocatable Wasm object defining `other`.

1. The kernel supplies working memory through its allocator, a resolver root for the Sigmal units, and a build description selecting wasm32, the export, and the object that defines `other`. A table maps each requested logical identity to bytes in the image. Looking up a unit and supplying an object to the linker have different contracts, even when both read the same table.
2. The compiler resolves and checks the entry. LLVM emits its Wasm object into memory. The compiler gives LLD that buffer and the supplied object in the order specified by the build. LLD resolves the call to `other` and writes the complete module into memory.
3. The library returns the artifact and its length to the kernel. The kernel can retain the bytes, send them elsewhere, or pass them to a Wasm engine. Compilation ends when the bytes are delivered. Loading a native image or executing generated code requires a separate host decision.

The same request can use database rows, an object store, or files through caller-supplied providers. A memory-only host needs no temporary files, file descriptors, standard streams, or subprocesses at any step, including backend initialization and cleanup. If the selected target needs startup objects, archives, or a linker script, the build identifies them and the provider supplies them. An absent input produces a diagnostic naming the logical input. Searching a host SDK, working directory, or environment variable would make the result depend on inputs the caller never supplied. References inside supported formats use the same provider, including [external archive members](compilation.md#when-an-archive-refers-to-an-external-member). [Compile-unit resolution](compile-units.md#resolver) · [Build snapshots](compilation.md#comparing-build-inputs)

## What the host provides

The freestanding build must support a synchronous call on one thread. The host supplies working memory and access to the requested inputs. Diagnostics return to the caller. A build can include only the target backends and linker drivers it needs, so an x86 kernel that only emits Wasm can omit native code generation. Document the host ABI, allocator and alignment requirements, and any Rust or C++ runtime support that must be linked into the image. The port must implement that support with the facilities available in the kernel. Measure the linked image size, peak working memory, and stack use for the kernel fixture before claiming that it fits a particular machine.

Rust and C callers use the same logical request, artifact formats, and failure rules. A C caller can pass a storage callback with its own context pointer and exchange byte buffers with explicit lengths. Specify how long each input buffer must remain valid and how the caller releases a returned artifact or diagnostic using the allocator that owns it. Callbacks return normally across the ABI. A missing unit, invalid source, unsupported target, or ordinary link failure must return control to either caller with a diagnostic and no successful artifact. A later request must be able to succeed after these errors. A port must specify what the host can do after a backend crash or an exhausted heap. Honor the driver’s indication that it can no longer accept requests.

A storage callback may take an opaque logical identity. When it takes a Sigmal key, it must preserve the whole symbol, including its constructor and any embedded zero. A local symbol passed through a record retains its producer and introduction, including when the record forwards a field from another unit. [Imported local keys](compile-units.md#looking-up-a-root-field-with-an-imported-local-symbol) · [Resolver key examples for both interfaces](compile-units.md#dots-and-embedded-zeros-in-resolver-keys)

### Reading exactly the supplied bytes

A successful byte lookup grants read access to exactly the supplied length. The buffer can be read-only and the next byte can be inaccessible. An adapter that needs alignment, writable storage, or a trailing zero must obtain those properties itself. In particular, a compiler cannot call `strlen` on a compile unit or expose a padding byte to the lexer. A successful lookup of zero bytes and a missing key have different outcomes. [Compile-unit results](compile-units.md) · [Source encoding](core/source-tokens.md#source-text-and-bare-names)

For a check-only request, put the bytes `34 32 FF` (hex) in the provider. Return only the first two bytes and expect the value `42 : Nat`. Return all three and expect an invalid UTF-8 diagnostic. Return a present source of length zero and expect `unit : Unit`. Omit the logical source instead and expect a resolution error. Supplying a zero-length buffer for a required relocatable object produces a format diagnostic. [Object input requirements](#when-a-build-requires-a-relocatable-object)

A host can also assemble a complete source buffer from several parts before passing it to the compiler. The source fixtures exercise splits inside tokens, a failed read inside a UTF-8 sequence, and a read that stops at an apparent closing fence. [Source partitions](core/source-tokens.md#checking-a-source-delivered-in-pieces) · [Comment fences](core/source-tokens.md#a-closing-fence-at-a-chunk-boundary)

### When a build requires a relocatable object

A build can require an object even if it contributes no symbols. The input must be a relocatable object for the selected target. The provider reports whether the key exists and supplies the bytes. The compiler checks what those bytes contain. The same logical name can designate a different kind of input in a different build. [Comparing build inputs](compilation.md#comparing-build-inputs)

The [hosted fixture](#what-the-backend-tests-cover) links `entry.o`, `member.o`, and `extra.o`. The first two suffice to implement `answer() = 42`. To make the third object, LLVM compiles an IR module with no definitions. The resulting object has a format header and occupies more than zero bytes. With the other inputs fixed, the Rust and C embedding interfaces must agree on these outcomes for the required key.

| What the provider supplies for `extra.o` | Outcome |
| --- | --- |
| The object emitted from the empty module | Link succeeds. The fixture records that it supplied the object, and calling `answer()` returns 42. |
| The key is absent | Report the missing logical input. |
| The key is present with zero bytes | Report an object-format error for `extra.o`. |
| An ordinary archive with no members, or the final artifact from the first link | Report an object-format error. Each is valid in its own role. |
| A relocatable object from the other backend, or one from the same backend for wasm64 or 32-bit x86 | Report an object-format error for the requested target. |
| The original object supplied again | Link succeeds and reproduces the first artifact byte for byte with the same build inputs. |

The caller retains the bytes of the first successful artifact while it makes these requests. A failed call gives it a diagnostic and no new artifact. After restoring the original objects, the caller compares the new result with the retained bytes.

Checking only that `answer()` still works would miss an input error here. With the adapter’s object check removed, LLD 20.1.8’s ELF driver interpreted the zero bytes as an empty linker script. A C caller loaded the resulting library and got 42. The Wasm driver reported an unknown file type for the same bytes. The fixture checks the object kind as it hands the supplied buffer to the driver, before the driver can reinterpret it. Target features and symbol resolution still have to agree at link time. [ELF input classification](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/ELF/Driver.cpp#L241-L253) · [Wasm input classification](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L329-L339)

### When the provider cannot finish a lookup

At the provider boundary, both Rust and C distinguish three outcomes. A lookup can supply the complete input, establish that the logical key is absent, or fail before the provider can answer. This applies to optional inputs too. Suppose a provider delivers `42` and then reports that the source read failed. Those bytes happen to form a valid compile unit. The compiler can retry the read or use a copy verified against the pinned input. If it cannot establish that it has the complete source, it returns an input diagnostic and no checked value. When the provider completes a later read of exactly those two bytes, the value is `42 : Nat`.

The [hosted fixture](#what-the-backend-tests-cover) gives LLD an empty archive named `inputs.a`. The driver asks whether its optional companion `inputs.imports` exists. For an entry that returns 42 directly, confirming absence allows the link to succeed. If the provider fails during that query, LLD 20.1.8 still returns success and commits a complete module to the adapter's private buffer. Its Boolean existence check gives the same answer in both cases. The adapter records the provider error on that request and returns a diagnostic naming `inputs.imports` without delivering the module. Once the provider confirms absence again, the new request reproduces the original bytes. [LLVM’s existence check](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/include/llvm/Support/FileSystem.h#L450-L458)

Change the entry so it calls `hostValue`, which appears on the complete import list. An absent list and a present empty list both leave the symbol unresolved. The driver reads the empty list only after the provider confirms its presence. If the provider fails after delivering the first ten bytes, `hostValue` followed by LF, the request returns an input diagnostic. The same ten bytes, supplied as a complete one-line list, permit the import. Retrying with the complete pinned list reproduces the successful module. Replacing the list with one that names only `unused`, or removing it in a later snapshot, makes the link fail again. A failed lookup supplies no evidence for caching absence. [Build snapshots](compilation.md#comparing-build-inputs)

## Adapting LLVM and LLD

LLVM provides `LLVMTargetMachineEmitToMemoryBuffer` for relocatable objects. LLD exposes an in-process driver, but its output and diagnostic streams alone do not supply storage for a linked artifact. In LLVM 20.1.8, the Wasm and ELF writers open the selected output name through `FileOutputBuffer`. The reference implementation must adapt the pinned drivers wherever they read, probe, or write storage. A private in-memory filesystem is one possible implementation if it handles every such access and never falls back to the host. Only options whose storage and runtime requirements the embedding supports may reach those drivers. [LLVM object emission](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/include/llvm-c/TargetMachine.h#L215-L216) · [LLD library entry](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/include/lld/Common/Driver.h#L31-L42) · [Wasm output](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Writer.cpp#L1725-L1737) · [ELF output](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/ELF/Writer.cpp#L2628-L2655)

### Optional import lists for Wasm archives

When LLD 20.1.8 sees a Wasm archive named `inputs.a`, it looks for a companion named `inputs.imports`. That list names symbols the linker may leave for the Wasm host to provide. A port supporting companion lists must answer the existence query and read the contents from the same logical snapshot. An absent list is an input observation too. A profile that omits this feature can disable the lookup. [Pinned Wasm archive lookup](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L302-L315) · [Import-list handling](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L261-L272)

In a hosted test, the archive member called `hostValue() -> i32`, for which there was no linked definition. With ordinary object reads and output writes already served from memory, the linker still tested whether `inputs.imports` existed in the working directory. Supplying the list only in memory then gave an undefined-symbol error. Creating a file at that name made the same request succeed, even though the actual list bytes still came from the provider.

After routing the probe to the provider, omitting the list gave the undefined-symbol error in either directory. Supplying the bytes `hostValue` followed by LF linked byte-identical modules in both directories, with no filesystem calls during the link. The module imported `env.hostValue : () -> i32`. Instantiation failed when that import was missing. A host function returning 67 made `answer()` return 67. The list permits an unresolved symbol at link time. The instantiating host still has to supply a function of the declared type. [Wasm binding failures](ffi.md#when-a-foreign-binding-fails)

The companion list applies to the whole link. The [hosted fixture](#what-the-backend-tests-cover) puts the call to `hostValue` directly in `entry.o` and supplies an archive with no members. The full list still permits the import. A build that checks which foreign imports it permits must account for companion lists even when the archive supplies no code.

The [diskless guest](#running-the-backends-in-a-guest-without-a-filesystem) also compiled the two LLVM inputs, constructed an ordinary archive in memory, and linked four requests in succession. Omitting the list failed, supplying it succeeded, and repeating both requests gave the same outcomes. The guest recorded zero filesystem or descriptor calls during that interval. Its 312-byte Wasm module matched the hosted result byte for byte.

To replay the linker behavior on a hosted system, copy the [fixture inputs](../examples/wasm-archive-inputs.txt) into an empty directory. These commands use LLVM and LLD 20.1.8.

```sh
split-file wasm-archive-inputs.txt src
llc -mtriple=wasm32-unknown-unknown -filetype=obj src/entry.ll -o entry.o
llc -mtriple=wasm32-unknown-unknown -filetype=obj src/member.ll -o member.o
llvm-ar rcsD inputs.a member.o
wasm-ld --no-entry --export=answer entry.o inputs.a -o answer.wasm
```

The last command reports an undefined `hostValue`. Copy `src/allowed.txt` to `inputs.imports` and rerun just that command. It now links successfully. A memory-backed port can use the same objects, archive, and list to check its own lookup behavior.

### Returning a complete artifact

A caller may have enough working memory to link an artifact and still lack space to keep the result. A port that accepts an output-size limit can check it when LLD asks for a buffer of a known size. That limit applies to the artifact bytes. The linker also needs working memory.

With LLD 20.1.8, refusing to create the output buffer returned an ordinary link error for both Wasm and ELF. Refusing the final buffer commit had a different outcome. The ELF driver reported an error. The Wasm writer called its fatal-error handler, and the hosted test process exited before the library call returned. [Wasm output creation and commit](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Writer.cpp#L1718-L1737) · [ELF output commit](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/ELF/Writer.cpp#L356-L362)

One adapter keeps the writable buffer private to the request. It checks the limit before allocating that buffer. At the linker’s commit step, it transfers the completed allocation into the request result without allocating or calling the host. Once the driver returns success, the adapter can hand the bytes to the caller. If the port delivers to a fallible destination, that destination can decline the bytes at this point and the adapter can return a delivery error. Receiving bytes successfully and later choosing to store them are separate operations.

The test export returned 42. Its Wasm module occupied 261 bytes and its ELF shared object 1,840 bytes. For each target, a limit one byte below the artifact size returned an error, and the exact limit produced the original bytes. A destination that declined delivery received no successful artifact. The next request completed and reproduced the original bytes. These cases exercise the output limit and delivery contract. Heap exhaustion elsewhere in LLVM or LLD still needs the port’s own failure contract.

## Acceptance test

Boot a freestanding test host with the compiler linked in, one thread, and only memory-backed inputs. Neither the compiler nor its dependencies can rely on an OS loader or filesystem at startup. Invoke the Rust API and the C ABI, check the unit, request its relocatable object, and then request the linked artifact. Exercise the Wasm module above and the corresponding x86-64 ELF shared library. For both, require `other` to resolve at link time. An independent target caller checks that the exported `answer()` returns 42. It may run outside the kernel that compiled the artifact.

Repeat with the logical object present but defining an unrelated symbol. Expect an unresolved-`other` diagnostic. Remove the required object entirely and expect a missing-input diagnostic. Restore it and repeat the successful build. Requests with different stores must not pick up each other’s objects. In reproducible mode, two stores supplying the same logical snapshot must produce identical final bytes for the same target. [Reproducible builds](compilation.md#reproducible-builds)

### What the backend tests cover

The [hosted backend fixture](../examples/hosted-memory-link.txt) gives LLVM three IR buffers. The first defines `answer` and calls `other`. The second defines `other` and returns 42. The third has no definitions. LLVM 20.1.8 emits each object into memory for each target. The adapter supplies the object buffers, handles output creation and removal, and keeps the final bytes in memory. For a separate Wasm archive build it also handles the companion-list probe and read. Each LLD driver runs on one thread. Removing `member.o` gives a missing-object diagnostic. Replacing it with a valid object that defines an unrelated function gives an unresolved-`other` diagnostic. Changing only `extra.o` exercises the [required object cases](#when-a-build-requires-a-relocatable-object).

To run the fixture on x86-64 Linux, place the input bundle in an empty directory. Use matching LLVM and LLD 20.1.8 development packages with the WebAssembly and X86 backends, shared LLVM, static LLD archives, and the zlib and zstd development libraries. Put the LLVM tools on `PATH`. If the LLD headers and archives are installed under another prefix, set `LLD_PREFIX` to that directory. The linker flags in `wrap.rsp` name C++ symbols from this build and require a GNU-compatible ELF linker. A port using another version or ABI must check where its drivers access storage. [LLD library entry and return status](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/include/lld/Common/Driver.h#L31-L42)

```sh
split-file hosted-memory-link.txt src
lld_prefix=${LLD_PREFIX:-$(llvm-config --prefix)}
c++ $(llvm-config --cxxflags) -DNDEBUG -I"$lld_prefix/include" \
    src/adapter.cpp @src/wrap.rsp -o adapter -Wl,--start-group \
    "$lld_prefix/lib/liblldWasm.a" "$lld_prefix/lib/liblldELF.a" \
    "$lld_prefix/lib/liblldCommon.a" -Wl,--end-group \
    $(llvm-config --ldflags --libs all --system-libs) -lz -lzstd
```

Run the adapter under `strace`. The markers bracket LLVM target initialization, object emission, and the object and archive link requests. Between them, the trace check allows anonymous memory mappings with descriptor −1. It reports any other traced pathname, descriptor, or process call and fails if either marker is missing. The caller then saves the returned buffers. Use a C caller for the ELF shared object and WABT for the Wasm modules.

```sh
strace -f -o calls.log -e trace=%file,%desc,%process ./adapter
awk -f src/interval.awk calls.log
cc src/caller.c ./returned.so -o check-native
./check-native
wasm2wat returned.wasm -o returned.wat
cat returned.wat src/answer.wast > check.wast
wast2json check.wast -o check.json
spectest-interp check.json
```

The native and bare Wasm callers both obtained 42. Supplying conflicting files named `member.o` and `inputs.imports` in the working directory preserved the diagnostics and all three returned artifacts. The trace showed no filesystem access or child process during the measured interval. With the final-output adapter removed, LLD opened a temporary file during the first link and the trace check failed. The hosted runtime still used allocation, synchronization, and CPU-affinity queries. The fixture covers ordinary object inputs and one empty Wasm archive. The guest and output-delivery tests exercise other embedding requirements.

The archive build returns `imported.wasm`. Use the same module under four different hosts. WABT rejects instantiation if `env.hostValue` is absent or takes an extra `i32` argument. With the required `() -> i32` signature, hosts that return 67 and 91 give those respective results when they call `answer()`. The permission list decides whether the linker may leave the import unresolved. The instance supplies the function that actually runs.

```sh
wasm2wat imported.wasm -o imported.wat
sed -e '/^LINKED_MODULE$/r imported.wat' -e '/^LINKED_MODULE$/d' \
    src/import-calls.wast.in > import-calls.wast
wast2json import-calls.wast -o import-calls.json
spectest-interp import-calls.json
```

### Running the backends in a guest without a filesystem

An x86-64 guest booted a single static ELF image containing the LLVM and LLD libraries, their C and C++ runtimes, and a small implementation of the runtime services they used. QEMU loaded the image through the 32-bit PVH entry point with one CPU, 192 MiB of RAM, and no disk or network device. A C caller and a `no_std` Rust caller used the same C ABI to a test adapter. Their inputs were two LLVM IR units held in memory. This tests the backend portion of the proposed Sigmal library. [x86 direct boot ABI](https://github.com/xen-project/xen/blob/master/docs/misc/pvh.pandoc)

```llvm
; First unit
declare i32 @other()
define i32 @answer() {
  %value = call i32 @other()
  ret i32 %value
}
```

```llvm
; Second unit. The next caller can supply 43 here.
define i32 @other() { ret i32 42 }
```

The guest initialized both targets, emitted relocatable objects, and ran the Wasm and ELF linkers. Each request exercised the missing object, the unresolved symbol, and the successful retry. After each link test returned its buffer, the harness copied it to an observation port. Outside the guest, a Wasm interpreter invoked the export and a native C caller invoked the ELF shared object. Both obtained 42 from the C caller’s inputs and 43 from the changed Rust inputs. Supplying the original definition from Rust reproduced the C caller’s bytes for each target. Changing the guest heap’s starting address and the runtime’s startup seed also preserved all six buffers. The outputs needed no target C runtime.

The guest ran the libraries’ Linux-targeted runtimes against its own service implementation. It supplied heap and anonymous page allocation, thread-local storage, a one-CPU affinity mask, and the single-threaded wake operations these requests used. The runtime received fixed test bytes during startup. It also tried to read `/proc/self/exe` and probe standard error. All three path or descriptor calls failed, and startup continued. The guest recorded no such calls from target initialization through code generation or linking, including the two ordinary link failures. Other linker options and crash paths need their own tests.

| Measurement for this two-target guest | Observed value |
| --- | --- |
| Stripped static boot image, including the runtimes | 112,816,008 bytes (107.6 MiB) |
| Peak combined heap-break growth and active anonymous mappings, from process-style startup to exit | 2,306,048 bytes |
| Extent of the application stack touched, measured against a fill pattern after the run | 19,880 bytes |

The allocation figure excludes the loaded image, zero-initialized static storage, page tables, and stacks. The stack measurement covers the application stack on which LLVM and LLD ran. The boot code and service calls used separate stacks. These figures describe the two small IR inputs and this build of the libraries. The acceptance test still needs the Sigmal frontend, its public Rust and C interfaces, and measurements on representative compile units.

### Including only the Wasm target

An x86-64 kernel that emits only Wasm needs LLVM’s WebAssembly target. Its own CPU architecture need not appear in the compiler’s output target list. LLD 20.1.8’s Wasm driver initializes every backend configured into that driver, even for a link containing only relocatable objects. Selecting the Wasm linker entry point alone can therefore pull other code generators into a static image. LLVM’s `LLVM_TARGETS_TO_BUILD` setting controls the configured list. [LLD Wasm driver initialization](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L80-L89) · [LLVM target configuration](https://releases.llvm.org/20.1.0/docs/CMake.html#llvm-related-variables)

Two builds of the same Wasm-only exercise used the pinned driver source and static LLVM libraries. The first driver registered the distribution’s configured targets. The second was compiled with WebAssembly as its sole target and linked with the other target archives omitted. After linking a module, a request for an x86-64 code generator succeeded in the first guest and reported an unavailable target in the second.

| Wasm-producing x86-64 guest | Stripped boot image |
| --- | ---: |
| Driver with the full target list | 109,547,400 bytes (104.5 MiB) |
| Driver with only WebAssembly | 37,494,920 bytes (35.8 MiB) |

The smaller image completed the C and Rust calls, both ordinary link failures, and the successful retries in a 56 MiB guest. Its three returned Wasm modules matched the larger guest’s bytes and the previously exercised modules returning 42, 43, and 42. It recorded no path or descriptor calls during compilation. Runs with 48 and 52 MiB did not complete in this harness. The smallest usable RAM budget for a production port remains unmeasured.
