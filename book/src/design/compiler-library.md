# Embedding the reference compiler

A freestanding kernel can have a heap and a table of compile units in its boot image before it has a filesystem, a console, or a scheduler. The first Sigmal compiler must be usable in that setting. It will be a Rust library with a C ABI to the same compiler. Both callers can check a unit, emit a relocatable object with LLVM, or obtain a final artifact linked by LLD. The compiler, the selected LLVM target backend, and the corresponding LLD driver can all be linked into the host image.

## A compile request in a kernel

Consider a kernel that wants a bare Wasm module exporting `answer`. The Sigmal entry calls a foreign function `other` that returns 42. The boot image contains a relocatable Wasm object defining `other`.

1. The kernel supplies working memory through its allocator, a resolver root for the Sigmal units, and a build description selecting wasm32, the export, and the object that defines `other`. A table maps each requested logical identity to bytes in the image. Looking up a unit and supplying an object to the linker have different contracts, even when both read the same table.
2. The compiler resolves and checks the entry. LLVM emits its Wasm object into memory. The compiler gives LLD that buffer and the supplied object in the order specified by the build. LLD resolves the call to `other` and writes the complete module into memory.
3. The library delivers the artifact bytes and their length to the kernel. The kernel can keep its own copy, send the bytes elsewhere, or pass them to a Wasm engine while they are valid. Compilation ends when the bytes are delivered. Loading a native image or executing generated code requires a separate host decision.

The same request can use database rows, an object store, or files through caller-supplied providers. A memory-only host needs no temporary files, file descriptors, standard streams, or subprocesses at any step, including backend initialization and cleanup. If the selected target needs startup objects, archives, or a linker script, the build identifies them and the provider supplies them. An absent input produces a diagnostic naming the logical input. Searching a host SDK, working directory, or environment variable would make the result depend on inputs the caller never supplied. References inside supported formats use the same provider, including [external archive members](compilation.md#when-an-archive-refers-to-an-external-member). [Compile-unit resolution](compile-units.md#resolver) · [Build snapshots](compilation.md#comparing-build-inputs)

### Choosing which result to request

The Rust and C APIs let a caller choose a checked unit, a relocatable object, or a linked artifact. Each request needs the inputs for the result it promises.

The target belongs to the build request. A Windows import library or a macOS text stub can arrive from the same provider as a Sigmal unit or an object. A host with only in-memory storage can supply those bytes under their logical keys. For a [Windows executable](operating-systems.md#an-x86-64-windows-console-executable), linking against an import library records the DLL and symbol names in the image. A request that also packages the DLL must identify the implementation bytes it wants to distribute. An install name such as `@rpath/libprobe.dylib` is literal target data. The linker adapter must preserve it even if the host contains a file named `rpath/libprobe.dylib`. Changing the storage key for a macOS text stub also preserves the dependency named inside it. [Embedded macOS link](embedded-backend-tests.md#linking-an-arm64-macos-library-from-buffers) · [Cross-linking with explicit target inputs](compilation.md#cross-linking-windows-and-macos-without-a-vendor-sdk)

| Requested result | What a kernel host can expect |
| --- | --- |
| Checked unit | Given the unit, its kernel profile, and the dependencies needed to check it, obtain its checked value and type. A unit can return a proof or a type with no foreign representation. Checking a target-independent unit requires no code generator, linker, target ABI, or export description. |
| Relocatable object | Supply the target, lowering inputs, and ABI bindings for the selected code. When compiling `answer`, LLVM emits a relocation for its call to `other`. The compiler needs the checked binding, external name, and signature of `other`. The host can supply the function body at a later link. |
| Linked artifact | Supply the link plan and the inputs it requires. If the plan requires a definition of `other`, an object defining only `unrelated` leaves the call unresolved. A compatible definition returning 42 lets the caller invoke `answer()` and get 42. A definition returning 41 can satisfy the same linker reference. |

For a check-only test, supply the [closed identity proof](core/kernel.md#replaying-a-closed-identity-proof) with code generation and linking unavailable. The [bare Wasm fixture](embedded-backend-tests.md#checking-a-proof-without-a-backend) returns the checked term and type. Changing just the claimed endpoint from zero to its successor gives a type error. Changing both endpoints and the witness gives a valid proof at one, which still fails a request for the proof at zero. A proof that uses [a target-sized word](checked-interfaces.md#replaying-a-proof-about-a-target-sized-word) also needs its producer’s resolved width and word operations. Those are inputs to checking even on a host with a different word width. A [conditional proof](core/index.md#checking-an-imported-declaration-again) keeps its assumptions when a later link resolves a foreign symbol.

An object returned by a completed request can be an explicit input to a new link with its own snapshot. A request already building a final artifact must use its original pinned inputs or report which input is unavailable. Reproducible builds using both routes must agree byte for byte when the object bytes, logical identities, ordered link inputs, settings, and pinned toolchain agree. [One snapshot through linking](compilation.md#one-snapshot-from-resolution-through-linking) · [Testing object-only requests](embedded-backend-tests.md#linking-an-object-returned-by-the-hosted-fixture)

## What the host provides

The freestanding build must support a synchronous call on one thread. The host supplies working memory and access to the requested inputs. Diagnostics return to the caller. A build can include only the target backends and linker drivers it needs, so an x86 kernel that only emits Wasm can omit native code generation. Document the host ABI, allocator and alignment requirements, and any Rust or C++ runtime support that must be linked into the image. The port must implement that support with the facilities available in the kernel. Measure the linked image size, peak working memory, and stack use for the kernel fixture before claiming that it fits a particular machine.

Rust and C callers use the same logical request, artifact formats, and failure rules. A C caller can pass a storage callback with its own context pointer and exchange byte buffers with explicit lengths. The [synchronous callback contract](#how-long-a-callback-can-use-the-bytes) covers input, artifact, and diagnostic bytes. For a relocatable object or linked artifact, the caller can also [take ownership of the output buffer](#taking-ownership-of-an-artifact). Callbacks return normally across the ABI. A missing unit, invalid source, unsupported target, or ordinary link failure must return control to either caller with a diagnostic and no successful artifact. A later request must be able to succeed after these errors.

If the caller gives the checker a finite work allowance and the checker uses it up, both APIs report an incomplete check. The caller can retry the same input with a larger allowance. A cache must preserve that distinction. In the kernel fixture, the same one-step allowance leaves two result claims unsettled. With two steps the checker accepts one claim and rejects the other. [Checking with a finite allowance](core/kernel.md#when-a-finite-allowance-settles-the-whole-check)

A storage callback may take an opaque logical identity. When it takes a Sigmal key, it must preserve the whole symbol, including its constructor and any embedded zero. A local symbol passed through a record retains its producer and introduction, including when the record forwards a field from another unit. [Imported local keys](compile-units.md#looking-up-a-root-field-with-an-imported-local-symbol) · [Resolver key examples for both interfaces](compile-units.md#dots-and-embedded-zeros-in-resolver-keys)

### What a request returns

A host can branch on the outcome of a single request without inspecting diagnostic text. The first C interface uses a signed 32-bit integer. The Rust interface preserves the same outcomes. A Rust binding can receive the integer in a transparent wrapper and match the values it knows. Zero is the only success. Callers receiving an unfamiliar nonzero value treat the request as failed and can retain the original number. [C declarations](../examples/hosted-memory-link.txt) · [Rust layout for fieldless enums](https://doc.rust-lang.org/reference/type-layout.html#reprc-field-less-enums)

```c
{{#include ../examples/hosted-memory-link.txt:status_codes}}
```

| Outcome | What the caller has established |
| --- | --- |
| `SIGMAL_OK` | The requested operation finished. A check produced a checked value and type. An artifact request completed its selected handoff. |
| `SIGMAL_REJECTED` | The frontend or checker established a violation for these inputs, resolver and profile. Examples include malformed source at a verified revision and an ill-typed proof. |
| `SIGMAL_CHECK_INCOMPLETE` | A finite checking allowance ran out before the checker settled the judgment. A larger allowance can settle the same input either way. |
| `SIGMAL_INPUT_MISSING` | The request needs a logical input whose absence the configured lookup established. A miss in one cache can still be satisfied by a mirror. |
| `SIGMAL_PROVIDER_FAILED` | A required lookup or read could not finish. This includes a provider unable to establish whether an optional companion exists when the link depends on that answer. |
| `SIGMAL_REQUEST_FAILED` | Another ordinary failure prevented completion. Examples include an unsupported build target, an unresolved foreign symbol, and a destination that declined the artifact. The diagnostic gives the reason. |

For example, the resolver can establish that a required unit is missing, fail while reading it, or supply a complete record type that lacks the requested field. These yield `SIGMAL_INPUT_MISSING`, `SIGMAL_PROVIDER_FAILED`, and `SIGMAL_REJECTED` respectively. For a unit whose only bytes so far are `42`, a failed read leaves the result unsettled even though the prefix would make a valid unit. The request may still succeed if it recovers the complete pinned input. [Resolver examples](compile-units.md#selecting-a-unit-before-fetching-its-source) · [Incomplete reads](#when-the-provider-cannot-finish-a-lookup)

A build can check its entry successfully and still fail at link time. The outcome describes the requested build. If a provider failed to finish a required read, an LLD return code of zero and even a privately committed output buffer cannot establish success. An ordinary failure returns no new owned handle. A borrowing receiver that declined an offer keeps responsibility for any bytes it already wrote. A request can stop at a conclusive failure. When it has encountered several independent failures, the status identifies one cause established by that request. Each nested call returns its own outcome to its caller. A port's [terminal failure contract](#when-the-linker-can-run-again) covers paths on which the library cannot return.

To check the distinction at a finite allowance, replay the same application with two proposed result types. At one step each request returns `SIGMAL_CHECK_INCOMPLETE`. At two steps the original claim gives `SIGMAL_OK` and the changed claim gives `SIGMAL_REJECTED`. Caching either one-step result as a rejection would give the wrong answer for the first claim. The [checker fixture](core/kernel.md#when-a-finite-allowance-settles-the-whole-check) supplies both judgments. The [hosted C and Rust callers](embedded-backend-tests.md#keeping-an-artifact-after-the-request) exercise the build outcomes.

### How long a callback can use the bytes

The synchronous borrowing interface lends bytes for one invocation of the callback that receives them. It uses the same rule in both directions.

| Who supplies the bytes | Who can use them, and until when |
| --- | --- |
| A storage provider calls the compiler’s input callback. | The compiler can read the offered range until that callback returns. The provider may then overwrite the row, even before the enclosing lookup returns. If LLVM or LLD will read it later, the compiler must have secured storage valid for that later use. |
| The compiler calls the host’s artifact or diagnostic callback. | The host can read the offered range until its callback returns. To retain the bytes, it can copy them into its own storage during the call. Accepting or declining the offer ends the same borrow when the callback returns. |

The supplier keeps the range live and unchanged throughout the callback, including any nested calls it makes. The provider can reuse the row or invoke the same exclusively borrowed receiver again only after the active callback returns. Each side keeps its callback context valid through the last call that can use it. Neither side frees the other’s borrowed storage.

At the C boundary a present empty range may have a null pointer. A non-null pointer with length zero also denotes an empty range. For a positive length the supplier must grant access to that many consecutive initialized bytes. A Rust adapter that constructs one borrowed slice needs the whole range in one allocation, within the slice size limit. It maps a zero length to `&[]` before forming a slice from a foreign pointer. [Rust slice construction](https://doc.rust-lang.org/core/slice/fn.from_raw_parts.html#safety)

The callback’s return ends access to its bytes. The enclosing operation determines what was delivered. For a chunked input, receiving an empty chunk does not establish that the provider finished the input, and a later provider error invalidates an incomplete read. When the caller selects borrowed delivery for a successful link, the artifact receiver gets one offer of the complete bytes. If the request fails on input or linking, the caller gets a diagnostic and the artifact receiver gets no call. If the receiver declines, the caller gets a delivery error. Returning from the callback cannot undo a side effect the receiver already performed. [Input completion](#when-the-provider-cannot-finish-a-lookup) · [Artifact delivery](#returning-a-complete-artifact) · [Rust and C lifetime test](embedded-backend-tests.md#borrowing-a-row-in-rust)

### Locating a diagnostic in source

When a Rust or C caller receives a source location, it must be able to identify **which source, which revision, and which bytes** the location cites. Each range carries that association, including a related location in another unit. A host reading one unit can supply the identity and revision in its callback context. A resolver-scoped identity must retain that scope. A snapshot handle serves the same purpose if it pins the particular input and the host can still use it. The unit’s key alone can select a newer revision on the next lookup. [Resolver inputs](compile-units.md#requests-dependencies-and-cycles)

Use a half-open range `[start, end)` of zero-based byte offsets. For byte delivery, count the bytes supplied for the unit. For decoded scalar delivery, count the bytes in the UTF-8 encoding of the supplied scalars. Count the initial BOM when present, both bytes of CR LF, and the written bytes of an escape. Lexing may discard or decode them later. A host that keeps UTF-16, displays columns, or reads a formatted copy translates from the cited source coordinates. Offsets must fit the reported source extent without wrapping. A valid text span begins and ends at scalar boundaries. An encoding error can identify malformed bytes directly. [Source encoding](core/source-tokens.md#source-text-and-bare-names)

For example, deliver an initial BOM, the ASCII text `U = #{ Z; };`, CR LF, U+2003 EM SPACE, and `U.Bad`. The source has 25 bytes. The unknown constructor key occupies `[22,25)`. If a new revision ends in `U.Z` followed by two spaces, the old range still fits but selects different text. To render the earlier diagnostic, use the pinned revision or an excerpt copied from it while its bytes were available. The [C caller](../examples/check-reader-location.c) checks this case and a different unit with identical source bytes. The [replay script](core/kernel.md#reading-the-proof-from-sigmal-source) exercises the same buffer reader from Rust and C.

The [three-unit reader](compile-units.md#reading-the-three-units-from-source) reports which unit owns the range. It uses `None` for a range in the entry source. The caller keeps the table for that request. A lookup error also names the key the reader tried to resolve.

In the following tests, bytes `[9,11)` in the wrapper `.api` have three different [outcomes](#what-a-request-returns). The last example omits spaces around `=` to put the field name at the same offset.

| Source of `.api` | What the reader learns | Outcome |
| --- | --- | --- |
| `&{ id = .id; }` | The resolver confirms that the producer `id` is absent. | `SIGMAL_INPUT_MISSING` |
| `&{ id = .id; }` | The provider fails while delivering `id`. | `SIGMAL_PROVIDER_FAILED` |
| `&{ id=.x.no; }` | The resolver supplies `.x` with only an `id` field. The projection `no` fails. | `SIGMAL_REJECTED` |

If the producer arrives in full but contains just the unbound name `missing`, the error points to `[0,7)` in `.id` itself. The same text and offsets in the entry unit would identify a different error. The [Wasm caller](embedded-backend-tests.md#reading-source-from-a-reusable-c-buffer) also tests a read that fails just before the end of a UTF-8 sequence.

A missing token can be cited at the end of a complete unit with `[len,len)`. For the complete byte input `28 F0 9F`, the reader instead cites the two bytes of an unfinished UTF-8 sequence at `[1,3)`. If the provider stops after that prefix without confirming the end, report an input failure unless the full input can be recovered. A range attributed to the selected revision needs a verified source prefix. [Incomplete input](#when-the-provider-cannot-finish-a-lookup) A confirmed missing unit can be identified by its logical key without a source range. A [local symbol’s identity](core/symbols.md#identity-of-a-local-symbol) uses its normalized defining site and survives changes to these source offsets.

### Reading exactly the supplied bytes

A successful byte lookup grants read access to exactly the supplied length. The buffer can be read-only and the next byte can be inaccessible. An adapter that needs alignment, writable storage, or a trailing zero must obtain those properties itself. In particular, a compiler cannot call `strlen` on a compile unit or expose a padding byte to the lexer. A successful lookup of zero bytes and a missing key have different outcomes. [Compile-unit results](compile-units.md) · [Source encoding](core/source-tokens.md#source-text-and-bare-names)

For a check-only request, put the bytes `34 32 FF` (hex) in the provider. Return only the first two bytes and expect the value `42 : Nat`. Return all three and expect an invalid UTF-8 diagnostic. Return a present source of length zero and expect `unit : Unit`. Omit the logical source instead and expect a resolution error. Supplying a zero-length buffer for a required relocatable object produces a format diagnostic. [Object input requirements](#when-a-build-requires-a-relocatable-object)

The [C reader test](../examples/check-reader-location.c) checks a present empty source twice, once with a null pointer and once with the address of a nonempty row. Both calls supply length zero. Each delivers the [implicit `Unit` result](core/kernel-inductives.md#checking-an-implicit-result) once and issues no diagnostic. The test counts callbacks separately for every call. Two results for the null pointer and none for the other pointer would give the right total and still fail.

The same test supplies four revisions from prefixes of one row without a terminator. The row contains `24 7B 30 7D E2 80 83 FF`. Its first four bytes spell `${0}`, and the next three encode U+2003 EM SPACE.

| Supplied length, in call order | Reader result |
| --- | --- |
| 4 | The universe at level zero. |
| 6 | Incomplete UTF-8 scalar at `[4,6)`. |
| 8 | Invalid byte at `[7,8)`. |
| 7 | The same universe. The reader skips the trailing space and the invalid byte lies outside the input. |

Each call confirms the end of that revision. The six-byte input is a complete delivery, so the reader must diagnose its truncated scalar. [Reading from C on bare Wasm](embedded-backend-tests.md#reading-sigmal-source-in-a-bare-wasm-host)

A second row contains `3A 3A 00 0A 24 7B 30 7D FF`. The first two bytes start a line comment. The zero byte belongs to the comment, which ends at LF. With length eight the reader reaches `${0}` and returns the universe at level zero. With length nine it reports invalid UTF-8 at `[8,9)`. Stopping at the zero byte would give an empty unit in both cases.

A host can also assemble a complete source buffer from several parts before passing it to the compiler. The source fixtures exercise splits inside tokens, a failed read inside a UTF-8 sequence, and a read that stops at an apparent closing fence. [Source partitions](core/source-tokens.md#checking-a-source-delivered-in-pieces) · [Comment fences](core/source-tokens.md#a-closing-fence-at-a-chunk-boundary)

A database cursor may have less scratch space than one object requires. In the hosted test, the provider lends at most five bytes at a time and reuses the same slot for the next offer. The adapter knows the row length, allocates one aligned LLVM buffer, and appends each chunk while the borrow is live. It hands the buffer to the driver once the lookup succeeds and the byte count matches. [C provider and linker test](embedded-backend-tests.md#a-c-provider-with-one-reusable-input-buffer)

### When a build requires a relocatable object

A build can require an object even if it contributes no symbols. The input must be a relocatable object for the selected target. The provider reports whether the key exists and supplies the bytes. The compiler checks what those bytes contain. The same logical name can designate a different kind of input in a different build. [Comparing build inputs](compilation.md#comparing-build-inputs)

The [hosted fixture](embedded-backend-tests.md#what-the-backend-tests-cover) links `entry.o`, `member.o`, and `extra.o`. The first two suffice to implement `answer() = 42`. To make the third object, LLVM compiles an IR module with no definitions. The resulting object has a format header and occupies more than zero bytes. With the other inputs fixed, the Rust and C embedding interfaces must agree on these outcomes for the required key.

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

A miss applies to the key and store that answered the lookup. If the resolver already selected a logical unit and revision, a cache miss leaves its bytes to be retrieved. The resolver can try a mirror for that revision. [Selecting a unit before fetching its source](compile-units.md#selecting-a-unit-before-fetching-its-source)

The [hosted fixture](embedded-backend-tests.md#what-the-backend-tests-cover) gives LLD an empty archive named `inputs.a`. The driver asks whether its optional companion `inputs.imports` exists. For an entry that returns 42 directly, confirming absence allows the link to succeed. If the provider fails during that query, LLD 20.1.8 still returns success and commits a complete module to the adapter's private buffer. Its Boolean existence check gives the same answer in both cases. The adapter records the provider error on that request and returns a diagnostic naming `inputs.imports` without delivering the module. Once the provider confirms absence again, the new request reproduces the original bytes. [LLVM’s existence check](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/include/llvm/Support/FileSystem.h#L450-L458)

Change the entry so it calls `hostValue`. An absent import list and a present empty list both leave the symbol unresolved. The driver reads the empty list only after the provider confirms its presence. A one-line list containing `hostValue` followed by LF permits the import. Replacing that name with `unused`, or removing the list in a later snapshot, makes the link fail again. [Build snapshots](compilation.md#comparing-build-inputs)

Now have the provider fail just after it delivers that first LF. Try this with the one-line list and with a list that has a second line. In both cases the adapter has received ten bytes. For the one-line list, even the expected length matches. The request has no content digest or verified copy of the list. The caller gets an input diagnostic and its artifact receiver gets no call. A failed lookup supplies no evidence for caching absence. Retrying with the complete pinned list reproduces the original module.

### Resuming a source read at a byte offset

A request selects a revision whose entire source is `"µA"`. The provider offers the first two UTF-8 bytes, `22 C2`, then reports a read failure. Meanwhile the live resolver switches to a revision containing `"éB"`. Both sources are five bytes long.

| First two bytes | Remaining bytes | Source the lexer sees |
| --- | --- | --- |
| `22 C2` from the selected revision | `B5 41 22` from that revision | `"µA"` |
| `22 C2` from the selected revision | `A9 42 22` from the live revision | `"©B"` |
| `22 C3` from the live revision | `B5 41 22` from the selected revision | `"õA"` |

All three candidates have type `Text`. Only the first supplies the requested source. A provider can resume at byte offset two when it can establish that the saved prefix and the complete remaining range both belong to the selected input. A versioned store can guarantee this for each successful range read. If an interrupted lookup leaves the prefix unverified, the compiler can still use the assembled bytes after checking the whole candidate against an independently pinned copy or content identifier. A matching length or a successful final callback alone cannot establish its identity.

A compiler can also restart the read from byte zero. When resuming at offset two, its decoder needs the pending `C2`; when restarting, it reads the opening quote and that byte again with fresh decoder state. Either route must check the same source. If the read failure prevents recovery, both APIs return `SIGMAL_PROVIDER_FAILED`. The partial scalar supplies no encoding error to cache against the selected revision. [Source delivery rules](core/source-tokens.md#checking-a-source-delivered-in-pieces) · [Database example](compile-units.md#selecting-a-unit-before-fetching-its-source)

The [bare Wasm test](embedded-backend-tests.md#resuming-inside-a-dependency-name) interrupts a read between the letters of `.id`. A mix of revisions can send the resolver to a different dependency even when every byte is ASCII.

## Adapting LLVM and LLD

LLVM provides `LLVMTargetMachineEmitToMemoryBuffer` for relocatable objects. LLD exposes an in-process driver, but its output and diagnostic streams alone do not supply storage for a linked artifact. In LLVM 20.1.8, the Wasm and ELF writers open the selected output name through `FileOutputBuffer`. The reference implementation must adapt the pinned drivers wherever they read, probe, or write storage. A private in-memory filesystem is one possible implementation if it handles every such access and never falls back to the host. Only options whose storage and runtime requirements the embedding supports may reach those drivers. [LLVM object emission](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/include/llvm-c/TargetMachine.h#L215-L216) · [LLD library entry](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/include/lld/Common/Driver.h#L31-L42) · [Wasm output](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Writer.cpp#L1725-L1737) · [ELF output](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/ELF/Writer.cpp#L2628-L2655)

Linker settings belong to the build request. The host process can have a different configuration of its own. If an adapter supplies private defaults to the linker, it must leave the host’s environment intact throughout the call. Temporarily clearing a process variable would also change what another component in the same host can read. The [hosted fixture](embedded-backend-tests.md#changing-the-host-process-environment) exercises this boundary with a version string and a request to write a linker archive.

### Optional import lists for Wasm archives

When LLD 20.1.8 sees a Wasm archive named `inputs.a`, it looks for a companion named `inputs.imports`. That list names symbols the linker may leave for the Wasm host to provide. A port supporting companion lists must answer the existence query and read the contents from the same logical snapshot. An absent list is an input observation too. A profile that omits this feature can disable the lookup. [Pinned Wasm archive lookup](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L302-L315) · [Import-list handling](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L261-L272)

In a hosted test, the archive member called `hostValue() -> i32`, for which there was no linked definition. With ordinary object reads and output writes already served from memory, the linker still tested whether `inputs.imports` existed in the working directory. Supplying the list only in memory then gave an undefined-symbol error. Creating a file at that name made the same request succeed, even though the actual list bytes still came from the provider.

After routing the probe to the provider, omitting the list gave the undefined-symbol error in either directory. Supplying the bytes `hostValue` followed by LF linked byte-identical modules in both directories, with no filesystem calls during the link. The module imported `env.hostValue : () -> i32`. Instantiation failed when that import was missing. A host function returning 67 made `answer()` return 67. The list permits an unresolved symbol at link time. The instantiating host still has to supply a function of the declared type. [Wasm binding failures](ffi.md#when-a-foreign-binding-fails)

The companion list applies to the whole link. The [hosted fixture](embedded-backend-tests.md#what-the-backend-tests-cover) puts the call to `hostValue` directly in `entry.o` and supplies an archive with no members. The full list still permits the import. A build that checks which foreign imports it permits must account for companion lists even when the archive supplies no code.

The [diskless guest](embedded-backend-tests.md#running-the-backends-in-a-guest-without-a-filesystem) also compiled the two LLVM inputs, constructed an ordinary archive in memory, and linked four requests in succession. Omitting the list failed, supplying it succeeded, and repeating both requests gave the same outcomes. The guest recorded zero filesystem or descriptor calls during that interval. Its 312-byte Wasm module matched the hosted result byte for byte.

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

The adapter keeps the writable buffer private to the request. It checks the limit before allocating the buffer. At LLD’s commit step it moves the allocation into the request without allocating or calling the host. It offers the bytes to the destination only after the driver succeeds and the adapter has checked for provider errors. If the destination declines, the compiler reports a delivery error. A caller that accepts the bytes and later writes them to a database handles that write under the database’s own contract.

For example, a kernel can accept the artifact into its own memory and send it to a serial device later. If the device accepts only a prefix, keep the first unsent byte as the starting point for the next write. Repeating the link and sending the whole reproducible artifact would repeat that prefix. [A finite plan for short writes](effects.md#sending-the-remaining-bytes-after-a-short-write)

The hosted fixture exercises both boundaries with the same artifact. Reducing the linker’s output limit by one byte prevents the call to the destination. Reducing the destination’s capacity by one byte lets the link finish, then the destination declines the full artifact. Restoring both capacities reproduces the original bytes. [Replaying delivery to a C caller](embedded-backend-tests.md#delivering-a-linked-artifact-to-a-c-caller)

### When the linker can run again

When `lldMain` returns in LLD 20.1.8, the adapter checks `canRunAgain` first. If it is true, the adapter can inspect `retCode` and the provider’s diagnostics. An unresolved symbol fails this request and permits another link. A zero return code still leaves the adapter responsible for checking every required input and delivering the complete artifact. [LLD’s library entry point](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/include/lld/Common/Driver.h#L31-L43)

If `canRunAgain` is false, LLD warns that memory may be corrupt and directs the embedding application to call `exitLld`. The adapter calls it immediately if it receives that result. The hosted fixture leaves LLVM’s process-wide crash recovery disabled. On a fatal path, LLD can terminate the process before `lldMain` returns at all. This is why the fixture allocates the output buffer before the Wasm writer’s final commit and makes that commit infallible. [LLD driver and cleanup](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/Common/DriverDispatcher.cpp#L165-L186) · [LLVM recovery on Unix](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/lib/Support/CrashRecoveryContext.cpp#L357-L390) · [LLD termination routine](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/Common/ErrorHandler.cpp#L78-L101)

A kernel port must document what happens if the backend can no longer run or exhausts its heap. With the compiler and kernel in one address space, a fatal failure can also end the caller’s execution. A port that promises recovery must explain how the caller, its allocator, and any artifacts it still owns survive the failure.

### Calling the linker from a host callback

Consider a Wasm link whose storage provider tries to link an ELF image while looking up `member.o`. Both drivers in LLD 20.1.8 use the same current-link context. A second compiler instance linked to that copy of LLD still shares the context. Waiting for the Wasm call to finish would leave the only thread waiting for its own provider to return. [LLD’s current-link context](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/Common/CommonLinkerContext.cpp#L16-L46)

The single-threaded hosted adapter returns a busy diagnostic directly to the nested caller before entering LLD. The inner provider and artifact receiver get zero calls. The outer provider can supply its row and let the Wasm link finish, or it can report that it could not finish the lookup. In the latter case, the Wasm request gets its own input diagnostic. A retry that needs this driver can run after the outer link releases it.

Artifact delivery happens later. LLD has returned, the adapter has checked `canRunAgain` and the request owns the completed bytes. In this adapter the host can inspect the offered Wasm image, make another link request with its own storage, then read the same Wasm bytes before the callback returns. An error from the inner request belongs to its caller. For a port that emits diagnostics through callbacks, whether the backend is still active at the time of the callback matters too. The public Rust and C APIs have yet to settle which nested requests every port must accept. [Nested callback fixture](embedded-backend-tests.md#linking-from-an-input-provider-or-an-output-receiver)

### Taking ownership of an artifact

For a request that produces an artifact, the C caller selects exactly one delivery mode before compilation starts. It can borrow the bytes in a callback or take an owned buffer. The Rust interface exposes the same choice. Selecting both modes or omitting the selection makes an artifact request invalid. A check-only request needs neither. Both modes use the same completed output and return identical bytes for the same reproducible build. The compiler finishes all input, backend, and delivery preparation that can fail before handing over the result.

In owned mode the caller provides a fresh output slot. On success it receives one handle to the complete, immutable byte range. The handoff takes constant time and transfers the backing storage without copying or shrinking it. Once the compiler publishes the handle, the request succeeds. When a request returns an error, the slot holds a null handle and the compiler releases its private storage. In borrowed mode an input or backend error prevents the callback. The callback itself may decline the offer and cause a delivery error.

The handle keeps its bytes readable at the same address after the request ends and across later compilations. The caller releases it exactly once through the originating library’s release operation, which returns no error. Copying a C handle creates no additional owner. The bytes and all views of them expire on release. The handle can outlive the compiler instance. The code that implements release and any host allocator context it uses must remain available until release returns. Every port supports release on the thread that made the call. A port that also supports release on other threads documents where it is valid.

For example, keep the first successful result, run a second request that fails, then take a third successful result. Release the third and read the first. Its bytes must still match the original artifact. Each successful request gives the caller one release obligation. A failure after LLD’s private commit gives it none. [C caller fixture](embedded-backend-tests.md#keeping-an-artifact-after-the-request)

### Reading and releasing an owned result

The first C interface uses an opaque handle for both relocatable objects and linked artifacts. These declarations come from `sigmal-artifact.h` in the [backend fixture](../examples/hosted-memory-link.txt).

```c
{{#include ../examples/hosted-memory-link.txt:artifact_operations}}
```

Call `sigmal_artifact_view` with a live handle and a writable `size_t` for the length. The function writes the byte count and lends the complete range. For a nonempty artifact, each view has the same address and length until release. For an empty range, use the length alone and allow a null pointer. When all readers have finished, pass the handle once to `sigmal_artifact_release`. Both operations return normally. A host loading more than one copy of the compiler calls the two operations from the copy that issued the handle.

On the Rust side, `Artifact<'host>::as_bytes(&self) -> &[u8]` borrows the owner. The owner can survive the compiler instance, and the slice can live only as long as the borrow. The host lifetime covers the allocator context and any library code needed by the handle. `Drop` releases the handle on the calling thread. Safe Rust can forget a value. A forgotten handle may cost memory or a pool slot, so host teardown must remain memory-safe even if release never runs. [Forgetting a Rust value](https://doc.rust-lang.org/core/mem/fn.forget.html#safety)

To lend a Rust slice directly, a port must keep the initialized bytes in one immutable allocation, with a length that fits `isize` and an end address that does not wrap. If the port needs a size limit to meet these conditions, it enforces it before handing the artifact to either caller. It maps a zero length to `&[]`. On a multithreaded host a caller can lend that slice to a scoped worker even if the handle stays on the original thread. A port offering this interface must make those reads valid until the borrow ends. [Rust slice requirements](https://doc.rust-lang.org/core/slice/fn.from_raw_parts.html#safety) · [C and Rust callers](embedded-backend-tests.md#keeping-an-artifact-after-the-request)

## Acceptance test

Boot a freestanding test host with the compiler linked in, one thread, and only memory-backed inputs. Neither the compiler nor its dependencies can rely on an OS loader or filesystem at startup. Invoke the Rust API and the C ABI, check the unit, request its relocatable object, and then request the linked artifact. Exercise the Wasm module above and the corresponding x86-64 ELF shared library. For both, require `other` to resolve at link time. An independent target caller checks that the exported `answer()` returns 42. It may run outside the kernel that compiled the artifact.

Repeat with the logical object present but defining an unrelated symbol. Expect an unresolved-`other` diagnostic. Remove the required object entirely and expect a missing-input diagnostic. Restore it and repeat the successful build. Requests with different stores must not pick up each other’s objects. In reproducible mode, two stores supplying the same logical snapshot must produce identical final bytes for the same target. [Reproducible builds](compilation.md#reproducible-builds)

The [backend tests](embedded-backend-tests.md) exercise the part of this request that starts with LLVM IR.

- <span id="what-the-backend-tests-cover"></span>[The hosted fixture](embedded-backend-tests.md#what-the-backend-tests-cover) checks the provider, retries after failed links, and runs the returned artifacts.
- <span id="running-the-backends-in-a-guest-without-a-filesystem"></span>[The diskless guest](embedded-backend-tests.md#running-the-backends-in-a-guest-without-a-filesystem) calls both backends from C and Rust and measures heap and stack use.
- <span id="including-only-the-wasm-target"></span>[The Wasm-only build](embedded-backend-tests.md#including-only-the-wasm-target) measures how much space the guest saves by omitting other code generators.
