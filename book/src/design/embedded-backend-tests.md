# Testing the embedded backends

A hosted process can check which inputs LLVM and LLD obtain from the provider. A guest with no disk can also check startup and measure how much memory the backends use. Both tests begin with LLVM IR. The reference compiler’s [acceptance test](compiler-library.md#acceptance-test) begins with Sigmal source and exercises the public Rust and C interfaces.

## Reading Sigmal source in a bare Wasm host

To run the [reference compiler inside bare Wasm](running-compiler.md#running-the-compiler-inside-bare-webassembly), use `sh compiler/check-wasm-host.sh`. The smaller readers below isolate source handling, name resolution and proof replay.

The first of two small Rust readers accepts the closed identity proof as a byte slice. It can return the resolved term for independent replay or [check it in the guest](#checking-a-proof-without-a-backend). The freestanding build uses `core` and `alloc`. The test host supplies a 256 KiB arena and a panic handler that traps. Each run discards the arena with the Wasm instance. [Source program](../examples/closed-identity.sigmal) · [Wasm test host](../examples/check-freestanding-reader.rs)

Run the script from the repository root with the Rust targets `wasm32-unknown-unknown` and `x86_64-unknown-none` installed, a Wasm-capable Clang, and WABT with `wasm-interp --run-export` support. Set `CLANG` to select the compiler. The separate manual backend fixture below uses LLVM’s `split-file`. [Test script](../examples/check-freestanding-reader.sh)

```sh
sh book/src/examples/check-freestanding-reader.sh
```

The script cross-compiles both reader libraries for bare x86-64 and executes the Wasm build. It checks that the module has no imports, then reads the closed proof through the Rust interface and the C callback. Each must return the same bytes as the hosted reader, reject invalid UTF-8, and detect a changed byte in the expected term. The C caller also checks diagnostic spans against a saved source revision. It [reads four prefixes of a single row](compiler-library.md#reading-exactly-the-supplied-bytes) in the same instance and recovers from two consecutive encoding errors. It verifies that a zero byte in a comment leaves the rest of the source visible. Both pointer forms of a present empty source must produce one result each.

The [three-unit example](compile-units.md#reading-the-three-units-from-source) uses the Rust interface. The Wasm caller keeps the consumer and wrapper fixed and changes the producer in a table of source bytes. On every call the reader asks for `std`, `api`, and `id` once each, in that order. One instance handles five calls. The original producer succeeds. Removing it, making it import `.api` again, and supplying an unbound name each fail at the [expected source and byte range](compiler-library.md#locating-a-diagnostic-in-source). Restoring the producer gives the original translation. The arena retains all five calls’ allocations until the instance exits.

The script also builds a separate Wasm module for the [proof package’s lengths and positions](checked-interfaces.md#checking-lengths-and-positions-on-a-32-bit-host). That module uses Rust’s standard library for `wasm32-unknown-unknown` and checks at compile time that `usize` has 32 bits. For [a lambda supplied as evidence](checked-interfaces.md#a-lambda-as-the-proof), the module checks how the binder changes the positions of a type and a constructor from the enclosing scope. It repeats the check with the function type behind a [transparent alias](checked-interfaces.md#a-function-type-behind-two-aliases). The module also [links a reference under 4,094 local bindings](checked-interfaces.md#how-deep-a-package-can-the-fixture-read) and checks that printing the result stops at the expansion limit. The script checks both modules for host imports and treats a trap in either one as a failure.

The standalone test compares the finite translation byte for byte with the hosted reader’s output. To check those same bytes with Agda, install the [proof replay prerequisites](core/kernel.md#reading-the-proof-from-sigmal-source) as well and run the combined test.

```sh
sh book/src/examples/check-identity-source.sh --wasm
```

The script uses the same generated text for the Wasm comparison and the body of `Full` in `LevelReplay.agda`. Agda checks the result on the development host. The [Rust test kernel](running-compiler.md#booting-a-rust-kernel-in-qemu) now compiles Sigmal source through LLVM and LLD. The [external definition test](compiler-library.md#acceptance-test) checks a separate object, a failed lookup and a successful retry.

### Checking a proof without a backend

The Wasm export `check_proof` calls [`replay::check`](../examples/replay-identity.rs) from Rust and [`fixture_check_identity`](../examples/check-reader-location.c) from C. The guest checks the [closed identity proof](core/kernel.md#checking-the-identity-proof-in-rust) without importing a checker, code generator or linker. Rust accepts a byte slice. C takes a pointer and a byte count. The C entry point checks the endpoint selector first, then validates UTF-8 before checking the source size. Selector 0 requests zero and 1 requests its successor. Each C call invokes one receiver with borrowed bytes. On success it receives the complete reading, a newline and the checked type in the scope of the two families and their constructors. On failure it receives the diagnostic name.

| Request from C, in order | [Status](compiler-library.md#what-a-request-returns) and result |
| --- | --- |
| Check the original proof at zero with no work allowance. | 2, `Incomplete` |
| Request the successor theorem from that same source. | 1, `WrongClaim` |
| Change just the annotation’s final endpoint to the successor. | 1, `IllTyped` |
| Request endpoint 2. | 5, `Unsupported` |
| Supply an invalid UTF-8 byte. | 1, `InvalidUtf8` |
| Supply 513 bytes of valid UTF-8. | 5, `FixtureLimit` |
| Retry the original request with 1,024 visits. | 0, the same checked term and type as in Rust |

All calls in this test share one Wasm instance. The guest compares the returned term with the hosted reader’s bytes and checks the returned type against the zero claim written independently in the test host. Spelling the declaration of `Zero` as `` `\u{5a}ero` `` produces the same term and type in the guest.

The same guest checks [a proof with an inline function](core/function-expressions.md#checking-a-call-with-an-inline-function). The function returns its argument. Changing its body to return the successor leaves the proof with the wrong endpoint and gives `IllTyped`.

A separate Wasm export, `check_levels`, inserts the binding from [the large universe example](../examples/wide-universe.sigmal) into the proof. It checks that the successor of 2⁶⁴ − 1 is 2⁶⁴. Replacing the annotation’s level with zero gives `IllTyped`. Writing `1e640` there gives `FixtureLimit` before type checking.

The [combined test](../examples/check-identity-source.sh) checks both constructor orders and a successful successor proof. In the returned type, slots 0, 1 and 4 refer to `Refl`, `Same` and `Unary`. If `Zero` precedes `Next` in the source, `Zero` occupies slot 3 and `Next` slot 2. Reversing the two exchanges their slots. A different declaration gives `Declarations` with status 1. The checker reports `Unsupported` for syntax outside the fragment or when it needs the profile’s `Unit` constructor.

The guest also reads [a unit with definitions between families](core/kernel-inductives.md#using-an-earlier-definition-in-a-constructor) and finds two definitions in the declaration list and one in the body. The identity request rejects that unit because its declarations differ from the requested pair.

The `check_calls` export runs in a fresh instance with its own 256 KiB arena. The C callback and the Rust caller receive identical terms for [directly qualified calls](core/matches.md#checking-a-qualified-call-from-source), [a computed receiver](core/matches.md#computing-the-family-before-a-constructor-call) and [families stored in a record](core/matches.md#selecting-a-family-from-a-record). Replacing `J.Mark z` with `(J z).Mark` makes the Rust reader report the byte range of `Mark`. The receiver has already supplied the index.

The `check_records` export starts in a separate instance with the same arena size. It compares the Rust and C readings of whole records. The hosted Agda test checks the result types. The examples cover [a named record argument](core/matches.md#constructing-a-value-through-an-abstract-interface), [an inline argument](core/kernel-records.md#checking-a-record-at-the-call-site), [a function returning a dependent record](core/matches.md#returning-a-factory), [a nested literal with a later type field](core/kernel-records.md#checking-a-nested-record-initializer), [a field whose type comes from a later literal](core/kernel-records.md#using-the-type-from-a-later-literal), [a returned record with an inferred type](core/syntax.md#inferring-a-record-values-type), [a constructor reached through two records](core/matches.md#following-a-family-through-nested-records) and [an empty record](core/kernel-records.md#checking-an-empty-record).

The [Rust tests](../examples/read-identity.rs) exercise the proof checker’s limits of 512 source bytes, 160 tokens, 640 decimal digits per decoded level and 1,024 visits. Checking a computed receiver, reconstructing its arguments and checking the resulting call all draw on the same work allowance. The reader separately allows 1,024 term visits across the unit to follow aliases and projections and copy their arguments into the scope of each use. The proof checker reports `FixtureLimit` if either stage exceeds its limits. When the caller’s own smaller allowance runs out, the caller can retry with more work. Neither result settles the theorem. The arena retains every allocation until the instance exits. A host that keeps retrying in the same instance can exhaust the arena and trap.

### Reading source from a reusable C buffer

A separate Wasm instance runs seven requests through the [C provider](#a-c-provider-with-one-reusable-input-buffer). The test adds a UTF-8 byte order mark to the producer’s source. The provider uses one scratch buffer for the wrapper and producer, overwriting each chunk with `0xa5` after the callback returns. The [Rust adapter](../examples/check-freestanding-reader.rs) copies each chunk during the callback. It offers the reader a complete byte slice only after the provider confirms the end.

| Input | What the caller observes |
| --- | --- |
| Five-byte chunks | The translation matches the hosted reader’s output. Empty chunks between offers leave the read in progress. |
| The wrapper arrives in full, then its provider reports failure. | The lookup of `api` failed at `[49,52)` in the client. The reader never requests the producer. |
| The producer is missing. | The key `id` is absent. The reference occupies `[9,11)` in `.api`. |
| The provider confirms that the producer ends after the first two bytes of the byte order mark. | The reader rejects the invalid UTF-8 at `[0,2)` in `.id`. |
| The same two bytes arrive, then the provider reports failure. | The lookup of `id` failed at `[9,11)` in `.api`. |
| All producer bytes arrive, then the provider reports failure. | The lookup fails at the same reference, even though the bytes would parse. |
| Retry with one byte per callback. | The reader decodes the complete byte order mark and recovers the original translation. |

The caller checks the [cause and location](compiler-library.md#locating-a-diagnostic-in-source) returned by the reader. A failed read can identify the requested key even when the only source range available belongs to the importer.

#### Resuming inside a dependency name

The Wasm host selects `&{ id = .id; }` followed by LF. The live source changes `.id` to `.xy`. Both versions occupy 15 bytes. The host simulates a [resumed read](compiler-library.md#resuming-a-source-read-at-a-byte-offset) with two calls to the C provider, which reuses a three-byte buffer. The first call delivers ten bytes and reports failure just after the first letter of the dependency name. The second delivers the remaining five bytes and succeeds.

The host compares the assembled bytes with an independent copy of the selected source. With both parts from the selected revision, the reader follows `.id` and reproduces the hosted translation. Mixing revisions in either order gives `.iy` or `.xd`. This host stops retrying on a mismatch. The caller sees `ProviderFailed` at `[49,52)` in the client, and the reader requests neither mixed name.

As a control, two more requests deliberately select the sources containing `.iy` and `.xd`. Each parses, so the reader asks for that dependency and reports `Missing` at `[9,11)` in `.api`. The changed location tells the caller which lookup failed.

## What the backend tests cover

The [hosted backend fixture](../examples/hosted-memory-link.txt) gives LLVM three IR buffers. The first defines `answer` and calls `other`. The second defines `other` and returns 42. The third has no definitions. LLVM 20.1.8 emits each object into memory for each target. The adapter supplies the object buffers, handles output creation and removal, and keeps the final bytes in memory. For a separate Wasm archive build it also handles the companion-list probe and read. The Wasm and ELF drivers run on one thread in these tests. Removing `member.o` gives a missing-object diagnostic. Replacing it with a valid object that defines an unrelated function gives an unresolved-`other` diagnostic. Changing only `extra.o` exercises the [required object cases](compiler-library.md#when-a-build-requires-a-relocatable-object).

To run the fixture on x86-64 Linux, place the input bundle in an empty directory. Use matching LLVM and LLD 20.1.8 development packages with the WebAssembly and X86 backends, shared LLVM, static LLD archives, and the zlib and zstd development libraries. Put the LLVM tools on `PATH`. If the LLD headers and archives are installed under another prefix, set `LLD_PREFIX` to that directory. The linker flags in `wrap.rsp` name C++ symbols from this build and require a GNU-compatible ELF linker. A port using another version or ABI must check where its drivers access storage. [LLD library entry and return status](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/include/lld/Common/Driver.h#L31-L42)

```sh
split-file hosted-memory-link.txt src
lld_prefix=${LLD_PREFIX:-$(llvm-config --prefix)}
mkdir lld
for driver in Wasm ELF Common; do
    llvm-objcopy --redefine-sym getenv=sigmal_fixture_lld_getenv \
        "$lld_prefix/lib/liblld$driver.a" "lld/liblld$driver.a"
done
cc -std=c99 -c src/row.c -o row.o
cc -std=c99 -c src/owned.c -o owned.o
c++ $(llvm-config --cxxflags) -DNDEBUG -I"$lld_prefix/include" -c src/adapter.cpp -o adapter.o
c++ adapter.o row.o owned.o @src/wrap.rsp -o adapter -Wl,--start-group \
    lld/liblldWasm.a lld/liblldELF.a lld/liblldCommon.a -Wl,--end-group \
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

The native and bare Wasm callers both obtained 42. Supplying conflicting files named `member.o` and `inputs.imports` in the working directory preserved the diagnostics and all three returned artifacts. The trace showed no filesystem access or child process during the measured interval. With the final-output adapter removed, LLD opened a temporary file during the first link and the trace check failed. The hosted runtime still used allocation, synchronization, and CPU-affinity queries. The fixture covers ordinary object inputs and one empty Wasm archive.

The archive build returns `imported.wasm`. Use the same module under four different hosts. WABT rejects instantiation if `env.hostValue` is absent or takes an extra `i32` argument. With the required `() -> i32` signature, hosts that return 67 and 91 give those respective results when they call `answer()`. The permission list decides whether the linker may leave the import unresolved. The instance supplies the function that actually runs.

```sh
wasm2wat imported.wasm -o imported.wat
sed -e '/^LINKED_MODULE$/r imported.wat' -e '/^LINKED_MODULE$/d' \
    src/import-calls.wast.in > import-calls.wast
wast2json import-calls.wast -o import-calls.json
spectest-interp import-calls.json
```

### Linking an arm64 macOS library from buffers

The caller supplies LLVM IR for `read_pid` and a text stub declaring `getpid`. It loads them before the trace marker. Inside the request, LLVM emits an arm64 object into memory. LLD reads that object and the stub from the provider and commits the dylib into memory. The caller saves the returned bytes after the closing marker. The stub’s storage key is `contract.tbd`. Its install name, `/usr/lib/libSystem.B.dylib`, tells the target loader which library supplies `_getpid`. [Cross-link inputs](../examples/hosted-target-inputs.txt) · [LLD’s Mach-O input reader](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/MachO/InputFiles.cpp#L208-L217)

For this test, add the AArch64 backend and the matching Mach-O LLD archive to the Linux host setup above. Place `hosted-target-inputs.txt` alongside the backend fixture. Build a second adapter with a private copy of the Mach-O driver.

```sh
split-file hosted-target-inputs.txt inputs
llvm-objcopy --redefine-syms=src/darwin-symbols.txt \
    "$lld_prefix/lib/liblldMachO.a" lld/liblldMachO.a
c++ $(llvm-config --cxxflags) -DNDEBUG -DSIGMAL_DARWIN_FIXTURE -I"$lld_prefix/include" \
    -c src/adapter.cpp -o darwin.o
c++ darwin.o row.o owned.o @src/wrap.rsp -o darwin-adapter -Wl,--start-group \
    lld/liblldMachO.a lld/liblldWasm.a lld/liblldELF.a lld/liblldCommon.a -Wl,--end-group \
    $(llvm-config --ldflags --libs all --system-libs) -lz -lzstd
mkdir darwin
(
    set -eu
    cd darwin
    mkdir rpath
    printf '%s\n' another-install-name > rpath/libprobe.dylib
    cp ../inputs/system.tbd contract.tbd
    strace -f -qq -o calls.log -e trace=%file,%desc,execve,execveat \
        ../darwin-adapter ../inputs/macos.ll ../inputs/system.tbd
    awk -f ../src/interval.awk calls.log
    llvm-objdump --macho --private-headers --chained-fixups returned.dylib > image.txt
    FileCheck ../src/darwin-image.check --check-prefix=IMAGE < image.txt
    llvm-nm -m returned.dylib > symbols.txt
    FileCheck ../src/darwin-image.check --check-prefix=SYMBOL < symbols.txt
)
```

The request supplies complete linker arguments. The driver’s usual argument parser treated the leading `@` in `@rpath/libprobe.dylib` as a possible response file and probed the host working directory. The fixture disables response-file expansion in its private Mach-O archive. The test places a file at that host path. The emitted `LC_ID_DYLIB` still contains the literal `@rpath/libprobe.dylib`. The image exports `_read_pid`, records macOS 13.0, carries an `LC_CODE_SIGNATURE` command, and has one chained import binding `_getpid` to `libSystem`. [Target-side library lookup](operating-systems.md#an-arm64-macos-executable)

Removing the provider’s stub gives `SIGMAL_INPUT_MISSING` even with a valid stub on disk. A relocatable object defining `getpid` also fails at that key because the request calls for a text stub. Supplying the same key with only `_getppid` gives an unresolved `_getpid` and no artifact. Restoring the original bytes works on the next request. Supplying the same stub under `row-17` also reproduces the original dylib byte for byte.

The trace found no host filesystem access or program execution inside the markers, including on the error paths. A process trace also showed that the hosted Mach-O writer creates and joins a map-writing thread for each successful link, even with `--threads=1`. A single-threaded kernel port must account for that worker. Running the image on arm64 macOS remains open. [LLD’s writer thread](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/MachO/Writer.cpp#L1253-L1263)

### Linking an object returned by the hosted fixture

Run `./adapter --objects` with no foreign object provider. The fixture calls LLVM, returns a relocatable object for each target, and saves the returned buffers after the measurement interval. For each object, `llvm-nm` reports a definition of `answer` and an undefined reference to `other`. The object is ready for a separate link. [Compiler request results](compiler-library.md#choosing-which-result-to-request)

```sh
strace -f -o objects.log -e trace=%file,%desc,%process ./adapter --objects
awk -f src/interval.awk objects.log
llvm-nm answer-wasm.o answer-elf.o
llvm-readobj --relocations answer-wasm.o answer-elf.o
```

Using the returned objects, build the two final artifacts in a separate process. This caller supplies the foreign definition from the fixture.

```sh
llc -mtriple=wasm32-unknown-unknown -relocation-model=pic -filetype=obj src/other.ll -o other-wasm.o
wasm-ld --no-entry --export=answer answer-wasm.o other-wasm.o -o answer.wasm
wasm2wat answer.wasm -o answer.wat
cat answer.wat src/answer.wast > objects.wast
wast2json objects.wast -o objects.json
spectest-interp objects.json

llc -mtriple=x86_64-unknown-linux-musl -relocation-model=pic -filetype=obj src/other.ll -o other-elf.o
ld.lld -shared --no-undefined answer-elf.o other-elf.o -o answer.so
cc src/caller.c ./answer.so -o check-answer
./check-answer
```

The trace check passed, and both callers got 42. Omitting the object that defines `other` made each linker diagnose the unresolved symbol. Rebuilding only that object to return 41 made both callers observe 41 from the original `answer` objects. The link therefore cannot establish a proof about the value returned by a foreign implementation.

### Switching revisions between object emission and linking

Run `./adapter --snapshots` to build A, B, and C. The fixture starts with the resolved `U32` bias. LLVM emits the entry object before the fixture changes the live revision. LLD gets the foreign object only after the adapter verifies its bytes against the digest in the pending request. This fixture uses SHA-256. [Source units and expected results](compilation.md#one-snapshot-from-resolution-through-linking)

B finishes first. The test gives it a cached copy of A’s member and a current copy of B’s. A then tries to finish with only B’s member available and reports `member.o` as unavailable for snapshot A. Supplying the saved copy of A’s member reproduces the baseline artifact byte for byte. The same replay succeeds with the live object row offline. C has A’s emission inputs and B’s foreign object. Linking C once with A’s retained entry object and once with a freshly emitted entry produces identical final bytes.

Use independent callers to check the result for each snapshot on both targets. Run these commands beside the adapter built above.

```sh
set -eu
strace -f -o snapshots.log -e trace=%file,%desc,%process ./adapter --snapshots
awk -f src/interval.awk snapshots.log
for id in A B C; do
    case "$id" in
        A) expected=107 ;;
        B) expected=209 ;;
        C) expected=109 ;;
    esac
    cc -DEXPECTED_ANSWER="$expected" src/caller.c "./snapshot-$id.so" -o snapshot-call
    ./snapshot-call
    wasm2wat "snapshot-$id.wasm" -o snapshot.wast
    printf '\n(assert_return (invoke "answer") (i32.const %s))\n' "$expected" >> snapshot.wast
    wast2json snapshot.wast -o snapshot.json
    spectest-interp snapshot.json
done
```

The native and Wasm callers obtained 107, 209, and 109. Repeating with `--stable-rows` reproduced all six artifacts. As a control, selecting the foreign object by the live revision after code generation let A accept B’s object. The pending-request check caught the error even though LLD successfully resolved the symbol.

### Delivering a linked artifact to a C caller

The adapter retains the first successful artifact and repeats the link with two limits. The first limits the buffer LLD may allocate for the artifact. The second is the capacity of a C caller’s destination. Let `S` be the size of the first artifact. The fixture measures it separately for each target.

| LLD output limit | C capacity | Link and delivery |
| --- | --- | --- |
| `S − 1` | `S` | The driver reports an output-limit error. There is no private commit and the receiver gets zero calls. |
| `S` | `S − 1` | The driver succeeds and commits once. The receiver gets one call offering all `S` bytes. It declines before copying, and the request returns a delivery error. |
| `S` | `S` | The receiver accepts all `S` bytes in one call. Its buffer matches the first artifact byte for byte. |

The test fills the destination with `A5` (hex) and checks every byte after refusal. Checking capacity before copying is a property of this C receiver. An object store defines what a failed write can leave behind. In the default run, the Wasm artifact occupied 278 bytes and the ELF shared object 2,456 bytes. Both returned 42 when called.

A Wasm archive request tests why delivery must wait until the compiler has checked the provider’s status. LLD commits the module and returns success even though the provider could not establish whether a companion input exists. The C receiver gets zero calls. [Provider failure after private output](compiler-library.md#when-the-provider-cannot-finish-a-lookup)

### Linking from an input provider or an output receiver

Run the hosted adapter with `--nested`. Its Wasm request and its ELF request use separate stores with the same three keys, `entry.o`, `member.o`, and `extra.o`. Wasm’s `member.o` defines `other` to return 42. ELF’s returns 41.

During the Wasm lookup of `member.o`, the provider asks the adapter for an ELF link. The adapter reports `linker busy` without calling the inner provider or offering an artifact. An attempt to take an owned artifact also returns an empty output slot and leaves the handle pool available. On the first run the outer provider declines the lookup. Its caller receives a diagnostic naming `member.o` and no artifact. On the second run the provider supplies the row despite the busy result, and the Wasm link finishes.

While borrowing the Wasm output, the receiver tries the ELF link with `member.o` missing, gets an input diagnostic, and retries with the complete ELF store. It checks the Wasm bytes before and after those calls against a separate link of the outer store. Once the outer request returns, the same owned request succeeds and releasing the handle returns its slot. The following commands call each result. [Callback timing and shared linker state](compiler-library.md#calling-the-linker-from-a-host-callback)

```sh
strace -f -o nested.log -e trace=%file,%desc,%process ./adapter --nested
awk -f src/interval.awk nested.log
wasm2wat outer.wasm -o outer.wat
cat outer.wat src/answer.wast > outer.wast
wast2json outer.wast -o outer.json
spectest-interp outer.json
cc -DEXPECTED_ANSWER=41 src/caller.c ./inner.so -o check-inner
./check-inner
```

The callers obtained 42 and 41. Repeating with `--nested --stable-rows` produced the same two artifacts byte for byte. Keeping the backend reserved through delivery made the inner link report busy when it should have reached its provider and diagnosed the missing member.

### Keeping an artifact after the request

The C caller in the [hosted fixture](../examples/hosted-memory-link.txt) reserves one handle slot and takes ownership of a Wasm module. While it holds that module, another request finds the pool full and returns an error before linking. The caller adds a slot and tries a request whose archive companion lookup fails. This time LLD finishes the module. The adapter discards it, returns the slot to the pool, and gives the caller a null handle. Both errors leave the first module readable.

The caller retries with a working provider, compares the new module with the bytes received by the borrowing callback, and releases it. It checks the first view again and releases the first handle. Both slots are now available. The pool limits only outstanding handles in this fixture. General heap exhaustion has its own [backend failure contract](compiler-library.md#when-the-linker-can-run-again). Both callers use the [C artifact operations](compiler-library.md#reading-and-releasing-an-owned-result). The test request and slot pool are private to the fixture.

Both callers inspect the integer returned by the request. Removing the required `entry.o` gives `SIGMAL_INPUT_MISSING`. When the provider fails during the companion probe, LLD can commit the Wasm module, and the caller receives `SIGMAL_PROVIDER_FAILED` with an empty handle slot. The one-line `hostValue` import list gives the same failure when the provider delivers every byte and then fails the read. A complete entry that calls `hostValue` with no import permission gives `SIGMAL_REQUEST_FAILED` for the unresolved link. The caller can then retry the ordinary entry and compare the resulting module with its original bytes. [Request outcomes](compiler-library.md#what-a-request-returns)

The [Rust caller](../examples/owned-artifact.rs) links against the same adapter object. Each request constructs its own input table and destroys it before returning the handle. The adapter records the address where LLD committed its bytes and checks that the handle owns that allocation. The Rust caller holds one result from each of two pools, drops the first, and checks which pool regained its slot. It uses that slot for another link while retaining a slice of the second result. The slice still has its original bytes and address. The hosted C++ allocator supplies the byte storage. Replacing the handoff with a byte-for-byte copy fails the address check before either caller receives a handle.

To replay the Rust caller, place `owned-artifact.rs` alongside the fixture bundle. After building and running the C caller above, reuse its adapter, row provider, and LLD archives.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -C opt-level=2 -C panic=abort \
    owned-artifact.rs -o rust-owner.o
c++ adapter.o row.o rust-owner.o @src/wrap.rsp -o rust-adapter -Wl,--start-group \
    lld/liblldWasm.a lld/liblldELF.a lld/liblldCommon.a -Wl,--end-group \
    $(llvm-config --ldflags --libs all --system-libs) -lz -lzstd
mkdir rust
(
    set -eu
    cd rust
    strace -f -o calls.log -e trace=%file,%desc,%process ../rust-adapter
    awk -f ../src/interval.awk calls.log
    for artifact in returned.wasm returned.so imported.wasm; do
        cmp "$artifact" "../$artifact"
    done
)
```

The Rust compiler rejects the following attempt to keep the slice after the owner drops. Borrowing `&'a Artifact<'_>` instead allows the caller to return `&'a [u8]`.

```rust
fn escape<'host>(artifact: Artifact<'host>) -> &'host [u8] {
    artifact.as_bytes()
}
```

### A C provider with one reusable input buffer

The C provider uses one five-byte slot for every object and import list in a link request. It offers the chunks in order, overwrites each with `A5` (hex) as soon as the callback returns, and offers an empty chunk between consecutive chunks. A present empty row gets one empty offer. A missing row takes the lookup error path. The adapter copies each chunk into the remaining space in its aligned LLVM buffer. After a successful lookup, the fixture compares the assembled bytes with the original row before giving them to LLD.

Use the same link requests with the rows held at stable addresses. Compare the complete artifacts from the two providers.

```sh
mkdir stable
(
    set -eu
    cd stable
    ../adapter --stable-rows
    for artifact in returned.wasm imported.wasm returned.so; do
        cmp "$artifact" "../$artifact"
    done
)
```

All three files matched byte for byte. The native and Wasm callers both obtained 42 from `answer` with the reusable buffer. Interrupting a read of `member.o` after its first five bytes gave an input diagnostic naming the object on both targets. The artifact receiver got no call.

The one-line import list contains exactly ten bytes, `hostValue` followed by LF. The adapter receives two full slots with an empty offer between them. Failing the lookup after the second slot gives the same input diagnostic as failing at that point in a two-line list. A successful retry of the one-line list reproduces its original module byte for byte. [Provider failures](compiler-library.md#when-the-provider-cannot-finish-a-lookup)

### Borrowing a row in Rust

The [Rust fixture](../examples/borrowed-delivery.rs) calls the same C row provider and artifact receiver. The Rust wrapper accepts a visitor with the bound `for<'row> FnMut(&'row [u8]) -> c_int`. The provider chooses how long each invocation borrows its row. Rust rejects a closure that assigns `saved = Some(bytes)` to keep that slice in an outer variable. The closure can copy to caller-owned storage before returning. [Callback contract](compiler-library.md#how-long-a-callback-can-use-the-bytes) · [Higher-ranked lifetime bounds](https://doc.rust-lang.org/reference/trait-bounds.html#higher-ranked-trait-bounds)

Give the provider `[17, 0, 42]` and a three-byte scratch slot. While the slot is lent to Rust, the C receiver copies all three bytes into a separate destination. The provider then fills the slot with `A5` (hex). The destination still contains `[17, 0, 42]`. On the next offer the receiver has capacity two and declines. Its previous three bytes survive. A separate test delivers a present empty row as a null pointer and length zero. An offer too large for the provider’s slot never calls the Rust receiver.

A source-read test uses the same C provider with a one-byte slot. The provider reports failure after two bytes, including the first byte of a multibyte scalar. Rust keeps each offered byte before the slot is overwritten. Resuming with the pinned suffix reproduces the selected source. Switching revisions for either half produces a different valid UTF-8 string of the same length. The test compares the assembled bytes with an independent copy of the selected revision. [Source revisions and byte ranges](compiler-library.md#resuming-a-source-read-at-a-byte-offset)

Run these commands in a scratch directory containing the [multi-file backend fixture](../examples/hosted-memory-link.txt), [its row extractor](../examples/extract-row-fixture.sh), and the Rust fixture. This test links just the C callbacks.

```sh
sh extract-row-fixture.sh hosted-memory-link.txt parts
cc -std=c99 -O2 -c parts/row.c -o row.o
rustc --edition=2024 --test borrowed-delivery.rs -C link-arg=row.o -o check-loans
./check-loans
```

### Changing the host process environment

In the private LLD archives, the build binds each direct reference to `getenv` to a function that returns a null pointer. The linker sees those settings as absent. The calling application, shared LLVM, and the C runtime keep their usual bindings. The following test covers two LLD settings.

After the first run, repeat the same requests in a fresh directory. Give the process a linker version string and a destination for an archive of the inputs needed to replay the link. With `--check-caller`, the storage callback also reads both settings while LLD is running and checks that it still sees the caller’s values. Compare all three returned artifacts byte for byte and check that the linker created only the outputs the build requested.

```sh
mkdir changed
(
    set -eu
    cd changed
    LLD_VERSION=sigmal-test-linker LLD_REPRODUCE=ambient.tar \
        strace -f -o calls.log -e trace=%file,%desc,%process ../adapter --check-caller
    awk -f ../src/interval.awk calls.log
    test ! -e ambient.tar
    for artifact in returned.so returned.wasm imported.wasm; do
        cmp "$artifact" "../$artifact"
    done
)
```

Linking the adapter with the original archives exposes two different failures. With only `LLD_VERSION` set, the native caller still obtained 42 and the trace check passed. The ELF `.comment` section contained `sigmal-test-linker`, so the complete shared objects differed. With only `LLD_REPRODUCE` set, the Wasm driver opened `ambient.tar` for writing during compilation. Comparing the returned bytes and tracing host accesses test separate promises. [ELF version string](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/ELF/SyntheticSections.cpp#L73-L83) · [Wasm archive option](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L835-L839) · [ELF archive option](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/ELF/Driver.cpp#L469-L473)

## Running the backends in a guest without a filesystem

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

The allocation figure excludes the loaded image, zero-initialized static storage, page tables, and stacks. The stack measurement covers the application stack on which LLVM and LLD ran. The boot code and service calls used separate stacks. These figures describe the two small IR inputs and this build of the libraries. The [Rust kernel test](running-compiler.md#booting-a-rust-kernel-in-qemu) now runs the compiler frontend and both interfaces on Sigmal programs and proofs. It [limits target registration](running-compiler.md#building-the-embedded-backends) to X86 and WebAssembly and reports the image size, peak allocations and stack use on each run. The table above records the earlier test with two IR inputs.

## Including only the Wasm target

An x86-64 kernel that emits only Wasm needs LLVM’s WebAssembly target. Its own CPU architecture need not appear in the compiler’s output target list. LLD 20.1.8’s Wasm driver initializes every backend configured into that driver, even for a link containing only relocatable objects. Selecting the Wasm linker entry point alone can therefore pull other code generators into a static image. LLVM’s `LLVM_TARGETS_TO_BUILD` setting controls the configured list. [LLD Wasm driver initialization](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Driver.cpp#L80-L89) · [LLVM target configuration](https://releases.llvm.org/20.1.0/docs/CMake.html#llvm-related-variables)

Two builds of the same Wasm-only exercise used the pinned driver source and static LLVM libraries. The first driver registered the distribution’s configured targets. The second was compiled with WebAssembly as its sole target and linked with the other target archives omitted. After linking a module, a request for an x86-64 code generator succeeded in the first guest and reported an unavailable target in the second.

| Wasm-producing x86-64 guest | Stripped boot image |
| --- | ---: |
| Driver with the full target list | 109,547,400 bytes (104.5 MiB) |
| Driver with only WebAssembly | 37,494,920 bytes (35.8 MiB) |

The smaller image completed the C and Rust calls, both ordinary link failures, and the successful retries in a 56 MiB guest. Its three returned Wasm modules matched the larger guest’s bytes and the previously exercised modules returning 42, 43, and 42. It recorded no path or descriptor calls during compilation. Runs with 48 and 52 MiB did not complete in this harness. The smallest usable RAM budget for a production port remains unmeasured.
