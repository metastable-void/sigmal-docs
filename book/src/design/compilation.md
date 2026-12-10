# Compilation and artifacts

The first reference implementation of Sigmal will be written in Rust and will use LLVM for ahead-of-time code generation. Rust and C hosts can request object bytes or invoke the embedded LLD linker for a final artifact. [Embedding the reference compiler](compiler-library.md)

Elaboration translates surface notation to the pure core. Type checking uses normalization where the language requires it. Lowering and target code generation must preserve the meaning of the checked program, including the caller's choice of dictionaries and capabilities. To make a Sigmal function callable from foreign code, the build supplies an [export description](ffi.md#selecting-a-foreign-export) for that target. The same function can have different native and WebAssembly descriptions.

## Machine objects

Sigmal emits machine object files through LLVM. A target linker can combine these objects with other objects and libraries. Depending on the target and link configuration, the result can be a shared object, a PE or ELF executable, or an EFI application. These are examples of possible artifacts. A compile unit does not imply an executable, a process, or a predefined entry function.

A caller can enter a shared object through an exported function. An OS loader can start an executable, and firmware can invoke an EFI application. Each entry point follows its target’s calling convention and declares its [memory contract](machine-and-memory.md#memory-at-entry). A loader or firmware can supply resources through its own startup interface. A callable export can receive a buffer as an ordinary argument. [An EFI application loaded from memory](operating-systems.md#an-x86-64-uefi-application-loaded-from-memory) · [A static Linux process entry](operating-systems.md#a-static-x86-64-linux-executable)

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
(register "subject")
(module $caller
  (import "subject" "memory" (memory 1 1))
  (import "subject" "checksum" (func $sum (param i32 i32) (result i32)))
  (data (i32.const 32768) "\11\2a\ff")
  (export "call" (func $sum)))
(assert_return (invoke $caller "call" (i32.const 32768) (i32.const 3)) (i32.const 314))
(assert_return (invoke $caller "call" (i32.const 32769) (i32.const 2)) (i32.const 297))
(assert_return (invoke $caller "call" (i32.const 65536) (i32.const 0)) (i32.const 0))
```

The page limit and split belong to this example's build inputs. A larger stack requires a different contract or code that fits this one. Another module can import its memory, support growth, or receive a different exchange range.

## Code generation

Backends must give records deterministic representations and support pattern matching on inductive constructors. A symbol representation must preserve [symbol identity](core/type-system.md#symbols-and-static-keys), including the originating site of a local symbol. Classifying a universe uses a level at compile time. A target's [ABI](ffi.md) governs any representation visible outside Sigmal.

A compiler may inline or specialize functions, eliminate unused values, or fuse operation descriptions. These transformations must preserve observable behavior and the termination of pure evaluation. For example, a backend can share the description of a [device read](machine-and-memory.md). If execution sequences that read twice, the generated code must perform both accesses in order whenever both are reached, even if the first result is unused. A backend must also preserve reads through [overlapping regions](machine-and-memory.md#storage-identity-and-overlapping-regions). Distinct parameters alone do not establish that the underlying bytes are disjoint.

For identical source, resolved inputs, foreign import and export descriptions, implementation settings, and target, compilation must produce semantically equivalent artifacts.

### Preserving projections and matches

A record projection selects the checked key and returns the payload at its dependent field type. For example, a producer returns `&{ right = 42; left = 17; }`. A separately compiled consumer expecting fields in the order `left, right` must get 17 from `r.left`. The build may use a shared layout or insert a conversion between agreed layouts at the boundary. Interpreting the first stored field as `left` solely because the consumer listed it first would return 42.

A match selects the branch for the checked family's constructor key and passes that constructor's fields in their checked order. If one unit lists `Nil` first in its vector family and another lists `Cons` first in the same structural family, a produced `Nil` must enter the `Nil` arm on either side. A tag derived from declaration order needs a compatible mapping at their boundary. An adapter that exposes tags to foreign code also needs an explicit ABI layout. [Family comparison](core/kernel-inductives.md#comparing-separately-declared-families) · [Foreign records](ffi.md#foreign-record-layout)

For a [nominal wrapper](core/kernel-inductives.md#destructuring-at-a-fixed-brand), lowering can represent a one-field value directly by its payload when all uses allow that representation. Projecting `value` from the example `UserId` still returns 7. The caller must first pass the nominal type and ownership checks. Identical machine representations cannot authorize a conversion or an extra move.

### Erasure and storage at an entry point

Lowering may remove an argument or field when all uses that survive specialization can be implemented without its runtime value. Check this at the uses. A `Nat` parameter can classify a universe in one expression and be the function's returned integer in another. A field containing a type can determine the layout or calling convention of a retained value. A dictionary can select which arithmetic or device operation executes. Removing their source representations is valid only when the generated program still makes each required choice.

For example, specializing `identity 0 Nat` can remove its type argument. Specializing a function that returns its level argument at 3 must still return the number 3. Projecting the `default` field of a checked `HasDefault` must produce the stored payload in its actual representation. An equality proof used only to type a transport can be erased if lowering preserves the value and its required representation on both sides. A compiler cannot drop a branch or a computationally used field solely because its author described it as a proof. A [proof for Euclid’s algorithm](core/well-founded-recursion.md#two-witnesses-for-the-same-input) shows how to establish independence from an accessibility witness at every input. In the [membership example](core/type-system.md#two-proofs-of-membership-in-one-list), the same member and list give positions 0 and 1 when the caller supplies different evidence. The [level-report example](argument-erasure.md) uses the same payload at levels zero and one, then returns a level that exceeds a 64-bit word.

If a safe scope closes an owned handle on normal exit, the generated code must preserve the close requested through its handler even when the returned `Unit` value is unused. Building a description without executing it has no such observable close. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) The [usage check](ownership.md#one-typing-judgment-with-usage-information) accounts for transfers and cleanup before dead-code elimination.

An entry contract must account for the storage its generated code uses. A backend may place a nonescaping closure in granted stack space, statically reserve finite storage, or use an explicitly supplied allocator. An escaping value must outlive its last use. If the selected implementation needs a storage service the entry cannot supply, that implementation cannot produce a conforming artifact for the entry. A lowering that fits the available resources remains possible. Resource exhaustion during execution follows the declared target contract. It cannot justify returning a truncated `Int` or providing a proof in the checker.

### Computing an exact successor in caller-supplied storage

A freestanding entry can compute the successor of a `Nat` or `Int` using a caller's buffer of initialized 32-bit words. In this example, word *i* contributes its unsigned value times (2³²)ⁱ. The least significant word comes first. A length of zero encodes a zero payload. Every nonempty payload ends in a nonzero word. The [signed integer constructors](core/kernel-literals.md#the-two-signed-integer-constructors) interpret that payload *n* as *n* or −(*n* + 1). A `Nat` adapter uses the nonnegative case. Only the first *length* words belong to the payload. This layout is local to the example. A checked integer can cross compile units in its ordinary representation.

For a nonnegative input, skip the initial words equal to `FFFFFFFF` (hex). Set those words to zero and increment the next word. If all the words carry, the result needs one more word containing 1. For base *B* = 2³², the first *i* full words together held *Bⁱ* − 1. Adding 1 accounts for exactly one unit at position *i*. For a negative input with positive payload, decrement the payload, propagating a borrow past each low zero word. Drop a high word if it becomes zero. A negative input with an empty payload represents −1, whose successor is nonnegative zero.

| Input | Available words | Observation |
| --- | ---: | --- |
| 2²⁵⁶ − 1 | 8 | Report insufficient storage and preserve the input for a retry. |
| Same value | 9 | Write eight zero words followed by 1. Return 2²⁵⁶. |
| −(2²⁵⁶ + 1) | 9 | Return −2²⁵⁶ with eight words in its negative payload. |
| −1 | 0 | Return zero with an empty payload. |

The entry has exclusive access to the buffer. On success it consumes the old representation and returns the tag and length to use with the updated words. A backend that needs the old value later must preserve it, accounting for any copy in the entry’s storage budget. The adapter checks the input length and canonical form before any write and reports malformed input separately from insufficient capacity.

The retry guarantee applies to each call. Start at 2²⁵⁶ − 2 with eight words and call successor twice. The first call succeeds. The second reports insufficient storage and leaves 2²⁵⁶ − 1 in the buffer. With a ninth word, retrying just the second call produces the requested 2²⁵⁶. Repeating both calls on that intermediate value would overshoot by one. Code that exposes these results must preserve each call’s observable failure and buffer state. The pure successor has an exact mathematical result at either width. [Fixed-width arithmetic](core/numbers.md#fixed-width-arithmetic) · [Storage grants](machine-and-memory.md#allocation-and-representation)

The [Rust fixture](../examples/exact-successor.rs) uses a mutable slice and needs no allocator. It compares nonnegative and negative cases against `i128` for payloads of up to two words, then checks the 256-bit carry, borrow, and retry directly against the expected words. The same fixture passes as a native musl executable and as a bare Wasm module. Run these commands in a directory containing the fixture.

```sh
rustc --edition=2021 --target=x86_64-unknown-linux-musl -Copt-level=2 exact-successor.rs -o check
./check
rustc --edition=2021 --target=wasm32-unknown-unknown --crate-type=cdylib \
    -Cpanic=abort -Copt-level=2 exact-successor.rs -o check.wasm
wasm-dis check.wasm -o check.wat
cp check.wat check.wast
printf '%s\n' '(assert_return (invoke "check_successor") (i32.const 0))' >> check.wast
wasm-shell check.wast
```

### Lowering selected arithmetic and memory operations

At the `I8` boundary, adding 1 to 127 must yield `Err` for checked addition, −128 for wrapping addition, and 127 for saturating addition. LLVM offers an addition-with-overflow intrinsic for the first behavior and a signed saturating addition intrinsic for the third. Plain eight-bit addition supplies the wrapping bits. Attaching `nsw` to an operation that can overflow would produce LLVM poison on that input, so a backend needs a proof that overflow is impossible on the path where it sets that flag. Similar obligations apply to unsigned no-wrap flags. [LLVM addition](https://llvm.org/docs/LangRef.html#add-instruction) · [LLVM overflow intrinsics](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics) · [LLVM saturation intrinsics](https://llvm.org/docs/LangRef.html#saturation-arithmetic-intrinsics)

For a store via a subregion followed by a load of the same byte via its parent, preserve the identity of the underlying storage during lowering. Two syntactically distinct handles supply no proof of disjointness. For a register that consumes one byte per read, two sequenced reads must consume two bytes even if the first result is discarded. If the target implements the register with LLVM volatile accesses, it must still provide any separate synchronization required by its device or concurrency contract. [LLVM volatile accesses](https://llvm.org/docs/LangRef.html#volatile-memory-accesses) · [Machine observations](machine-and-memory.md#machine-operations)

#### Checking the optimized operations

The LLVM fixture has three functions for signed eight-bit addition. Its caller supplies operands in `−128..127` as 32-bit integers. Checked addition uses `128` for the overflow result, outside the range of every successful sum. This encoding belongs to the test. The caller computes each sum in 32 bits and checks all three policies for all 65,536 operand pairs. [LLVM input](../examples/lowering.ll) · [Rust caller](../examples/check-lowering.rs)

The same caller checks two machine operations against explicit state.

| Operation | State and expected observation |
| --- | --- |
| Read `parent[4]`, store 42 through a view, then read `parent[4]` again | With the byte initially 17, a store at offset 5 leaves the difference between reads at 0. A store at offset 4 gives a difference of 25. The caller also checks the final bytes. |
| Execute two consuming reads through a supplied handler and return the second result | The handler yields 17 on its first call and 42 on its second. The caller must receive 42 and observe two advances of the handler's position. |

On an x86-64 System V host with matching LLVM and Rust host targets, put both files in a scratch directory and run the following commands there. A failed assertion reports the mismatched observations. To compare unoptimized output, repeat with `default<O0>` and `-O=0`.

```sh
opt -passes='default<O2>' -verify-each lowering.ll -o lowering.bc
llc -O=2 -relocation-model=pic -filetype=obj lowering.bc -o lowering.o
rustc --edition=2021 check-lowering.rs -C link-arg=lowering.o -o check-lowering
./check-lowering
```

Both builds passed with LLVM 20.1.8. As a negative control, adding `noalias` to the view parameter let that optimizer return 0 for the overlapping case. Removing the discarded handler call returned 17. A Sigmal backend can be tested with the same caller once it emits the functions with the fixture’s signatures. A physical register additionally needs the target's access-width and ordering checks. [LLVM parameter attributes](https://llvm.org/docs/LangRef.html#parameter-attributes) · [Machine access widths](machine-and-memory.md#width-alignment-and-byte-order)

#### Checking all three integer policies on two targets

The byte-arithmetic fixture applies the four [fixed-width operations](core/numbers.md#fixed-width-arithmetic) to the same input bits at `I8` and `U8`. For example, `FF × FF` is (−1) × (−1) for signed operands. All three policies give 1. For unsigned operands the exact product is 65,025. Checked multiplication returns `Err`, wrapping gives 1, and saturation gives 255.

The first argument selects addition (0), subtraction (1), multiplication (2), or negation (3). Negation uses only the left operand. Each LLVM entry takes the low octet of each argument and extends it to `i32` according to signedness. All the exact byte results fit in this intermediate. This includes the negative mathematical results of unsigned subtraction and negation. The fixture checks the destination range before truncating, takes the low eight bits for wrapping, and clamps the exact result for saturation. An implementation can use other instructions that give the same observations. [LLVM input](../examples/byte-arithmetic.ll) · [LLVM integer extensions](https://releases.llvm.org/20.1.0/docs/LangRef.html#sext-to-instruction)

The two test exports return one `i32`. Bits 0 through 8 hold the successful checked byte’s bit pattern or 256 for overflow. Bits 9 through 16 hold the wrapping byte, and bits 17 through 24 hold the saturating byte. The remaining bits are zero. This packing lets a single call report all three outcomes. The separately compiled Rust caller compares each field with the corresponding typed operation. It checks all 65,536 operand pairs for each binary operation at each type and all 256 inputs for each negation, for 393,728 cases in total. [Rust caller](../examples/check-byte-arithmetic.rs)

From a scratch directory containing both files, run the native caller on x86-64 System V.

```sh
opt -passes='default<O2>' -verify-each byte-arithmetic.ll -o byte-arithmetic.bc
llc -O=2 -relocation-model=pic -filetype=obj byte-arithmetic.bc -o byte-arithmetic.o
rustc --edition=2021 -Copt-level=2 check-byte-arithmetic.rs \
    -C link-arg=byte-arithmetic.o -o check-bytes
./check-bytes
```

For bare Wasm, use the same bitcode and a Rust toolchain with the `wasm32-unknown-unknown` target. The exported check returns zero on success.

```sh
llc -mtriple=wasm32-unknown-unknown -O=2 -filetype=obj byte-arithmetic.bc -o byte-wasm.o
rustc --edition=2021 --target=wasm32-unknown-unknown --crate-type=cdylib \
    -Cpanic=abort -Copt-level=2 check-byte-arithmetic.rs -C link-arg=byte-wasm.o -o bytes.wasm
wasm-dis bytes.wasm -o bytes.wat
cp bytes.wat bytes.wast
printf '%s\n' '(assert_return (invoke "check_arithmetic") (i32.const 0))' >> bytes.wast
wasm-shell bytes.wast
```

Both targets passed at LLVM optimization levels zero and two with LLVM 20.1.8. With a deliberate change that narrowed the product to a signed byte before checking it, both runs failed on unsigned 1 × 128. The exact product fits in `U8`, but the changed code interpreted its bits as −128. These runs exercise LLVM output. A Sigmal compiler can run the same callers once it emits the two test exports.

#### Checking a shared counter

For the [counter request](machine-and-memory.md#sharing-an-atomic-counter), the LLVM fixture issues `atomicrmw add` with `monotonic` ordering and four-byte alignment. When the caller discards the result, the second export performs the same update and returns nothing. The x86-64 backend can emit a locked increment in that case. On a Wasm target with threads and shared linear memory, both exports can use `i32.atomic.rmw.add`. The stronger ordering of that Wasm instruction meets the counter’s contract. [LLVM atomic read-modify-write](https://releases.llvm.org/20.1.0/docs/LangRef.html#atomicrmw-instruction) · [WebAssembly atomic memory accesses](https://github.com/WebAssembly/threads/blob/main/proposals/threads/Overview.md#atomic-memory-accesses)

The native caller starts two threads with the same counter at zero. Each makes 4,096 calls. After both threads join, their combined return values must contain each integer from 0 through 8,191 once, and the counter must hold 8,192. A separate case exercises wraparound and discards one result. To run it on x86-64, build the [LLVM input](../examples/atomic-counter.ll) and [Rust caller](../examples/check-atomic-counter.rs) in a scratch directory.

```sh
opt -passes='default<O2>' -verify-each atomic-counter.ll -o counter.bc
llc -O=2 -relocation-model=pic -filetype=obj counter.bc -o counter.o
rustc --edition=2021 check-atomic-counter.rs -C link-arg=counter.o -o check-counter
./check-counter
```

The native run passed with LLVM 20.1.8. Deleting the update whose result the caller discards failed the wraparound case. Inspection of the x86-64 object showed a locked `xadd` for the returned ticket and a locked `inc` for the discarded one. A load followed by a separate store could pass a particular run if the threads happened to take turns. In the Wasm test, two instances imported the same shared memory and used offset 64. Running them on two joined threads with WABT’s `wasm2c` runtime gave the same set of tickets. A second memory remained at zero. A target offering this interface needs a conforming atomic implementation. The library promises no particular instruction or lock-free progress.

#### Checking publication across two memory locations

The [one-use publisher](machine-and-memory.md#publishing-one-word-to-another-caller) stores the payload before the release store to its flag. The reader branches on an acquire load before loading the payload. Here both flag operations use the default system synchronization scope. A pair of monotonic flag operations would still order changes to the flag itself, but would provide no synchronization for the ordinary payload access between the two threads. [LLVM atomic instructions](https://releases.llvm.org/20.1.0/docs/Atomics.html#acquire)

The [LLVM input](../examples/publish-word.ll) encodes `NotReady` as a zero 64-bit result and `Ready w` as 2³² + *w*. This distinguishes a published zero from an unpublished slot. The [C11 caller](../examples/check-publication.c) first checks an unpublished slot. It then starts a writer, tries one read before joining the writer, and reads twice after the join. The racing attempt must give one of the two permitted outcomes. The join also orders the writer before the final reads, so those reads alone cannot test the handoff. Values include zero and the largest unsigned word.

```sh
opt -passes='default<O2>' -verify-each publish-word.ll -o publish.bc
llc -O2 -relocation-model=pic -filetype=obj publish.bc -o publish.o
cc -std=c11 -O2 -pthread check-publication.c publish.o -o check-publication
./check-publication
```

The native caller passed at optimization levels zero and two on x86-64. For baseline AArch64, LLVM 20.1.8 emitted an ordinary store followed by `stlr` on the publisher. On the reader it emitted `ldar`, a comparison and conditional branch, then an ordinary payload load on the ready path. Inspect that lowering with `llc -O2 -mtriple=aarch64-unknown-linux-musl -o - publish-word.ll`. This checks how that backend implements the ordering. A successful native run alone cannot establish that every allowed execution obeys the protocol.

#### Passing floating-point bit patterns

An interface can promise to return the bits of a binary32 or binary64 value, or to construct a value with supplied bits. The [closed literal rules](core/kernel-literals.md#floating-point-conversion) distinguish signed zeros and individual NaN payloads. Where a caller can observe those bits, lowering must preserve them across the call. A same-width LLVM `bitcast` implements both directions. Numeric conversion or arithmetic could change the result. [LLVM bitcast](https://llvm.org/docs/LangRef.html#bitcast-to-instruction)

The four fixture exports are `binary32_bits`, `binary32_from_bits`, `binary64_bits`, and `binary64_from_bits`. On x86-64 System V, the Rust caller links against a separately compiled LLVM object and checks each direction against integer bit patterns. Its cases include positive and negative zero, a subnormal, infinities, signed and signaling NaNs, and two quiet NaNs differing only in their payload. The caller compares the integer bits of each float result.

The bare Wasm fixture passes floating-point arguments between Wasm modules. It uses `reinterpret` in the observing module to inspect returned bits. For binary32, `80000000` must reach the caller as negative zero and `7FC00001` must survive as that exact NaN. With `lowering.bc` from the preceding build and the [Wasm assertions](../examples/check-float-bits.wast) in the same scratch directory, the following commands exercise the four exports.

```sh
llc -mtriple=wasm32-unknown-unknown -O=2 -filetype=obj lowering.bc -o bits.o
wasm-ld --no-entry --export=binary32_bits --export=binary32_from_bits \
  --export=binary64_bits --export=binary64_from_bits bits.o -o bits.wasm
wasm-dis bits.wasm -o bits.wat
cat bits.wat check-float-bits.wast > bits-test.wast
wasm-shell bits-test.wast
```

Both unoptimized and optimized builds passed on x86-64 System V and bare wasm32. The Wasm checks used Binaryen 120. In a negative control, the binary32 reader replaced every NaN with `7FC00000`. Both callers rejected that result for input `7FC00001`. These cases exercise transport across the specified interfaces. A floating-point arithmetic operation needs its own contract for exceptional results.

#### Preserving a Wasm trap

In the [one-page load example](machine-and-memory.md#a-discarded-wasm-load-that-can-trap), the caller discards the byte but observes whether the call completes. Lowering the address to a wrapping 32-bit addition followed by a plain LLVM load loses two guarantees. The addition can map an out-of-range effective address to zero. The optimizer can also remove the unused load, leaving no instruction to trap.

For this fixed-size memory and one-byte displacement, `icmp ult i32 %base, 65535` recognizes exactly the successful calls. On that path, ordinary RAM supplies no other observable read effect, so the code may advance the completion count directly. On the other path it must trap before advancing the count. An entry contract that promises only a Wasm trap can use a target trap instruction there. If callers can distinguish a specific fault reason, the lowering must preserve that reason as well. For growable memory, use a bound valid when the operation executes. For a wider load, every byte of the access must fit. [LLVM trap intrinsic](https://llvm.org/docs/LangRef.html#llvm-trap-intrinsic) · [Checked ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions)

With LLVM 20.1.8 at `O2` and LLD, the guarded Wasm export returned normally for 65534, trapped for 65535 and `0xffffffff`, and recorded one completion. Replacing the guard with an unused plain load made the first out-of-bounds call return normally.

#### Observing Wasm memory growth

The [memory-growth fixture](../examples/wasm-memory-growth.txt) exports three operations on one memory. `pages` reads its size. `grow` returns the raw Wasm result. `added_pages` reads the size before and after a growth request and returns the difference. Its caller observes the change even though the function discards the instruction’s own result. The instance runs without concurrent writers or other growers. [Raw growth contract](machine-and-memory.md#growing-a-wasm32-linear-memory)

The caller imports the exported memory into a second module and reads and writes it with ordinary Wasm instructions. It checks the maximum-size failure, preservation of the last byte of the first page, access to newly added pages, and zero initialization. The success cases exercise an embedder that grants both in-range requests. To reproduce the check, split the fixture with `split-file wasm-memory-growth.txt inputs` and run these commands in `inputs` with LLVM, LLD, and WABT.

```sh
opt -passes='default<O2>' -verify-each growth.ll -o growth.bc
llc -O=2 -filetype=obj growth.bc -o growth.o
wasm-ld --no-entry --initial-memory=65536 --max-memory=196608 -z stack-size=0 \
  --export-memory --export=pages --export=grow --export=added_pages growth.o -o growth.wasm
wasm2wat growth.wasm -o growth.wat
cat growth.wat calls.wast > growth.wast
wast2json growth.wast -o growth.json
spectest-interp growth.json
```

The caller passed against LLVM 20.1.8 and LLD at optimization levels zero and two. At the maximum, `grow 1` returns the failure sentinel while `added_pages 1` returns zero. Removing the discarded growth left the memory one page short. Returning the page count after growth from `grow` also failed the caller’s check.

#### Checking Wasm integer operations through LLVM

For the [Wasm integer operations](machine-and-memory.md#signed-division-remainder-and-shifts-in-wasm), the [fixture](../examples/wasm-i32-operations.txt) supplies a raw Wasm script, an LLVM model, and a C caller. The model returns a successful word's 32 bits zero-extended to 64 bits. The distinct value 2³² reports that execution would trap. This encoding belongs to the fixture.

In LLVM 20, both `sdiv` and `srem` have undefined behavior for a zero divisor and for the signed minimum divided by −1. The model branches before division on either invalid input. For remainder it returns zero for every divisor of −1 and reports a trap for zero. The shift masks its count with 31 before the LLVM `shl`, whose result would be poison for a count of 32 or more. [LLVM signed division](https://releases.llvm.org/20.1.0/docs/LangRef.html#sdiv-instruction) · [Signed remainder](https://releases.llvm.org/20.1.0/docs/LangRef.html#srem-instruction) · [Shift left](https://releases.llvm.org/20.1.0/docs/LangRef.html#shl-instruction)

The Wasm export `ignore_quot` executes a division and discards the quotient. Its contract lets the caller observe whether execution traps. It branches to `llvm.trap` on the model's trap outcome. At `O2`, LLVM removed the unused division and kept both checks. A call with −2³¹ and −1 still trapped. The raw instruction reports integer overflow there, while this lowering traps at `unreachable`. A binding that exposes the reason must preserve that distinction. [Wasm trap contract](#preserving-a-wasm-trap)

Split the fixture with `split-file wasm-i32-operations.txt inputs`. From `inputs`, these commands run the raw instructions, then compare the LLVM model with a C caller that computes division and remainder in 64 bits.

```sh
wast2json raw.wast -o raw.json
spectest-interp raw.json
opt -passes='default<O2>' -verify-each model.ll -o model.bc
llc -O=2 -filetype=obj -relocation-model=pic model.bc -o model.o
cc -std=c11 -O2 check.c model.o -o check-words
./check-words
```

To run the same caller on bare wasm32 and check the discarded division, continue with these commands.

```sh
llc -mtriple=wasm32-unknown-unknown -O=2 -filetype=obj model.bc -o wasm-model.o
clang --target=wasm32-unknown-unknown -std=c11 -O2 -ffreestanding -c check.c -o check.o
wasm-ld --no-entry --export=check_words --export=ignore_quot wasm-model.o check.o -o words.wasm
wasm2wat words.wasm -o words.wat
cat words.wat lowered.wast > words.wast
wast2json words.wast -o words.json
spectest-interp words.json
```

The caller checks all pairs from −128 through 127 and a separate table containing signed endpoints and shift counts around the word width. It passed on x86-64 System V and bare wasm32 at optimization levels zero and two. The raw instruction script passed in WABT and Binaryen. Treating the exceptional remainder as a trap, masking shift counts with 15, or dropping the quotient's overflow check each failed its corresponding test.

## Reproducible builds

Reproducible mode is opt-in. For each supported target and artifact, two builds with identical inputs and the same pinned toolchain must produce identical bytes in the linker’s output. For bare WebAssembly, this covers the complete `.wasm`, including every emitted custom section.

The inputs include the logical identities and values of the entry unit and its resolved dependencies, target and feature set, ABI and foreign binding descriptions, trusted reduction rules, build options, and any linked objects or libraries. Pin the compiler, its LLVM backend, and the linker. Changing a toolchain component changes the inputs to the comparison.

The resolver may obtain the same units from files, object storage, or database rows. Changing the storage backend or working directory must preserve the output bytes when those logical inputs agree. If the build embeds a timestamp or source location, it must take that value as an explicit input. Debug information can use a declared logical source location. Reading the wall clock or capturing the build directory would make the artifact depend on undeclared input.

### Comparing build inputs

A reproducible build identifies a finite snapshot before accepting its output. For each dependency consulted during elaboration or linking, the snapshot records its logical identity and the exact input supplied under that identity. When the absence of an optional input affects resolution, the snapshot also fixes that lookup’s missing result. A [failed storage lookup](compiler-library.md#when-the-provider-cannot-finish-a-lookup) leaves that observation unresolved. Adding the input to the live store cannot change a replay of the pinned snapshot. For a source unit the supplied input can be its source bytes. For a checked input it can be its identified core representation together with the corresponding dependencies and kernel profile. A host implementation selected for code generation also needs an identifiable executable or lowering input. A provider that cannot identify or reproduce a required input cannot claim reproducible output for that build. Reformatting can change this snapshot while preserving every [local brand](core/type-system.md#identity-of-a-local-symbol). The build still records the source it actually used.

Compare named entries by logical key and ordered arguments in their specified order. The snapshot also fixes which identity each consulted resolver key selects in its root. This includes selections made in transitive dependencies. [Swapping two redirects](compile-units.md#when-a-resolver-redirects-a-dependency) can change the result even when the set of unit identities and their source bytes stays the same. This matters for linker arguments and linked objects. Include any tool defaults that can alter the bytes in the pinned toolchain or in the explicit settings. Two builders can establish input agreement by comparing the input data, or by resolving content identifiers to that same data. They need no decision procedure for whether two arbitrary function bodies compute the same function. Input identity and an artifact's observable result can be tested independently.

For example, the following snapshot exports an identity function on 32-bit unsigned words. The table gives exact source contents between backticks, without a trailing newline. The resolver root supplies the same checked unsigned 32-bit type at `.word` in each build. Logical keys in this table describe the inputs and prescribe no storage layout.

| Logical unit | Source in snapshot A | Source in snapshot B |
| --- | --- | --- |
| entry | `.impl` | `.impl` |
| impl | `\ (x : .word) -> .word = x` | `\ (x : .word) -> .word = x` |

Supply A from database rows and B from files in a different working directory. Give each pair of builds the same pinned toolchain, kernel profile, logical source locations, options, and external inputs. Select the entry function under the external name `id32`. On bare wasm32 its signature takes and returns an `i32` carrying unsigned bits. On the x86-64 C ABI it takes and returns a `uint32_t`. For each target separately, the complete linked outputs from A and B must match byte for byte, and calling either with 17 must return 17.

For snapshot C change the body of `impl` to `0`. Now the same call must return zero. If the provider changes a required entry while materializing a pinned snapshot, the build must obtain the pinned contents or report the unavailable input. It may retry with a newly identified snapshot. It cannot label a mixture of revisions as the original snapshot. The [checksum export](ffi.md#exporting-a-checksum) exercises the same comparison with an explicit memory grant.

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
#include <stddef.h>
#include <stdint.h>

extern uint32_t checksum(const uint8_t *data, size_t len);

int main(void)
{
    const uint8_t data[] = {17, 42, 255};
    return checksum(data, sizeof data) != 314
        || checksum(data + 1, 2) != 297
        || checksum(NULL, 0) != 0;
}
```

The bare Wasm caller supplies the same three logical inputs through the [exchange buffer](#a-memory-contract-for-the-checksum-fixture). The two targets must agree on those results. Reproducibility compares the two builds of *each* target independently.
