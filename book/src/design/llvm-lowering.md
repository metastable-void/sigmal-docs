# Testing arithmetic and memory operations through LLVM

Each fixture supplies an input to the backend and a caller that observes the result. The exact successor and low-bit extraction use Rust implementations compiled through LLVM. Other fixtures start with LLVM IR or compare a lowering with a raw Wasm instruction. The entry contract determines which results, state changes, and traps a Sigmal backend must reproduce. [Compilation and artifacts](compilation.md#lowering-selected-arithmetic-and-memory-operations)

## Computing an exact successor in caller-supplied storage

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

The [Rust fixture](../examples/exact-successor.rs) uses a mutable slice and needs no allocator. It compares nonnegative and negative cases against `i128` for payloads of up to two words, then checks the 256-bit carry, borrow, and retry directly against the expected words. The same fixture passes as a native musl executable and as a bare Wasm module. The [Sigmal byte successor](running-compiler.md#incrementing-a-number-in-caller-storage) implements the nonnegative case with one-byte limbs through explicit machine loads, stores, and repeat. Run these commands in a directory containing the Rust fixture.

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

## Extracting low bits into a byte buffer

The pure operation returns an index in `Fin (2ᵏ)` for any positive width *k*. A caller can ask for its unsigned value in exactly ⌈*k*/8⌉ bytes, least significant byte first. This example takes the width as a target `usize`, a sign with two possible values, a readable payload slice, and a separate writable output slice. The caller checks that the requested width fits before calling this adapter. The byte layout and storage limit belong to the adapter. [Source operation and quotient equations](core/numbers.md#extracting-a-chosen-number-of-bits)

The input carries a sign and the natural payload *n* as bytes, least significant first. An empty payload means zero and a nonempty one must end in a nonzero byte. For a nonnegative input, copy the low bytes, supplying zeros beyond the payload. For a negative input, complement each of those bytes. To see why, write *r* for the low *k* bits of *n*. Then 2ᵏ − 1 − *r* is in range and is congruent to −(*n* + 1) modulo 2ᵏ. In either case, clear the unused high bits of the last output byte.

| Width | Input integer | Output bytes, least significant first |
| ---: | --- | --- |
| 5 | −1 | `1F` |
| 257 | 2²⁵⁶ | 32 zero bytes, then `01` |
| 257 | −(2²⁵⁶ + 1) | 32 `FF` bytes, then `00` |
| 257 | 2²⁵⁷ | 33 zero bytes |
| 257 | −(2²⁵⁷ + 1) | 32 `FF` bytes, then `01` |
| 265 | −(2²⁵⁶ + 1) | 32 `FF` bytes, then `FE 01` |

The [Sigmal proof](../examples/low-bits-proof.sigmal) checks the position in the third row. Its natural value fits in 32 bytes. The `00` at the end of the buffer belongs to the 257-bit result. The requested width determines its length even when the value has fewer significant bits. Bytes past that length keep their original contents. A zero width, a malformed input, or a short output span gives an error before the first write. The adapter can test capacity using the quotient and remainder of *k* divided by eight. Even at the maximum `usize`, it need never form *k* + 7 or 2ᵏ. If the output is short, the caller can retry with a larger span.

The [Rust fixture](../examples/low-bits.rs) compares both signs of eight payloads at every width from 1 through 97 with exact arithmetic modulo 2ᵏ. It also checks the wide cases above and inspects the output after each error. These checks passed on x86-64 Linux with musl and on bare wasm32. Run the native fixture with `rustc --edition=2024 low-bits.rs -o check` followed by `./check`. To repeat the Wasm check, run these commands in a directory containing the fixture.

```sh
rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=cdylib \
    -Cpanic=abort -Copt-level=2 low-bits.rs -o low.wasm
wasm-dis low.wasm -o low.wast
printf '%s\n' '(assert_return (invoke "check_low_bits") (i32.const 0))' >> low.wast
wasm-shell low.wast
```

## Checking the optimized operations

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

Both builds passed with LLVM 20.1.8. As a negative control, adding `noalias` to the view parameter let that optimizer return 0 for the overlapping case. Removing the discarded handler call returned 17. The [compiler test](running-compiler.md#passing-ram-and-callbacks-to-a-function) replaces `store_delta` and `read_second` with the functions compiled from Sigmal and runs the same Rust caller against the linked ELF files and the optimized IR. A [Wasm caller](../examples/check-machine.wast) uses the linked modules directly. A physical register additionally needs the target's access-width and ordering checks. [LLVM parameter attributes](https://llvm.org/docs/LangRef.html#parameter-attributes) · [Machine access widths](machine-and-memory.md#width-alignment-and-byte-order)

## Checking all three integer policies on two targets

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

Both targets passed at LLVM optimization levels zero and two with LLVM 20.1.8. With a deliberate change that narrowed the product to a signed byte before checking it, both runs failed on unsigned 1 × 128. The exact product fits in `U8`, but the changed code interpreted its bits as −128. These runs use the handwritten LLVM input.

The [Sigmal adapter](../examples/byte-arithmetic.sigmal) selects the operations using [ordinary dictionaries](running-compiler.md#selecting-the-operations). The [export record](../examples/byte-exports.sigmal) gives them the names the Rust caller expects. Run `sh compiler/check.sh --llvm` to [compile both fields together](running-compiler.md#exporting-several-functions-together) and check the results. The caller uses one ELF library on x86-64 and imports both functions from one module on Wasm. The [freestanding kernel](running-compiler.md#booting-a-rust-kernel-in-qemu) compiles the same sources and runs the native cases itself. The host checks the guest’s linked bytes against the CLI and runs the Wasm cases.

At widths 16, 32 and 64 the [second adapter](../examples/word-arithmetic.sigmal) reports one part of the result per call. Its [Rust caller](../examples/check-word-arithmetic.rs) checks the returned value, the success or overflow direction, the wrapped result and the saturated result. Each signed and unsigned type has a set of test inputs around zero, the endpoints and the half-word boundary. These checks link Sigmal object files directly into the native and Wasm callers.

## Incrementing a 128-bit counter on wasm32

A protocol counter can cover the unsigned range 0 through 2¹²⁸ − 1 on a target with 32-bit addresses. Its checked successor adds one or reports overflow. The [Rust and C fixture](../examples/wide-counter.txt) exercises this operation through LLVM on x86-64 and bare wasm32. The C caller supplies an exclusive, aligned pointer to two initialized `uint64_t` fields, low half first. The integer value is `high` × 2⁶⁴ + `low`. Rust uses the matching C layout and checks the addition at 128 bits. Wasm’s scalar integer types are `i32` and `i64`. [Rust C layout](https://doc.rust-lang.org/reference/type-layout.html#the-c-representation) · [Wasm number types](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#syntax-numtype)

On success the adapter stores both halves of the result and returns zero. An input of 2⁶⁴ − 1 gives low half zero and high half one. Incrementing 2¹²⁷ − 1 also succeeds. At 2¹²⁸ − 1 the adapter returns one and preserves both input halves. The caller’s exclusive access covers the entire call. Updating a shared counter would need the [synchronization contract](machine-and-memory.md#sharing-an-atomic-counter) for that location.

```sh
split-file wide-counter.txt src
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 \
    src/counter.rs -o counter.o
cc -std=c99 -O2 -DTEST_MAIN src/caller.c counter.o -o check-counter
./check-counter

rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 -Ctarget-feature=+bulk-memory src/counter.rs -o counter-wasm.o
clang --target=wasm32-unknown-unknown -ffreestanding -std=c99 -O2 -mbulk-memory \
    -c src/caller.c -o caller-wasm.o
wasm-ld --no-entry --export=check_counter counter-wasm.o caller-wasm.o -o counter.wasm
wasm-interp counter.wasm --run-all-exports
```

The C caller passed on both targets at optimization levels zero and two. The Wasm module returned `i32:0` without host imports. In the optimized module, the adapter takes an `i32` address, compares both `i64` halves before storing, and adds the low half’s carry to the high half. Keeping the old high half after a successful increment made both callers return 2 at the first carry.

## Checking a shared counter

For the [counter request](machine-and-memory.md#sharing-an-atomic-counter), the LLVM fixture issues `atomicrmw add` with `monotonic` ordering and four-byte alignment. When the caller discards the result, the second export performs the same update and returns nothing. The x86-64 backend can emit a locked increment in that case. On a Wasm target with threads and shared linear memory, both exports can use `i32.atomic.rmw.add`. The stronger ordering of that Wasm instruction meets the counter’s contract. [LLVM atomic read-modify-write](https://releases.llvm.org/20.1.0/docs/LangRef.html#atomicrmw-instruction) · [WebAssembly atomic memory accesses](https://github.com/WebAssembly/threads/blob/main/proposals/threads/Overview.md#atomic-memory-accesses)

The native caller starts two threads with the same counter at zero. Each makes 4,096 calls. After both threads join, their combined return values must contain each integer from 0 through 8,191 once, and the counter must hold 8,192. A separate case exercises wraparound and discards one result. To run it on x86-64, build the [LLVM input](../examples/atomic-counter.ll) and [Rust caller](../examples/check-atomic-counter.rs) in a scratch directory.

```sh
opt -passes='default<O2>' -verify-each atomic-counter.ll -o counter.bc
llc -O=2 -relocation-model=pic -filetype=obj counter.bc -o counter.o
rustc --edition=2021 check-atomic-counter.rs -C link-arg=counter.o -o check-counter
./check-counter
```

The native run passed with LLVM 20.1.8. Deleting the update whose result the caller discards failed the wraparound case. Inspection of the x86-64 object showed a locked `xadd` for the returned ticket and a locked `inc` for the discarded one. A load followed by a separate store could pass a particular run if the threads happened to take turns. In the Wasm test, two instances imported the same shared memory and used offset 64. Running them on two joined threads with WABT’s `wasm2c` runtime gave the same set of tickets. A second memory remained at zero. A target offering this interface needs a conforming atomic implementation. The library promises no particular instruction or lock-free progress.

## Checking publication across two memory locations

The [one-use publisher](machine-and-memory.md#publishing-one-word-to-another-caller) stores the payload before the release store to its flag. The reader branches on an acquire load before loading the payload. Here both flag operations use the default system synchronization scope. A pair of monotonic flag operations would still order changes to the flag itself, but would provide no synchronization for the ordinary payload access between the two threads. [LLVM atomic instructions](https://releases.llvm.org/20.1.0/docs/Atomics.html#acquire)

The [LLVM input](../examples/publish-word.ll) encodes `NotReady` as a zero 64-bit result and `Ready w` as 2³² + *w*. This distinguishes a published zero from an unpublished slot. The [C11 caller](../examples/check-publication.c) first checks an unpublished slot. It then starts a writer, tries one read before joining the writer, and reads twice after the join. The racing attempt must give one of the two permitted outcomes. The join also orders the writer before the final reads, so those reads alone cannot test the handoff. Values include zero and the largest unsigned word.

```sh
opt -passes='default<O2>' -verify-each publish-word.ll -o publish.bc
llc -O2 -relocation-model=pic -filetype=obj publish.bc -o publish.o
cc -std=c11 -O2 -pthread check-publication.c publish.o -o check-publication
./check-publication
```

The native caller passed at optimization levels zero and two on x86-64. For baseline AArch64, LLVM 20.1.8 emitted an ordinary store followed by `stlr` on the publisher. On the reader it emitted `ldar`, a comparison and conditional branch, then an ordinary payload load on the ready path. Inspect that lowering with `llc -O2 -mtriple=aarch64-unknown-linux-musl -o - publish-word.ll`. This checks how that backend implements the ordering. A successful native run alone cannot establish that every allowed execution obeys the protocol.

## Passing floating-point bit patterns

An interface can promise to return the bits of a binary32 or binary64 value, or to construct a value with supplied bits. The [closed literal rules](core/kernel-literals.md#floating-point-conversion) distinguish signed zeros and individual NaN payloads. Where a caller can observe those bits, lowering must preserve them across the call. A same-width LLVM `bitcast` implements both directions. Numeric conversion or arithmetic could change the result. [LLVM bitcast](https://llvm.org/docs/LangRef.html#bitcast-to-instruction)

The [prototype’s binary32 example](running-compiler.md#rounding-a-literal-to-a-floating-point-format) passes the bits through a word interface. It keeps the value in an LLVM `i32` even when a Boolean chooses between two `Float32` values. In that representation `toBits` and `fromBits` need no instructions. The same rule applies to `toBits64` and `fromBits64` with `i64`.

When a [scalar export](running-compiler.md#passing-a-floating-point-value-across-a-call) takes a `Float64`, the compiler emits `bitcast double %arg to i64` on entry. A `Float64` result uses the reverse bitcast on return. A binary32 argument or result uses `float` and `i32`. The [C client](../examples/scalar-client.c) tests each direction against the expected bits on both targets.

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

## Adding binary32 with a specified NaN result

For the [binary32 addition dictionary](core/numbers.md#a-pure-addition-dictionary-for-binary32), an arithmetic instruction can supply the rounded sum. Core Wasm permits several bit patterns for some NaN results. To meet this dictionary’s contract, the [LLVM function](../examples/lowering.ll) takes two 32-bit patterns, bitcasts them to floats, performs one unflagged `fadd`, and inspects the result bits. With the sign bit removed, a pattern greater than `7F800000` is a NaN. The function returns `7FC00000` in that case and returns the original result bits in every other case. LLVM’s `nnan` and `nsz` flags would let the optimizer assume away cases admitted by the dictionary. [LLVM fast-math flags](https://releases.llvm.org/20.1.0/docs/LangRef.html#fast-math-flags) · [WebAssembly addition](https://webassembly.github.io/spec/core/exec/numerics.html#op-fadd) · [LLVM floating-point environment](https://releases.llvm.org/20.1.0/docs/LangRef.html#floating-point-environment)

This lowering relies on nearest-even rounding, gradual underflow, disabled floating-point traps, and unobservable status flags. A native entry that permits the caller to change rounding or observe flags after return must account for that state. It could preserve and restore the environment around a properly compiled adapter or use an integer implementation. For example, an x86-64 hardware addition of 1 and 2⁻²⁴ gave `3F800000` at nearest-even and `3F800001` at upward rounding. Adding opposite infinities with exceptions masked raised the invalid flag. A pure checked function with only the two input words cannot consult ambient rounding or expose that change of status. A machine operation that deliberately observes such state needs an explicit contract.

The [Sigmal implementation](running-compiler.md#adding-binary32-values-in-sigmal) computes the sum with integer operations and uses the same two-word interface. The [Rust caller](../examples/check-binary32-add.rs) checks both implementations against an independent integer calculation. At an effective exponent difference of 26 or more, the smaller magnitude lies below a quarter of one unit in the larger significand’s last place. Even at a power of two, whose lower neighbor can be closer, the larger value is the nearest. At smaller differences both signed significands fit in a 64-bit integer after alignment. The caller rounds their exact sum once. It checks all 65,536 exponent-field pairs under all four sign combinations and adds specific cases for cancellation, midpoint ties, overflow, and signaling NaNs. These tests exercise particular input pairs at each exponent.

To run the native check, build `lowering.o` as in the [optimized operations example](#checking-the-optimized-operations), then link it into the caller. For Wasm, use the same bitcode and a Rust toolchain with the bare wasm32 target.

```sh
rustc --edition=2021 -Copt-level=2 check-binary32-add.rs -C link-arg=lowering.o -o check-add
./check-add
llc -mtriple=wasm32-unknown-unknown -O=2 -filetype=obj lowering.bc -o add-wasm.o
rustc --edition=2021 --target=wasm32-unknown-unknown --crate-type=cdylib \
    -Cpanic=abort -Copt-level=2 check-binary32-add.rs -C link-arg=add-wasm.o -o add.wasm
wasm-dis add.wasm -o add.wat
cp add.wat add.wast
printf '%s\n' '(assert_return (invoke "check_addition") (i32.const 0))' >> add.wast
wasm-shell add.wast
```

Both callers passed at optimization levels zero and two on x86-64 musl and bare wasm32. On x86-64, returning the raw arithmetic bits failed on opposite infinities. Reducing the integer reference’s exponent cutoff to 25 also failed. At `3F800000` plus `B37FFFFF`, the closer value is the immediate neighbor below 1.

## Preserving a Wasm trap

In the [one-page load example](machine-and-memory.md#a-discarded-wasm-load-that-can-trap), the caller discards the byte but observes whether the call completes. Lowering the address to a wrapping 32-bit addition followed by a plain LLVM load loses two guarantees. The addition can map an out-of-range effective address to zero. The optimizer can also remove the unused load, leaving no instruction to trap.

For this fixed-size memory and one-byte displacement, `icmp ult i32 %base, 65535` recognizes exactly the successful calls. On that path, ordinary RAM supplies no other observable read effect, so the code may advance the completion count directly. On the other path it must trap before advancing the count. An entry contract that promises only a Wasm trap can use a target trap instruction there. If callers can distinguish a specific fault reason, the lowering must preserve that reason as well. For growable memory, use a bound valid when the operation executes. For a wider load, every byte of the access must fit. [LLVM trap intrinsic](https://llvm.org/docs/LangRef.html#llvm-trap-intrinsic) · [Checked ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions)

With LLVM 20.1.8 at `O2` and LLD, the guarded Wasm export returned normally for 65534, trapped for 65535 and `0xffffffff`, and recorded one completion. Replacing the guard with an unused plain load made the first out-of-bounds call return normally.

### Combining two Wasm stores

The [store fixture](../examples/wasm-store-traps.txt) implements the two-byte sequence on one fixed page. Its LLVM function `pair` tests `base < 65535` unsigned. On success both bytes fit and it uses one 16-bit store. Otherwise it executes the two byte stores in order. The host owns the page and reads it again after each call. The raw exports also let the caller test each instruction sequence directly. [Expected bytes after a trap](machine-and-memory.md#what-remains-in-memory-after-a-wasm-store-traps)

Split the fixture with `split-file wasm-store-traps.txt inputs` and run these commands in `inputs`.

```sh
llvm-mc -triple=wasm32-unknown-unknown -filetype=obj raw.s -o raw.o
opt -passes='default<O2>' -verify-each pair.ll -o pair.bc
llc -O=2 -filetype=obj pair.bc -o pair.o
wasm-ld --no-entry --import-memory --initial-memory=65536 --max-memory=65536 \
    -z stack-size=0 --export=store_word --export=store_bytes --export=pair raw.o pair.o -o stores.wasm
wasm2wat stores.wasm -o stores.wat
cat host.wast stores.wat calls.wast > stores.wast
wast2json stores.wast -o stores.json
spectest-interp stores.json
```

The caller passed in WABT and Binaryen with LLVM 20.1.8 and LLD 23.1.5 at optimization levels 0 and 2. To exercise an incorrect lowering, substitute the fixture’s `plain.ll` for `pair.ll` in the `opt` command. Its two ordinary LLVM byte stores became one `i32.store16` at `O2`. The call still trapped at 65535, but the last byte stayed `40` where the caller expected `AD`. Splitting the raw `store_word` into unchecked byte stores produced the opposite error. The separate assembly routine in the passing fixture preserves the two target instructions wherever the first write can survive the trap.

## Observing Wasm memory growth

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

## Checking a copy within one region

The [copy fixture](../examples/wasm-copy-within.txt) links a checked LLVM entry to a raw Wasm `memory.copy` instruction assembled with LLVM MC. The host supplies a single unshared page. Each checked call has exclusive access to five initialized bytes beginning at offset 17. The host inspects memory between calls. The link reserves zero stack bytes, and the two functions use only Wasm locals. The linked module has no data segments. [Copy contract and example results](machine-and-memory.md#copying-overlapping-bytes-in-wasm)

The checked entry widens each offset and the count to 64 bits before adding. It returns 1 for a range error. On success it adds the base to each checked offset, executes the raw copy and returns 0. The host checks both directions of overlap and the bytes immediately outside the grant. It also calls the raw export directly. A source or destination that fits for only the first byte of a two-byte copy traps and leaves that destination byte untouched.

Run `split-file wasm-copy-within.txt inputs`. From `inputs`, build and run the test with LLVM, LLD, and WABT.

```sh
llvm-mc -triple=wasm32-unknown-unknown -mattr=+bulk-memory -filetype=obj raw.s -o raw.o
opt -passes='default<O2>' -verify-each within.ll -o within.bc
llc -O=2 -mattr=+bulk-memory -filetype=obj within.bc -o within.o
wasm-ld --no-entry --import-memory --initial-memory=65536 --max-memory=65536 \
    -z stack-size=0 --export=copy_within --export=raw_copy within.o raw.o -o copy.wasm
wasm2wat copy.wasm -o copy.wat
cat host.wast copy.wat calls.wast > test.wast
wast2json test.wast -o test.json
spectest-interp test.json
```

With LLVM 20.1.8 and LLD 23.1.5, both the unoptimized and optimized builds passed in WABT and Binaryen. Changing the range checks to 32-bit sums let a request at offset `0xffffffff` succeed. Returning success for every zero count accepted positions beyond the grant. Swapping the operands of the raw instruction reversed the two overlap results.

## Checking Wasm integer operations through LLVM

For the [Wasm integer operations](machine-and-memory.md#signed-division-remainder-and-shifts-in-wasm), the [fixture](../examples/wasm-i32-operations.txt) supplies a raw Wasm script, an LLVM model, and a C caller. The model returns a successful word's 32 bits zero-extended to 64 bits. The distinct value 2³² reports that execution would trap. This encoding belongs to the fixture.

In LLVM 20, both `sdiv` and `srem` have undefined behavior for a zero divisor and for the signed minimum divided by −1. The model branches before division on either invalid input. For remainder it returns zero for every divisor of −1 and reports a trap for zero. The shift masks its count with 31 before the LLVM `shl`, whose result would be poison for a count of 32 or more. [LLVM signed division](https://releases.llvm.org/20.1.0/docs/LangRef.html#sdiv-instruction) · [Signed remainder](https://releases.llvm.org/20.1.0/docs/LangRef.html#srem-instruction) · [Shift left](https://releases.llvm.org/20.1.0/docs/LangRef.html#shl-instruction)

The [Sigmal compiler](running-compiler.md#shifting-a-word) emits the same mask before `shl` and [logical right shift](https://releases.llvm.org/20.1.0/docs/LangRef.html#lshr-instruction). Both operands may vary at runtime. For example, `shiftRight 0x8000_0000 32` returns `0x8000_0000`. It fills vacated bits with zeros and allows nonzero bits to fall off the right end, so it omits the LLVM `exact` flag.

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

The caller checks all pairs from −128 through 127, a table containing signed endpoints and shift counts around the word width, divisors near powers of two and a repeatable sequence of 4,096 more pairs. All 70,068 cases passed on x86-64 System V and bare wasm32 at optimization levels zero and two. The [Sigmal implementation](running-compiler.md#checking-signed-division-in-sigmal) uses the same caller. The raw instruction script passed in WABT and Binaryen. Treating the exceptional remainder as a trap, masking shift counts with 15, or dropping the quotient's overflow check each failed its corresponding test.
