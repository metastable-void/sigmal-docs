# Machine and memory

On each supported target, Sigmal’s lowest layer must be able to express the same observable machine behavior as C or Rust code with access to the same resources. The lowest layer is unsafe. Every machine operation and every resource it uses must be explicit. The entry contract identifies the memory the execution environment supplies and any CPU or device facilities the program can use. This rule applies even on a freestanding target with a single address space.

Evaluating a Sigmal expression is pure at every layer, including this one. For example, `machine.load8 memory offset` can denote a computation of type `M U8`. Evaluating the expression constructs the computation. Executing it at a valid offset reads the byte currently in memory. A store works similarly. Constructing it leaves memory untouched, and executing it can update memory in place.

When the target implementation is known, the compiler may lower a sequence of these operations directly to load and store instructions, preserving their observable behavior. The source-level effect interface requires neither a runtime allocation for each operation nor a copy of the memory.

## Memory at entry

For each memory an entry point uses, its contract declares where the memory comes from and which accesses the environment grants. The target can bind memory when it creates an instance, or the caller can supply memory on each invocation. A contract can use both. The contract states how addresses or offsets identify bytes and what range may be read or written. The unsafe caller must uphold any stated preconditions, including how long the bytes stay valid.

The [checksum export](ffi.md#exporting-a-checksum) shows both forms. Its native caller supplies a pointer and byte count on each call. The Wasm entry binds a particular linear memory in the instance. Each invocation then supplies an offset and byte count within that memory. In both cases the caller grants read access to the specified range until the call returns.

Suppose instances A and B have distinct memories. Byte zero holds `17` in A and `42` in B. Executing the same one-byte read at offset zero returns `17` in A and `42` in B. If both instances bind the same memory instead, offset zero designates the same byte. The binding determines storage identity.

### Growing a wasm32 linear memory

A raw handler can expose the current page count and a request to grow a particular linear memory. Constructing either description is pure. Running it requires the corresponding grant for that memory. Consider a single-threaded wasm32 instance with standard 65,536-byte pages. The raw `memory.grow` operand is an unsigned page count. On success the instruction returns the old page count, preserves the existing bytes at their offsets, and appends zero-filled pages. On failure it returns the `i32` bit pattern `0xffffffff` and leaves the memory untouched. A request that exceeds the declared maximum must fail. A request within the maximum can also fail, depending on the embedder’s resources. [Wasm growth instruction](https://www.w3.org/TR/wasm-core-1/#exec-memory-grow) · [Growing a memory instance](https://www.w3.org/TR/wasm-core-1/#grow-mem)

For example, start with one page and a maximum of three. Store 17 at offset 65535. Growing by three fails and a byte load at 65536 still traps. If growing by one succeeds, it returns 1. A raw read at 65535 still gives 17, and a raw read at 65536 now gives zero. Another instance importing the same memory sees the same bytes.

At the wasm32 limit of 65,536 pages the byte length is 2³². Every byte offset still fits in a 32-bit word, including the last one, `0xffffffff`. A bounds check that computes the length by multiplying the page count by 65,536 in 32-bit arithmetic would wrap to zero. [Checked range arithmetic](#checked-ranges-and-disjoint-subregions)

A caller holding a [checked region](#bounded-region-reads) of length 65536 still has that original range. Reading its offset 65536 gives a bounds error even after growth. An allocator can issue a grant covering the added bytes under its own contract. A later `memory.size` alone establishes how many pages exist. It supplies no ownership of a particular range. [LLVM lowering and caller](llvm-lowering.md#observing-wasm-memory-growth)

## Raw memory access

Each unsafe operation specifies the conditions its caller must uphold when the operation executes. For a raw RAM load, the addressed bytes must still be live and readable. A store requires writable storage, and some operations also require a particular alignment. Constructing a well-typed description of an access does not prove those conditions hold.

If execution violates a raw load or store’s preconditions, the target contract determines what guarantees, if any, apply. For example, a bare Wasm byte load traps when its effective address is outside the selected linear memory. A native raw load may specify an outcome only for a valid address. Sigmal promises no portable trap or error value for an invalid raw access. These rules apply when the operation executes. Evaluating its description remains pure and total. [WebAssembly memory instructions](https://webassembly.github.io/spec/core/exec/instructions.html#memory-instructions)

### A discarded Wasm load that can trap

Consider a raw wasm32 handler with one fixed 65,536-byte page of ordinary RAM. It grants reads throughout the page and promises a trap for an out-of-bounds byte load. Give the load a static displacement of 1. Wasm adds that displacement to the unsigned base address before checking the range. At base 65534 the effective address is 65535. At base 65535 it is 65536. At base `0xffffffff` it is 4,294,967,296. Only the first load completes. [WebAssembly memory instructions](https://webassembly.github.io/spec/core/exec/instructions.html#memory-instructions)

This script discards each loaded byte and counts how often execution reaches the next instruction.

```wast
(module
  (memory 1 1)
  (global $completed (mut i32) (i32.const 0))
  (func (export "probe") (param $base i32)
    (drop (i32.load8_u offset=1 (local.get $base)))
    (global.set $completed (i32.add (global.get $completed) (i32.const 1))))
  (func (export "completed") (result i32) (global.get $completed)))
(assert_return (invoke "probe" (i32.const 65534)))
(assert_trap (invoke "probe" (i32.const 65535)) "out of bounds memory access")
(assert_trap (invoke "probe" (i32.const -1)) "out of bounds memory access")
(assert_return (invoke "completed") (i32.const 1))
```

Running the script leaves the count at one. Constructing the corresponding Sigmal operation description performs none of these accesses. A checked subregion read tests the grant's range first and can return `Err OutOfBounds` even for an address inside this page. [Bounded-region reads](#bounded-region-reads) · [Preserving the trap through LLVM](llvm-lowering.md#preserving-a-wasm-trap)

### What remains in memory after a Wasm store traps

Suppose a raw wasm32 handler grants writes throughout one fixed, unshared page of ordinary RAM. Its out-of-bounds stores trap. The host retains the memory and can inspect it after the invocation. Compare two ways to write the low 16 bits of `0x1234DEAD`. One executes `i32.store16`. The other executes `i32.store8` twice, first writing `AD` at the base, then `DE` with a static displacement of 1. Each instruction checks its full byte range before changing memory. A trap ends the invocation. Writes completed by earlier instructions remain visible. [WebAssembly store instruction](https://www.w3.org/TR/wasm-core-1/#exec-store)

Start each call with the last four bytes set to `10 20 30 40`, in increasing address order.

| Base | One 16-bit store | Two byte stores |
| ---: | --- | --- |
| 65533 | Returns. Bytes are `10 AD DE 40`. | Returns with the same bytes. |
| 65535 | Traps. Bytes remain `10 20 30 40`. | Traps on the second store. Bytes are `10 20 30 AD`. |
| 65536 | Traps before writing. | Traps on the first store, before writing. |

At 65535 the trap and the surviving byte are both observable. Here both bytes come from one value already in hand. A lowering can combine these consecutive writes on a path where both bytes fit and nobody can observe the intermediate state in RAM. A device contract that counts writes requires its own access sequence. [LLVM lowering and caller](llvm-lowering.md#combining-two-wasm-stores) · [Ordering of observable operations](#what-a-ram-optimization-must-preserve)

### Copying overlapping bytes in Wasm

Consider one unshared wasm32 linear memory with the bulk-memory feature. The raw request takes a destination offset, a source offset, and a byte count, all unsigned 32-bit values. Its caller grants read access to the source bytes and write access to the destination bytes for the execution. The two ranges may overlap. Constructing the description leaves memory untouched. When the handler executes `memory.copy`, it first checks both mathematical end offsets against the current memory size. If either end exceeds that size, the instruction traps before writing any byte. Otherwise each destination byte takes the value its corresponding source byte held before the copy. Bytes outside the destination keep their values. [WebAssembly Core §4.4.7.11](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#exec-memory-copy)

For a one-page memory, a raw copy of two bytes starting at source 65535 traps, even when the destination has plenty of room. A zero-byte copy still checks both positions. Offset 65536 is a valid endpoint and 65537 is out of bounds.

A safe library can expose `copyWithin` on one exclusive region of initialized bytes. The region supplies the authority for both accesses, including when they overlap. The description holds the loan through execution. The caller supplies offsets relative to the region and a count. Both offset-plus-count sums must fit within the region length. A failed check returns `Err BoundsError` before issuing a copy. A successful copy returns `Ok unit`. For a successful empty copy, the handler can return after checking the endpoints. This also covers a region ending at 2³², where its exclusive end has no wasm32 byte address. [Range checks](#checked-ranges-and-disjoint-subregions) · [Deferred borrows](region-borrows.md#borrows-in-deferred-computations)

For example, grant five bytes starting at absolute offset 17. Start each row with the hex bytes `11 22 33 44 55`.

| Destination, source, count (relative) | Result | Five bytes after execution |
| --- | --- | --- |
| 1, 0, 4 | Success | `11 11 22 33 44` |
| 0, 1, 4 | Success | `22 33 44 55 55` |
| 4, 1, 2 | Bounds error, although every address fits in the page | `11 22 33 44 55` |
| 5, 5, 0 | Success at the exclusive end | `11 22 33 44 55` |
| 6, 0, 0 | Bounds error on the empty destination | `11 22 33 44 55` |

The [LLVM fixture](llvm-lowering.md#checking-a-copy-within-one-region) exercises both interfaces on the same memory. This byte-copy contract assumes ordinary, unshared RAM. Moving elements that own resources requires the [ownership rules](owned-fields.md#moving-one-field-of-a-record).

## Unsafe access and ownership

The layer above raw memory implements ownership. It can establish lifetimes, control borrowing, and grant exclusive access where its interface promises it. For example, a safe region read can use the owner to keep the storage live and a bounds check to validate the offset before issuing the raw load.

On a freestanding target, the ownership layer can turn memory granted at entry into a checked region. If it receives exclusive writable storage, it can build an allocator over that storage and pass the allocator to code that needs it. A raw entry point requires no heap or global allocator. The [aligned-slot example](buffers.md#allocating-aligned-slots-from-entry-memory) derives two live allocations from one such grant.

<span id="shared-and-mutable-byte-ranges"></span>[Shared and mutable borrows](region-borrows.md#shared-and-mutable-byte-ranges) describe which bytes may be read or written. A <span id="reborrowing-a-range"></span>[reborrow](region-borrows.md#reborrowing-a-range) can lend access to a smaller range. A <span id="borrows-in-deferred-computations"></span>[deferred computation](region-borrows.md#borrows-in-deferred-computations) can retain that access between calls. Its owner must account for <span id="when-a-pending-operation-releases-a-borrow"></span>[pending operations](region-borrows.md#when-a-pending-operation-releases-a-borrow) and for any <span id="moving-and-running-a-borrowed-action"></span>[action that can run again](region-borrows.md#moving-and-running-a-borrowed-action).

## Bounded-region reads

A layer above raw memory can expose a region with a known byte length. Its checked read can have type `Region -> Offset -> M (Result U8 BoundsError)`. For a 16-byte region, offsets 0 through 15 are in bounds. Reading offset 16 returns `Err OutOfBounds` without issuing a machine load. At offset 15, the operation issues a load and returns `Ok byte` if the load succeeds.

The check uses the length of the granted region, even if the backing memory extends beyond it. If an in-bounds load faults, the [raw operation’s target contract](#raw-memory-access) governs that fault. The bounds error reports only a failed range check. [Handling a recoverable error](errors.md#recoverable-errors)

### Checked ranges and disjoint subregions

For a grant of `L` bytes, a range with offset `o` and length `w` is within the grant exactly when `0 ≤ o ≤ L` and `0 ≤ w ≤ L − o` in mathematical integers. Check the offset before subtracting. The rule accepts a zero-length range at `L`. A load of positive width at that offset fails the check. In a 32-bit calculation, adding 4 to offset 4,294,967,294 wraps to 2. Such a four-byte range fails even in a grant of 4,294,967,295 bytes. The wrapped end is no evidence for bounds.

To split an exclusively borrowed byte range at `p`, check `0 ≤ p ≤ L`. On success, lend the half-open subranges `[0,p)` and `[p,L)` from the same storage. Offset zero in the second view denotes offset `p` in the parent. The parent cannot grant overlapping access while either child or its pending accesses are live. On failure, lend no children and leave the original grant usable. The split can be implemented by a library or by a host satisfying the same contract.

For `n` elements, [bounded positions](collections.md#checking-an-element-index-or-a-split-point) use `Fin n` for element positions and `Fin (S n)` for split points, including the final split. Access through either child still requires the appropriate grant and target layout. For a four-byte grant, split points 0 and 4 each give one empty child and one four-byte child. Splitting at 5 fails. An empty view owns access to no bytes and authorizes no dereference. Comparing offsets in different views first requires identifying the underlying storage and translating both ranges into it. In-bounds byte access alone establishes neither alignment nor the validity of a typed value.

### Width, alignment, and byte order

An interface for a typed load specifies the memory and range, access width in bytes, required alignment, byte order, and which bit patterns represent valid results. An ordinary RAM read needs initialized bytes that remain readable until the operation finishes. A safe adapter must establish those conditions before issuing a raw operation. It can obtain alignment from the allocation contract, prove it for a derived pointer, or check it through an operation the target supplies. Offset zero in a subregion inherits the alignment of that subregion's actual start.

For example, let an ordinary RAM grant start at a four-byte-aligned address. Bytes at offsets 1 through 4 contain `44 33 22 11` in hexadecimal. A four-byte aligned read at offset 1 fails the alignment check, even though all four bytes fit. A checked adapter that reports this failure must issue no raw load on that path. A read specified to allow unaligned input and decode little-endian bytes returns `0x11223344`. A big-endian decoder on the same bytes returns `0x44332211`. On stable RAM the adapter can implement either decoder with four valid byte reads when its contract permits them. A [Sigmal reader](running-compiler.md#reading-a-word-in-either-byte-order) checks the range and alignment before requesting the first byte.

A device register can require a single access of a specified width. Four byte reads may acknowledge or consume four events. The adapter needs a target operation satisfying the register's width, alignment, and observable access count. When the target provides no such operation, it cannot implement that interface by silently splitting the access.

The reference compiler provides [x86-64 32-bit register operations](running-compiler.md#binding-an-operation-record) for a four-byte-aligned mapped register. LLVM preserves one volatile access per executed request, in program order with other register requests. The caller supplies a mapping whose attributes preserve that width, count, and order at the device. Core Wasm has no equivalent device-access contract in this profile.

## Storage identity and overlapping regions

A memory value identifies storage. Passing it to a function preserves that identity. Deriving a subregion changes the range of offsets in view and preserves the identity of each byte in that range.

Consider a 16-byte region `r` of ordinary RAM with byte 4 initially zero. Let `s` be a four-byte subregion starting at offset 4 of `r`. In a single thread, execute a store of `42` at offset 0 of `s`. End the mutable borrow, then take a shared borrow and perform a checked read at offset 4 of `r`. Constructing the store leaves the byte at zero. If both accesses succeed and there is no intervening write, the read must return `Ok 42`. Both offsets designate the same byte.

This outcome is required of a pure memory model and of compiled programs. A pure model can represent regions as views into one explicit memory state and pass the state produced by the store to the read.

### What a RAM optimization must preserve

In a single-threaded region of initialized ordinary RAM, suppose the grant stays live, all accesses succeed, and the handler permits no outside writes during the sequence. A load after a store to the same byte must see the stored value. The backend may forward that value directly. It can also reuse a previous load across a store when it establishes that the byte ranges are disjoint. Distinct parameters, different offsets in different views, or a change of binding name establish no such fact on their own.

For example, reading byte 4 twice around a store through another parameter gives different results if that store changes byte 4. The [lowering fixture](llvm-lowering.md#checking-the-optimized-operations) exercises both an overlapping and an adjacent view of the same allocation. An intervening foreign call or handler request that can write the byte also invalidates the earlier observation. Reusing the load requires a contract that rules out such a write. If reads can fault, consume input, or observe an interrupt or another thread, the target's execution contract must account for those observations before combining reads.

### Reuse of released storage

A live grant covers a storage range for a specified lifetime. Finishing an allocation's lifetime ends the safe authority derived from that allocation, including its views. Returning the same numeric base address from a later allocation grants access under the new allocation's contract. An old address, saved offset, or ownership wrapper alone cannot authorize use of the new storage.

For example, suppose an allocator reuses a one-byte slot. Write 17 under the first grant and release it after its borrows end. Under the second grant initialize the byte to 42. A read authorized by the new grant now returns 42. A checked client cannot issue a read through the released owner. A raw target interface that allows forming an address from an integer still requires whatever current authority its execution contract specifies. No runtime allocation counter is required by this rule.

## Machine operations

The target determines which operations it supports. On a bare WebAssembly target, a memory operation can address linear memory. On a machine with a memory-mapped device, target-specific code can access device registers. An operation on a device is observable and belongs to the execution interface. Compile-time normalization cannot perform it.

For example, a device capability `device` can supply `read8 : Addr -> M U8`. Given a sequencing dictionary `m : Monad M` and a register address `addr`, this program reads the register twice and returns the second byte.

```sigmal
read = device.read8 addr;
m.bind U8 U8 read (\ (firstByte : U8) -> M U8 = read)
```

Binding `read` constructs one description. Executing the program performs the first read, then performs the second if the first completes. On a device where reading consumes a byte, both reads are observable even though the continuation discards `firstByte`.

A pure model can represent the device as a queue. Each read removes its head and passes the remaining queue to the next computation. Starting with bytes `17` and `42` produces `42` and an empty queue. A read from an empty queue can return a model outcome meaning “waiting for input.” Evaluating that model is a pure calculation. Running the same sequence against hardware uses the target's device access operation. Both interpretations use the [same sequencing interface](effects.md).

An [operating system](operating-systems.md) may supply mappings or enforce access permissions on a hosted target. A machine address alone does not grant a program access to an OS service.

### Checking both observations in Sigmal

Two small programs can use the same interface for a model and a target implementation. Each takes a result type `R`, a function that receives the final word, and a record of operations. The record determines how each operation supplies an answer to the rest of the program.

The [RAM program](../examples/store-delta.sigmal) computes the difference between two reads of byte 4. Its store uses offset zero in a second view. The offset is relative to that view, so the caller can choose whether the store changes byte 4.

```sigmal
{{#include ../examples/store-delta.sigmal}}
```

The [device program](../examples/read-second.sigmal) binds one read operation and uses it twice. Only the second word reaches `done`.

```sigmal
{{#include ../examples/read-second.sigmal}}
```

The [proof unit](../examples/machine-proof.sigmal) interprets both programs as functions on explicit state. It represents RAM by a function from offsets to bytes. The store constructs a new function that answers at the updated offset and delegates other reads to the original. The model computes a view’s offset with `wrapAdd base i`. This model agrees with the native examples when the sum fits in `U32` and the caller grants both views into one allocation without address wrap. For the device, the state is the position in a two-byte queue. Each read passes the next position to its continuation. A read at the end yields `Waiting`.

| Initial state | What the model proves |
| --- | --- |
| Byte 4 holds any byte `old`. The store view starts at 4. | The difference is `42 − old` modulo 2³². Byte 4 becomes 42 and byte 5 stays zero. |
| Byte 4 holds 17. The store view starts at 5. | The difference is zero. Byte 4 remains 17 and byte 5 becomes 42. |
| The queue holds any two bytes `a` and `b`. The cursor starts at 0. | The result is `b` widened to a word and the cursor ends at 2. |
| The cursor starts at 1 in the same queue. | The first read takes `b`. The second waits. |

Run the proof with the [reference compiler](running-compiler.md) from the repository root.

```sh
target/release/sigmalc check --unit delta=book/src/examples/store-delta.sigmal \
    --unit second=book/src/examples/read-second.sigmal < book/src/examples/machine-proof.sigmal
```

Changing the store offset to 1 invalidates the overlap proof. Removing the first read or returning the first word after two reads invalidates the queue proof. These checks establish what the programs do in the model. The [reference compiler](running-compiler.md#passing-ram-and-callbacks-to-a-function) runs both programs with caller-supplied pointers on x86-64 and Wasm. The target must preserve the [observations at execution](llvm-lowering.md#checking-the-optimized-operations).

### Signed division, remainder, and shifts in Wasm

A bare Wasm handler can expose `i32.div_s` and `i32.rem_s` as requests of type `I32 -> I32 -> M I32`. Constructing a request is total, including when its second operand is zero. Executing it either produces a signed word or traps. A pure model can describe both outcomes with an ordinary `Result I32 Unit`. The caller can inspect the model's result without executing the machine request.

| Dividend | Divisor | Signed quotient | Signed remainder |
| ---: | ---: | ---: | ---: |
| −7 | 3 | −2 | −1 |
| 7 | −3 | −2 | 1 |
| 7 | 0 | Trap | Trap |
| −2³¹ | −1 | Trap | 0 |

For a nonzero divisor, compute the mathematical quotient by truncating toward zero. The division traps if that quotient exceeds the signed word's maximum. The remainder is the dividend minus the divisor times the mathematical quotient. It still fits in the last row. Discarding the result of a division preserves any trap the caller could observe. [Wasm signed division](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#op-idiv-s) · [Wasm signed remainder](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#op-irem-s)

The [Sigmal implementation of this model](running-compiler.md#checking-signed-division-in-sigmal) uses `U32` bit patterns and distinguishes quotient overflow from a zero divisor. Its tests compare the results on Wasm and x86-64 with a calculation in 64 bits.

The same target's `i32.shl` accepts any pair of word bit patterns. Read the count as unsigned, reduce it modulo 32, and keep the low 32 bits of the shifted value. Shifting 1 by counts 31, 32, and 33 gives `0x80000000`, 1, and 2. Count `0xffffffff` also shifts by 31. This operation has a total pure model at `U32 -> U32 -> U32`. The [reference compiler](running-compiler.md#shifting-a-word) uses the same count rule for the logical right shift. Each interface above refers to a named machine operation. An ordinary binding determines the meaning of a source identifier such as `/`. [Wasm shift left](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#op-ishl) · [LLVM lowering and tests](llvm-lowering.md#checking-wasm-integer-operations-through-llvm)

### The integer instructions of wasm32

The wasm32 profile exposes 82 integer instructions: 39 for each of `i32` and `i64`, and four conversions between the two widths. Sixteen of them can trap, and a Sigmal operation lowered to one of those needs a proof that rules the case out or an error path for it.

| Instructions | Can trap | When |
| --- | --- | --- |
| `add`, `sub`, `mul`, `and`, `or`, `xor` | No | Arithmetic wraps at the width. |
| `shl`, `shr_s`, `shr_u`, `rotl`, `rotr` | No | The count is taken modulo the width. |
| `div_s` | Yes | A zero divisor, or the least value divided by −1. |
| `div_u`, `rem_s`, `rem_u` | Yes | A zero divisor. The least value has remainder 0 by −1. |
| `clz`, `ctz`, `popcnt`, `extend8_s`, `extend16_s`, `i64.extend32_s` | No | Counting zero bits of 0 gives the width. |
| `eqz` and the ten comparisons | No | The result is the `i32` 0 or 1. |
| `trunc_f32_s`, `trunc_f32_u`, `trunc_f64_s`, `trunc_f64_u` | Yes | NaN, or a value whose truncation is out of range. |
| The four `trunc_sat` forms | No | NaN gives 0, and other values clamp to the range. |
| `i32.wrap_i64`, `i64.extend_i32_s`, `i64.extend_i32_u` | No | |

The [inventory script](../examples/wasm-integer-inventory.wast) exports one function for each instruction and checks the boundary cases and traps in 122 assertions. `spectest-interp` from WABT passes all of them, and it fails the script when the expected result of a shift by the width is changed. The sign-extension and saturating instructions come from two proposals that the profile includes. Loads, stores, and memory growth have [their own contracts](#raw-memory-access).

```sh
wast2json wasm-integer-inventory.wast -o inventory.json
spectest-interp inventory.json
```

### The floating-point instructions of wasm32

None of the 54 instructions in the [floating-point inventory](../examples/wasm-float-inventory.wast) traps. Dividing zero by zero gives a NaN for either sign of each zero. Dividing a finite nonzero number by zero gives an infinity, negative exactly when the signs differ. Narrowing from `f64` to `f32` rounds to nearest with ties to even and gives a signed infinity on overflow. Converting the unsigned `i32` 4,294,967,295 gives that value as `f64` and 4,294,967,296 as `f32`. [WebAssembly numeric instructions](https://webassembly.github.io/spec/core/exec/numerics.html#op-fdiv)

A NaN result from arithmetic has the canonical payload if every NaN input was canonical, including when there were no NaN inputs. Otherwise the result must have the quiet bit set and may have the canonical payload. The script checks these cases with `nan:canonical` and `nan:arithmetic`, respectively. Both allow either sign. WebAssembly’s deterministic profile requires a positive canonical NaN for these arithmetic results. A [pure addition dictionary](core/numbers.md#a-pure-addition-dictionary-for-binary32) that promises reproducible bits must choose a specific result. [WebAssembly NaN results](https://webassembly.github.io/spec/core/exec/numerics.html#aux-nans)

For example, `0x7fa00001` encodes a signaling NaN in binary32. Applying `nearest`, `min` or `max` to it must produce a quiet NaN. Applying `neg` gives exactly `0xffa00001`. The sign operations `abs`, `neg` and `copysign` preserve every other bit, and `reinterpret` preserves all bits. [WebAssembly rounding](https://webassembly.github.io/spec/core/exec/numerics.html#op-fnearest) · [Passing bit patterns through LLVM](llvm-lowering.md#passing-floating-point-bit-patterns)

WABT 1.0.36 and Wasmtime 48.0.11 pass all 93 assertions. WABT also counts the module itself as one test.

```sh
wast2json wasm-float-inventory.wast -o floats.json
spectest-interp floats.json
```

### The same integer contract on a native target

A native profile gives each integer operation the result or refusal that the wasm32 instruction has. Machine code and LLVM leave some of these cases undefined, so the lowering supplies them: it reduces a shift or rotation count modulo the width, tests a divisor for zero, tests signed division for the least value over −1, and tests a truncation for NaN and range before converting. The remainder in that overflow case is 0, with no refusal.

A [C fixture](../examples/native-integer-contract.c) writes these operations for 32 and 64 bits using unsigned arithmetic only. GCC 15 and Clang 20 build it on x86-64 Linux with the undefined-behavior sanitizer set to abort, and it runs its sixteen checks at each width and returns zero. Removing the zero-divisor test makes the sanitizer stop the program. Clang evaluates the checks to zero for eight further targets, among them Windows x64, arm64 macOS, PowerPC64, s390x, and 32-bit x86. No program ran there.

The range test for a truncation needs care at 64 bits. A value is in range when it lies above the least integer minus one. In binary64 that bound rounds to −2⁶³ itself, which is in range, so a strict comparison alone refuses it. The fixture first compared strictly and failed that case. It now also accepts a value that is at least the least integer.

### The same floating-point contract on a native target

A native implementation must round each operation separately to its declared format. For example, with `d = 2⁻²⁷`, the exact product in `(1 + d) × (1 − d) − 1` is 1 − 2⁻⁵⁴. That is halfway between 1 and the preceding binary64 value. The ties-to-even rule rounds the product to 1, so the subtraction gives zero. Fusing the multiplication and subtraction gives −2⁻⁵⁴.

The [C fixture](../examples/native-float-contract.c) assumes IEEE binary32 and binary64, with bit 51 as the binary64 quiet bit. It requires [nearest-even rounding, gradual underflow, masked traps and unobservable status flags](llvm-lowering.md#adding-binary32-with-a-specified-nan-result). It checks `FLT_EVAL_METHOD == 0` to exclude excess precision. The build must also disable contraction and fast math.

The fixture implements binary64 `min`, `max` and `nearest` without a math library. Each helper returns `0x7ff8000000000000` for any NaN input. This is one result Wasm permits. Returning a signaling NaN unchanged from `nearest` fails check 16. Minimum orders −0 below +0, maximum prefers +0, and rounding to an integer preserves the sign of a zero result.

```sh
cc -std=c11 -O2 -DNATIVE_CALLER -ffp-contract=off \
   -fsanitize=undefined -fno-sanitize-recover=all native-float-contract.c -o check-floats
./check-floats
```

GCC 15 and Clang 20 pass all 18 checks on x86-64 Linux at `-O0` and `-O2`, with constants and with inputs read from volatile storage. At `-O2`, both fail with `-ffast-math`. Enabling `-mfma -ffp-contract=fast` instead fails check 18, the product above. Clang also folds the constant checks to zero for eight other targets. On 32-bit x86 the default evaluation method is 2 and fails the assertion. The build with `-msse2` passes. No program ran on the eight targets.

### The atomic instructions of wasm32

An atomic load, store, read-modify-write, or compare-exchange traps in two cases: its address is not a multiple of the access size, or the access leaves the memory. Otherwise it is total. A read-modify-write returns the value it replaced and wraps at the width. A compare-exchange returns the old value and stores only when that value equals the expected one. A narrow form changes its own bytes and returns the old value zero-extended. A one-byte access has no alignment to violate.

The [atomic script](../examples/wasm-atomic-inventory.wast) exercises `i32` and `i64` forms and one 8-bit form on a shared memory page. WABT 1.0.36 passes its 23 assertions with threads enabled. Its interpreter reports an unaligned address and an address past the memory with the same message. The script checks that both accesses trap. Wasmtime 48.0.11 also passes the script and distinguishes the two messages.

```sh
wast2json --enable-threads wasm-atomic-inventory.wast -o atomics.json
spectest-interp --enable-threads atomics.json
```

### Waiting on an atomic word in wasm32

A handler can execute a wait on a shared word when its host allows the caller to block. Building the request reads no bytes and suspends nobody. A safe interface keeps the word live [while the wait is pending](region-borrows.md#when-a-pending-operation-releases-a-borrow) and permits another caller to notify the same location. A wait can block indefinitely, so running it belongs to the effect handler.

`memory.atomic.wait32` and `memory.atomic.wait64` take an address, an expected value of the indicated width, and a signed `i64` timeout in nanoseconds. A negative timeout never expires. The operation compares the word atomically and returns an `i32`.

| Result | What the caller learns |
| --- | --- |
| 1 | The comparison found a different value. This takes precedence over a zero timeout. |
| 2 | The values matched and the wait timed out. |
| 0 | A notification woke the caller. The word can still hold the expected value. |

`memory.atomic.notify` wakes callers waiting at the same effective address in the same memory, up to an unsigned `i32` count. It returns the number woken. A notification with no waiters leaves no credit for a future wait. Neither instruction writes the word. A caller waiting for a condition must check it again after waking.

The wait checks four or eight bytes at their natural alignment. Notify checks four bytes even when it wakes a 64-bit waiter. A misaligned or out-of-bounds address traps. Wait also traps on unshared memory. Notify can run there and returns zero in the absence of host waiters. The [WebAssembly threads proposal](https://github.com/WebAssembly/threads/blob/main/proposals/threads/Overview.md#wait-and-notify-operators) also specifies a trap if admitting a waiter would bring the count to 2³².

The [wait script](../examples/wasm-wait.wast) checks both widths at the same address. With only bit 32 set, a zero-timeout wait for zero returns 2 at width 32 and 1 at width 64. A worker then waits on two other words in turn. The notifying instance must wake one waiter each time. Both waits return 0 and both words remain zero. Wasmtime 48.0.11 passed all 25 assertions.

```sh
wasmtime wast -W threads=y wasm-wait.wast
```

The notifier retries if it ran too early. Each worker wait has a five-second timeout and the notifier makes at most 5,000 attempts per word. A machine that fails to schedule both actors in time can fail this test. The script makes no timing guarantee and does not exercise an infinite wait or the waiter limit.

### The same atomic contract on a native target

For loads, stores, read-modify-write operations and compare-exchange, the native lowering must preserve the wasm32 result and meet two further obligations. A misaligned atomic access is undefined on a native target, where Wasm traps, so the lowering tests the address or carries a proof of its alignment. The target must also provide the access width without a lock, since a lock hidden in a runtime library is no atomic access to another program that shares the memory.

A [C fixture](../examples/native-atomic-contract.c) asserts lock-free 8-bit, 32-bit, and 64-bit accesses and checks the results of each read-modify-write, of a failed and a successful compare-exchange, and of the alignment test. GCC 15 and Clang 20 build it on x86-64 Linux with the undefined-behavior sanitizer, and it returns zero. It runs in one thread, so it checks results and says nothing about ordering between threads. Clang accepts the assertions for Windows x64, arm64 macOS, AArch64, RISC-V 64, PowerPC64, s390x, 32-bit x86, ARMv7, and wasm32. For 32-bit RISC-V the 64-bit assertion fails, and for ARMv6-M all of them fail. A profile for such a target offers the narrower widths or none.

### Sharing an atomic counter

A machine library can lend two callers access to one initialized, four-byte-aligned `U32` counter in shared RAM. Each grant permits an atomic increment and keeps the storage live. The library can expose a request of type `M U32`. Constructing that request leaves the counter untouched. Each time a handler executes it, one indivisible operation reads the old word, adds one modulo 2³², and returns the old word. Discarding the result still advances the counter.

A pure model can take a finite schedule and thread one word through the requests in that order. With the counter at 17 and one completed request from each of two callers, one caller receives 17, the other receives 18, and the final word is 19. A schedule in which both receive 17 is invalid. Starting at 4,294,967,295 returns that value and leaves zero. Independently constructed grants for *different* counters can of course return the same number.

This interface permits concurrent atomic access to the designated word. It grants neither caller an ordinary mutable slice of the word. Each holder can learn from its result that the other holder has advanced the counter. The backing word stays live and all concurrent accesses in this example are atomic. The order of increments on this counter alone supplies no guarantee about when another caller can read an unrelated payload. [LLVM and WebAssembly counter fixture](llvm-lowering.md#checking-a-shared-counter)

Compiled Sigmal code can [send this request to a caller-supplied atomic callback](running-compiler.md#sharing-an-atomic-counter-through-a-callback). The callback owns the target operation; the checked Sigmal function describes when to request it and where to send its answer.

### Publishing one word to another caller

A one-use publisher and a reader share two disjoint, four-byte-aligned words in coherent RAM. The library initializes the atomic flag to zero before sharing its endpoints. Only the publisher may write either word. Its safe contract transfers this permission into the once-usable publish request. Executing the request stores one `U32` payload and gives up permission to edit it again. A release store of one to the flag then publishes the frozen payload and uses the publisher’s final permission to write the flag. Constructing the request changes no RAM. [Ownership of a deferred action](region-borrows.md#moving-and-running-a-borrowed-action)

Each execution of the reader’s request makes one acquire load of the flag. On zero it returns `NotReady` without reading the payload. On one it reads the payload and returns a copy. The release store is the only write of one, so observing that write establishes the ordering from the payload store to this read. The library supplies the conditional read permission and keeps both words live. The flag alone cannot give an arbitrary pointer those permissions. The reader can repeat its request after success because nobody may modify the published payload or reset the flag.

For a payload of 42, a racing attempt can return `NotReady` or `Ready 42`. It may never return `Ready` with the previous contents of the payload. The interface promises no retry or waiting period. A handler can sequence another attempt if its caller requests one. Reusing the same slot for a later publication would require a protocol accounting for readers that might still be using the first value. This fixture releases the storage only once both endpoints and their pending accesses are finished. [LLVM acquire and release semantics](https://releases.llvm.org/20.1.0/docs/LangRef.html#atomic-memory-ordering-constraints) · [Native caller and AArch64 lowering](llvm-lowering.md#checking-publication-across-two-memory-locations)

### A processor operation with an explicit handler

For an x86 environment that grants access to `CPUID`, a CPU capability can supply the following request. The caller passes the leaf and subleaf as unsigned 32-bit words and receives the four result words when the request executes.

```sigmal
&{
    cpuid : U32 -> U32 -> M (&{ eax : U32; ebx : U32; ecx : U32; edx : U32; });
}
```

The x86 handler supplies the leaf in EAX and the subleaf in ECX for leaves that use it. It returns the instruction's EAX, EBX, ECX, and EDX values. The profile must say where execution is permitted and give the instruction's ordering and failure contract when it exposes that behavior. A model handler can instead look up the pair in an explicitly supplied table. Neither elaborating the request nor checking the result type queries the build host's CPU. [Intel instruction reference](https://www.intel.com/content/dam/develop/external/us/en/documents/architecture-instruction-set-extensions-programming-reference-806695.pdf#page=17)

A bare Wasm target has no implicit x86 CPU capability. If an entry requires one and has no implementation or declared host import to supply it, the build reports the missing requirement. Code consuming a result record already supplied by its caller has no such dependency.

## Allocation and representation

The pure core gives values immutable semantics. A backend needs representations for records and inductive values that support projection and pattern matching. An allocator can manage storage explicitly, and a library can provide a default allocator or reference-counted values. Freestanding execution requires no tracing garbage collector or mandatory managed runtime. For a graph that also holds an OS handle, the [shared-owner contract](ownership.md#reference-cycles-and-an-owed-close) accounts for its promised close.

Dependent field types constrain which values can inhabit a record. They do not prescribe adjacent bytes, field offsets, or whether a type or proof needs a runtime representation. Address width, alignment, and externally visible layout belong to the [target ABI](ffi.md).

The [checked split](#checked-ranges-and-disjoint-subregions) establishes disjointness for adjacent subregions. A caller can also supply [a proof for two exclusive loans](region-borrows.md#passing-a-proof-for-two-exclusive-loans) anywhere within one live byte grant. The [ownership layer](ownership.md) specifies transfers, borrows, and normal cleanup. Lifetime syntax and abort-time reclamation remain [open design questions](open-questions.md).
