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

### Copying overlapping bytes in Wasm

Consider one unshared wasm32 linear memory with the bulk-memory feature. The raw request takes a destination offset, a source offset, and a byte count, all unsigned 32-bit values. Its caller grants read access to the source bytes and write access to the destination bytes for the execution. The two ranges may overlap. Constructing the description leaves memory untouched. When the handler executes `memory.copy`, it first checks both mathematical end offsets against the current memory size. If either end exceeds that size, the instruction traps before writing any byte. Otherwise each destination byte takes the value its corresponding source byte held before the copy. Bytes outside the destination keep their values. [WebAssembly Core §4.4.7.11](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#exec-memory-copy)

For a one-page memory, a raw copy of two bytes starting at source 65535 traps, even when the destination has plenty of room. A zero-byte copy still checks both positions. Offset 65536 is a valid endpoint and 65537 is out of bounds.

A safe library can expose `copyWithin` on one exclusive region of initialized bytes. The region supplies the authority for both accesses, including when they overlap. The description holds the loan through execution. The caller supplies offsets relative to the region and a count. Both offset-plus-count sums must fit within the region length. A failed check returns `Err BoundsError` before issuing a copy. A successful copy returns `Ok unit`. For a successful empty copy, the handler can return after checking the endpoints. This also covers a region ending at 2³², where its exclusive end has no wasm32 byte address. [Range checks](#checked-ranges-and-disjoint-subregions) · [Deferred borrows](#borrows-in-deferred-computations)

For example, grant five bytes starting at absolute offset 17. Start each row with the hex bytes `11 22 33 44 55`.

| Destination, source, count (relative) | Result | Five bytes after execution |
| --- | --- | --- |
| 1, 0, 4 | Success | `11 11 22 33 44` |
| 0, 1, 4 | Success | `22 33 44 55 55` |
| 4, 1, 2 | Bounds error, although every address fits in the page | `11 22 33 44 55` |
| 5, 5, 0 | Success at the exclusive end | `11 22 33 44 55` |
| 6, 0, 0 | Bounds error on the empty destination | `11 22 33 44 55` |

The [LLVM fixture](llvm-lowering.md#checking-a-copy-within-one-region) exercises both interfaces on the same memory. This byte-copy contract assumes ordinary, unshared RAM. Moving elements that own resources requires the [ownership rules](ownership.md#moving-one-field-of-a-record).

## Unsafe access and ownership

The layer above raw memory implements ownership. It can establish lifetimes, control borrowing, and grant exclusive access where its interface promises it. For example, a safe region read can use the owner to keep the storage live and a bounds check to validate the offset before issuing the raw load.

On a freestanding target, the ownership layer can turn memory granted at entry into a checked region. If it receives exclusive writable storage, it can build an allocator over that storage and pass the allocator to code that needs it. A raw entry point requires no heap or global allocator.

The [ownership and cleanup rules](ownership.md) specify how the safe layer checks transfers, borrows, and close obligations across calls. The following examples apply those rules to memory that a deferred operation can still access.

### Borrows in deferred computations

A deferred computation that borrows a region carries that borrow for as long as it can still access the region. This includes access by a continuation or by another usable copy of the description. A function may return the computation if the caller can keep the borrow valid through its use.

Suppose a function borrows a nonempty buffer and returns a computation that reads its first byte.

| Sequence | Safe-layer outcome |
| --- | --- |
| Keep the borrow valid, execute the read, discard the description, then release the buffer. | Accepted. The buffer is live when the read executes. |
| Construct the read, release the buffer, then execute the read. | Rejected. Offset zero was in bounds at construction, but the borrow would outlive its storage. |

If the description is reusable, executing it once leaves the borrow in force while another execution is possible. Discarding an unexecuted description can end its borrow once no copy or pending operation can use it.

### When a pending operation releases a borrow

| Execution state | Consequence of discarding the user-visible handle |
| --- | --- |
| Constructed, never started | The description can release its capture if no other usable handle or continuation retains it. No device request occurred. |
| Started, still pending | The executor must keep the storage grant live for the device. Dropping the user's reference cannot make the bytes available for conflicting use. |
| Cancellation requested | The same restriction lasts until the executor knows that further access is impossible. Requesting cancellation alone supplies no such evidence. |
| Completed, or cancellation confirmed with no further access | The pending use releases its grant. Any reusable handle still capable of starting another access continues to hold its own borrow. |

For instance, if the last user-visible handle to a pending write disappears, an implementation can transfer the grant to a pending-operation table. It can also use another ownership representation with the same lifetime. Reusing the bytes while the device can still write is invalid in either representation. A target on which cancellation cannot be confirmed must keep the grant live until completion or until its execution contract otherwise establishes quiescence.

### Moving and running a borrowed action

In the safe ownership layer, a deferred action that captures a mutable borrow carries the authority to write through that borrow. Its handle can move to a new binding, a record field, or a closure. After a move, only the destination can use the handle. Running the action borrows its handle exclusively for the duration of the run. When the run finishes, the holder can run it again. The captured borrow of the underlying bytes lasts as long as the action can use them, including between runs. A containing record can transfer just the [independently owned field captured by a closure](ownership.md#capturing-one-owned-field-in-a-closure).

Suppose `bump` adds one to a borrowed byte of ordinary RAM, initially zero. Assume each write succeeds and no other code writes that byte.

| Sequence | Safe-layer outcome |
| --- | --- |
| Run `bump` to completion twice in succession. | Accepted. The byte holds `2` after the second run. |
| Move `bump` to `next`, then run `bump`. | Rejected. The handle now belongs to `next`. |
| Start a run, then start another while the first write is pending. | Rejected. The first run still holds the exclusive borrow of the handle. |

A generic function that constructs `&{ left = x; right = x; }` needs a copyable argument. The safe layer rejects `bump` as that argument, even inside a record or a closure. An action that captures only a shared read borrow and otherwise copyable values can be copied. Its copies keep the shared borrow live until none can use it and all pending accesses have ended.

### Shared and mutable byte ranges

In the safe ownership layer, a borrow of ordinary RAM covers a range of bytes in the underlying storage. Shared borrows permit reads and may overlap. A mutable borrow permits writes and requires exclusive access to its range for its lifetime. Two independently usable borrows may coexist if both are shared or if the safe layer can establish that their ranges are disjoint. The same rule applies when different views name the same storage.

Suppose a reusable deferred read holds a shared borrow of just byte 4 in a 16-byte region. The following cases assume that borrow is still live.

| Additional borrow | Safe-layer outcome |
| --- | --- |
| A shared borrow of byte 4 | Allowed. Both borrows permit reads. |
| A mutable borrow of byte 4 | Rejected. Scheduling the write after the read does not end a borrow that the read can use again. |
| A mutable borrow of byte 5 | Allowed. The two one-byte ranges are disjoint. |

If the read borrows the whole region and only accesses byte 4, its borrow also covers byte 5. In that case the write to byte 5 must wait until the shared borrow ends. The borrow ends once no usable copy, continuation, or pending access can use it.

### Reborrowing a range

A reborrow derives access from an existing borrow. Its range must fit within the parent's grant, and its access cannot exceed the parent's. A shared borrow can lend shared access. An exclusive borrow can lend shared or exclusive access, subject to the same conflict checks as any other borrow. The parent cannot end while the child or any pending access through it still needs the storage.

For example, an exclusive borrow covering bytes `[0,4)` can lend shared access to `[1,3)`. While the child is live, a write to byte 2 through the parent conflicts with that shared access. A write to byte 3 can proceed when the interface can establish its disjoint one-byte range. A child requesting `[2,5)` fails the range check. After the shared child and all its pending accesses end, the owner of the parent can again borrow byte 2 exclusively. Moving the child into a closure or returning it across a compile-unit boundary preserves its range and lifetime.

## Bounded-region reads

A layer above raw memory can expose a region with a known byte length. Its checked read can have type `Region -> Offset -> M (Result U8 BoundsError)`. For a 16-byte region, offsets 0 through 15 are in bounds. Reading offset 16 returns `Err OutOfBounds` without issuing a machine load. At offset 15, the operation issues a load and returns `Ok byte` if the load succeeds.

The check uses the length of the granted region, even if the backing memory extends beyond it. If an in-bounds load faults, the [raw operation’s target contract](#raw-memory-access) governs that fault. The bounds error reports only a failed range check. [Handling a recoverable error](errors.md#recoverable-errors)

### Checked ranges and disjoint subregions

For a grant of `L` bytes, a range with offset `o` and length `w` is within the grant exactly when `0 ≤ o ≤ L` and `0 ≤ w ≤ L − o` in mathematical integers. Check the offset before subtracting. The rule accepts a zero-length range at `L`. A load of positive width at that offset fails the check. In a 32-bit calculation, adding 4 to offset 4,294,967,294 wraps to 2. Such a four-byte range fails even in a grant of 4,294,967,295 bytes. The wrapped end is no evidence for bounds.

To split an exclusively borrowed byte range at `p`, check `0 ≤ p ≤ L`. On success, lend the half-open subranges `[0,p)` and `[p,L)` from the same storage. Offset zero in the second view denotes offset `p` in the parent. The parent cannot grant overlapping access while either child or its pending accesses are live. On failure, lend no children and leave the original grant usable. The split can be implemented by a library or by a host satisfying the same contract.

For `n` elements, [bounded positions](collections.md#checking-an-element-index-or-a-split-point) use `Fin n` for element positions and `Fin (S n)` for split points, including the final split. Access through either child still requires the appropriate grant and target layout. For a four-byte grant, split points 0 and 4 each give one empty child and one four-byte child. Splitting at 5 fails. An empty view owns access to no bytes and authorizes no dereference. Comparing offsets in different views first requires identifying the underlying storage and translating both ranges into it. In-bounds byte access alone establishes neither alignment nor the validity of a typed value.

### Width, alignment, and byte order

An interface for a typed load specifies the memory and range, access width in bytes, required alignment, byte order, and which bit patterns represent valid results. An ordinary RAM read needs initialized bytes that remain readable until the operation finishes. A safe adapter must establish those conditions before issuing a raw operation. It can obtain alignment from the allocation contract, prove it for a derived pointer, or check it through an operation the target supplies. Offset zero in a subregion inherits the alignment of that subregion's actual start.

For example, let an ordinary RAM grant start at a four-byte-aligned address. Bytes at offsets 1 through 4 contain `44 33 22 11` in hexadecimal. A four-byte aligned read at offset 1 fails the alignment check, even though all four bytes fit. A checked adapter that reports this failure must issue no raw load on that path. A read specified to allow unaligned input and decode little-endian bytes returns `0x11223344`. A big-endian decoder on the same bytes returns `0x44332211`. On stable RAM the adapter can implement either decoder with four valid byte reads when its contract permits them.

A device register can require a single access of a specified width. Four byte reads may acknowledge or consume four events. The adapter needs a target operation satisfying the register's width, alignment, and observable access count. When the target provides no such operation, it cannot implement that interface by silently splitting the access.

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

### Signed division, remainder, and shifts in Wasm

A bare Wasm handler can expose `i32.div_s` and `i32.rem_s` as requests of type `I32 -> I32 -> M I32`. Constructing a request is total, including when its second operand is zero. Executing it either produces a signed word or traps. A pure model can describe both outcomes with an ordinary `Result I32 Unit`. The caller can inspect the model's result without executing the machine request.

| Dividend | Divisor | Signed quotient | Signed remainder |
| ---: | ---: | ---: | ---: |
| −7 | 3 | −2 | −1 |
| 7 | −3 | −2 | 1 |
| 7 | 0 | Trap | Trap |
| −2³¹ | −1 | Trap | 0 |

For a nonzero divisor, compute the mathematical quotient by truncating toward zero. The division traps if that quotient exceeds the signed word's maximum. The remainder is the dividend minus the divisor times the mathematical quotient. It still fits in the last row. Discarding the result of a division preserves any trap the caller could observe. [Wasm signed division](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#op-idiv-s) · [Wasm signed remainder](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#op-irem-s)

The same target's `i32.shl` accepts any pair of word bit patterns. Read the count as unsigned, reduce it modulo 32, and keep the low 32 bits of the shifted value. Shifting 1 by counts 31, 32, and 33 gives `0x80000000`, 1, and 2. Count `0xffffffff` also shifts by 31. This operation has a total pure model at `U32 -> U32 -> U32`. Each interface above refers to a named machine operation. An ordinary binding determines the meaning of a source identifier such as `/`. [Wasm shift left](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#op-ishl) · [LLVM lowering and tests](llvm-lowering.md#checking-wasm-integer-operations-through-llvm)

### Sharing an atomic counter

A machine library can lend two callers access to one initialized, four-byte-aligned `U32` counter in shared RAM. Each grant permits an atomic increment and keeps the storage live. The library can expose a request of type `M U32`. Constructing that request leaves the counter untouched. Each time a handler executes it, one indivisible operation reads the old word, adds one modulo 2³², and returns the old word. Discarding the result still advances the counter.

A pure model can take a finite schedule and thread one word through the requests in that order. With the counter at 17 and one completed request from each of two callers, one caller receives 17, the other receives 18, and the final word is 19. A schedule in which both receive 17 is invalid. Starting at 4,294,967,295 returns that value and leaves zero. Independently constructed grants for *different* counters can of course return the same number.

This interface permits concurrent atomic access to the designated word. It grants neither caller an ordinary mutable slice of the word. Each holder can learn from its result that the other holder has advanced the counter. The backing word stays live and all concurrent accesses in this example are atomic. The order of increments on this counter alone supplies no guarantee about when another caller can read an unrelated payload. [LLVM and WebAssembly counter fixture](llvm-lowering.md#checking-a-shared-counter)

### Publishing one word to another caller

A one-use publisher and a reader share two disjoint, four-byte-aligned words in coherent RAM. The library initializes the atomic flag to zero before sharing its endpoints. Only the publisher may write either word. Its safe contract transfers this permission into the once-usable publish request. Executing the request stores one `U32` payload and gives up permission to edit it again. A release store of one to the flag then publishes the frozen payload and uses the publisher’s final permission to write the flag. Constructing the request changes no RAM. [Ownership of a deferred action](#moving-and-running-a-borrowed-action)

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

The pure core gives values immutable semantics. A backend needs representations for records and inductive values that support projection and pattern matching. An allocator can manage storage explicitly, and a library can provide a default allocator or reference-counted values. Freestanding execution requires no tracing garbage collector or mandatory managed runtime.

Dependent field types constrain which values can inhabit a record. They do not prescribe adjacent bytes, field offsets, or whether a type or proof needs a runtime representation. Address width, alignment, and externally visible layout belong to the [target ABI](ffi.md).

The [checked split](#checked-ranges-and-disjoint-subregions) establishes disjointness for adjacent subregions. The [ownership layer](ownership.md) specifies transfers, borrows, and normal cleanup. Lifetime syntax, general disjointness evidence, and abort-time reclamation remain [open design questions](open-questions.md).
