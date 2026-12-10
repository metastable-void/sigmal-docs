# Machine and memory

On each supported target, Sigmal’s lowest layer must be able to express the same observable machine behavior as C or Rust code with access to the same resources. The lowest layer is unsafe. Every machine operation and every resource it uses must be explicit. The entry contract identifies the memory the execution environment supplies and any CPU or device facilities the program can use. This rule applies even on a freestanding target with a single address space.

Evaluating a Sigmal expression is pure at every layer, including this one. For example, `machine.load8 memory offset` can denote a computation of type `M U8`. Evaluating the expression constructs the computation. Executing it at a valid offset reads the byte currently in memory. A store works similarly. Constructing it leaves memory untouched, and executing it can update memory in place.

When the target implementation is known, the compiler may lower a sequence of these operations directly to load and store instructions, preserving their observable behavior. The source-level effect interface requires neither a runtime allocation for each operation nor a copy of the memory.

## Memory at entry

For each memory an entry point uses, its contract declares where the memory comes from and which accesses the environment grants. The target can bind memory when it creates an instance, or the caller can supply memory on each invocation. A contract can use both. The contract states how addresses or offsets identify bytes and what range may be read or written. The unsafe caller must uphold any stated preconditions, including how long the bytes stay valid.

The [checksum export](ffi.md#exporting-a-checksum) shows both forms. Its native caller supplies a pointer and byte count on each call. The Wasm entry binds a particular linear memory in the instance. Each invocation then supplies an offset and byte count within that memory. In both cases the caller grants read access to the specified range until the call returns.

Suppose instances A and B have distinct memories. Byte zero holds `17` in A and `42` in B. Executing the same one-byte read at offset zero returns `17` in A and `42` in B. If both instances bind the same memory instead, offset zero designates the same byte. The binding determines storage identity.

## Raw memory access

Each unsafe operation specifies the conditions its caller must uphold when the operation executes. For a raw RAM load, the addressed bytes must still be live and readable. A store requires writable storage, and some operations also require a particular alignment. Constructing a well-typed description of an access does not prove those conditions hold.

If execution violates a raw load or store’s preconditions, the target contract determines what guarantees, if any, apply. For example, a bare Wasm byte load traps when its effective address is outside the selected linear memory. A native raw load may specify an outcome only for a valid address. Sigmal promises no portable trap or error value for an invalid raw access. These rules apply when the operation executes. Evaluating its description remains pure and total. [WebAssembly memory instructions](https://webassembly.github.io/spec/core/exec/instructions.html#memory-instructions)

## Unsafe access and ownership

The layer above raw memory implements ownership. It can establish lifetimes, control borrowing, and grant exclusive access where its interface promises it. For example, a safe region read can use the owner to keep the storage live and a bounds check to validate the offset before issuing the raw load.

On a freestanding target, the ownership layer can turn memory granted at entry into a checked region. If it receives exclusive writable storage, it can build an allocator over that storage and pass the allocator to code that needs it. A raw entry point requires no heap or global allocator.

### What a safe interface must preserve

The pure kernel can type a function that places its argument in two record fields. Whether executing code may give both fields independent access to one writable grant is a separate judgment of the safe ownership layer. An interface admitting two runtime uses must require copyability or otherwise justify those uses. A closure, dictionary, default argument, or record field cannot hide an additional use.

A separately checked safe call must establish the access it transfers or borrows, the grants retained by its result or pending work, and when the caller can reuse them. The upper-layer ownership checker verifies these conditions and publishes them with the safe interface. It can use checked Sigmal types and evidence to establish individual obligations. A host implementation must satisfy the same conditions. An unchecked assertion by a host is an unsafe boundary and cannot serve as a kernel proof.

| Client operation | Required outcome |
| --- | --- |
| Supply a copied shared-read handle to a function that performs two reads | Allowed when the handle and its captures are copyable and the grant remains live. Each executed read still occurs. |
| Supply an exclusive action to a generic function that puts its argument into two independently usable fields | Reject at the safe boundary. The core typing of the ordinary pair constructor alone supplies no copy permission. |
| Build a record with the same fields as an ownership interface | Matching structural fields supplies no fresh storage grant. Every operation that needs one must obtain its authority from a valid source. |
| Construct a public nominal wrapper around a number equal to a machine address | The wrapper distinguishes types. It grants access only if the checked interface also establishes the required authority. |

In a branch that moves an exclusive handle, its old binding becomes unusable. After a join, a use of that binding must be valid along every path that can reach it. For example, if one branch moves `x` into a returned action while another retains `x`, a common following statement cannot use `x` unconditionally. Two inserted references to the same noncopyable lexical default undergo exactly the checks that two written references would. Merely mentioning a value in a type during checking issues no request and grants no extra runtime access.

### Ownership at a compile-unit boundary

The upper-layer ownership checker enforces moves and borrows at compile time. It checks the producer against its published contract and checks each safe caller against the same contract. The kernel checks the ordinary term and its type. Ownership judgments add no reduction rule to the kernel. Safe calls use ordinary application syntax.

A published safe interface accompanies the value it describes, including a function returned in a record or captured in a closure. It must give the importing checker enough information to answer these questions.

| At a call | What the interface specifies |
| --- | --- |
| Which inputs does the callee use? | For each resource-bearing argument or capture, whether the call moves it, copies it under a copyability requirement, or borrows it with shared or exclusive access. Identify the storage and range of each borrow in terms of the inputs or supplied grants. |
| What can escape? | For each return path, which grants or borrows a result, closure, or pending operation retains. Identify the source and lifetime of each. Distinguish a fresh grant from a view into caller-owned storage. |
| When can the caller use the storage again? | Which accesses end on return, and which require release of a returned value, completion of an operation, or confirmed cancellation. A recoverable failure can have different ownership consequences from success. |

The producer checks the body with the permissions promised for its parameters. Moving an input consumes the old binding on that path. Copying a resource requires evidence of copyability. Borrowing requires a live grant with compatible access for the borrowed range. The checker follows these uses through projections, applications, captures, and branch results. Each return must justify its advertised grants and account for every borrow that can still access the storage. A body that stores a borrowed buffer in a returned closure cannot publish a contract claiming that its last borrow ends on return.

The consumer instantiates these obligations at the actual arguments, checks for conflicts with its own live grants, and records the moves and borrows justified by the call. Re-exporting a function preserves the obligations. Wrapping it in another function requires checking the wrapper against its own published contract. A matching core function type alone cannot justify a call involving a noncopyable resource. A raw or host implementation exposed to safe clients needs an explicit trusted boundary for any execution guarantees that the checker cannot establish. Such a boundary contributes no evidence to a pure proof.

For example, suppose one unit exports `deferWrite`, which borrows one byte exclusively and returns an unstarted reusable write action. Its checked result contract retains the input borrow. A second unit obtains the action and moves it into `next`. An attempt to overwrite the byte through the original owner now fails at the caller, even if the producer's source is unavailable. If `next` is released unused, with no other retained access, the caller regains access. If a write has started, the [pending-operation rules](#when-a-pending-operation-releases-a-borrow) also apply. Checking the producer from source and replaying its safe interface must give the same call-site judgments. The wire encoding and source notation for usage contracts remain open.

A safe caller also needs the provenance of an operation that reaches raw memory. For instance, a foreign function may accept a pointer and length and promise to stop using the bytes when it returns. A safe wrapper can borrow the indicated storage for the call if its trusted foreign contract gives that guarantee. If the foreign function retains the pointer, the wrapper must retain the grant for the longer lifetime. Giving the raw function a new lexical name, packing it into a dictionary, or importing it through another unit cannot shorten that lifetime. An ordinary address integer or a public record with matching fields supplies no grant. [Foreign bindings](ffi.md#logical-binding-description)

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

In the safe ownership layer, a deferred action that captures a mutable borrow carries the authority to write through that borrow. Its handle can move to a new binding, a record field, or a closure. After a move, only the destination can use the handle. Running the action borrows its handle exclusively for the duration of the run. When the run finishes, the holder can run it again. The captured borrow of the underlying bytes lasts as long as the action can use them, including between runs.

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

## Bounded-region reads

A layer above raw memory can expose a region with a known byte length. Its checked read can have type `Region -> Offset -> M (Result U8 BoundsError)`. For a 16-byte region, offsets 0 through 15 are in bounds. Reading offset 16 returns `Err OutOfBounds` without issuing a machine load. At offset 15, the operation issues a load and returns `Ok byte` if the load succeeds.

The check uses the length of the granted region, even if the backing memory extends beyond it. If an in-bounds load faults, the [raw operation’s target contract](#raw-memory-access) governs that fault. The bounds error reports only a failed range check. [Handling a recoverable error](errors.md#recoverable-errors)

### Checked ranges and disjoint subregions

For a grant of `L` bytes, a range with offset `o` and length `w` is within the grant exactly when `0 ≤ o ≤ L` and `0 ≤ w ≤ L − o` in mathematical integers. Check the offset before subtracting. The rule accepts a zero-length range at `L`. A load of positive width at that offset fails the check. In a 32-bit calculation, adding 4 to offset 4,294,967,294 wraps to 2. Such a four-byte range fails even in a grant of 4,294,967,295 bytes. The wrapped end is no evidence for bounds.

To split an exclusively borrowed byte range at `p`, check `0 ≤ p ≤ L`. On success, lend the half-open subranges `[0,p)` and `[p,L)` from the same storage. Offset zero in the second view denotes offset `p` in the parent. The parent cannot grant overlapping access while either child or its pending accesses are live. On failure, lend no children and leave the original grant usable. The split can be implemented by a library or by a host satisfying the same contract.

For a four-byte grant, split points 0 and 4 each give one empty child and one four-byte child. Splitting at 5 fails. An empty view owns access to no bytes and authorizes no dereference. Comparing offsets in different views first requires identifying the underlying storage and translating both ranges into it. In-bounds byte access alone establishes neither alignment nor the validity of a typed value.

## Storage identity and overlapping regions

A memory value identifies storage. Passing it to a function preserves that identity. Deriving a subregion changes the range of offsets in view and preserves the identity of each byte in that range.

Consider a 16-byte region `r` of ordinary RAM with byte 4 initially zero. Let `s` be a four-byte subregion starting at offset 4 of `r`. In a single thread, execute a store of `42` at offset 0 of `s`. End the mutable borrow, then take a shared borrow and perform a checked read at offset 4 of `r`. Constructing the store leaves the byte at zero. If both accesses succeed and there is no intervening write, the read must return `Ok 42`. Both offsets designate the same byte.

This outcome is required of a pure memory model and of compiled programs. A pure model can represent regions as views into one explicit memory state and pass the state produced by the store to the read.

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

The checked split above establishes disjointness for adjacent subregions. Lifetime syntax, other forms of disjointness evidence, the borrow-checking algorithm, and destruction remain [open design questions](open-questions.md).
