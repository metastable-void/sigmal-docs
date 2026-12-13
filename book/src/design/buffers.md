# Buffers and slices

A buffer can lend its initialized elements as a slice. Borrowing a slice or taking an in-bounds subslice copies no elements. A slice can also borrow suitably aligned, initialized storage supplied at entry, so freestanding code can use slices without an allocator. Shared borrows may overlap. A mutable borrow requires exclusive access to its range. [Memory at entry](machine-and-memory.md#memory-at-entry) · [Borrowed ranges](region-borrows.md#shared-and-mutable-byte-ranges)

Growing beyond capacity requires an explicit allocator and can fail. Safe code must keep the borrowed storage valid. In particular, it cannot reallocate a buffer while a slice of it is live. A deferred traversal holds its borrow while it or any pending read can still access the elements. Converting a list to a buffer is an explicit traversal that may allocate. [Deferred borrows](region-borrows.md#borrows-in-deferred-computations) · [Recoverable errors](errors.md#recoverable-errors)

## Reserving space without losing the buffer

A safe fallible reserve operation takes an explicit allocator, a buffer with initialized length `n`, and a requested additional capacity `k` in elements. On success its capacity is at least `n + k`, its length is still `n`, and its initialized elements have the same values in the same order. While reallocation is possible, no overlapping slice or pending access may use the old allocation. On a range, layout, or allocation error, the caller retains the original allocation, length, capacity, and initialized elements.

Compute the requested element count and storage extent without machine wraparound before making a request. If the allocator cannot represent the layout, return an error. For a four-byte element, an allocation of 1,073,741,824 elements needs 4,294,967,296 bytes. An allocator with a 32-bit byte count cannot supply that request. Passing it a wrapped count of zero would violate the reserve contract. These outcomes allow a caller to retry, choose another allocator, or release the original buffer. A capacity growth factor remains an implementation choice.

A queued [foreign callback](ffi.md#unregistering-a-queued-callback) can retain the address of an element between calls. Even on a single thread, growing the buffer by moving that element would invalidate the saved address. The foreign interface must first release the loan, or the library must keep the context in storage whose address the growth preserves.

### Which allocator gets the storage back?

For a buffer that owns ordinary RAM, a positive-size allocation request gives an explicit allocator a byte extent and an alignment. On success the buffer receives an exclusive grant covering the requested extent at that alignment, together with the authority to release it. If the provider offers extra space, only whole slots within the grant count toward capacity. An unrepresentable layout fails before the allocator runs. The allocator can also refuse a valid request.

An ordinary library record can supply the allocator operations. The grant determines how to return its storage. Two pools can implement the same allocator record and accept the same layouts, yet each can take back only its own blocks. The allocator contract may also authorize a common release operation. The buffer keeps whatever context that operation needs until it returns the grant. An arena can accept the return and reclaim the bytes later. The logical return consumes the grant once. Constructing its effect description leaves the grant’s storage live. [Running a description](effects.md) · [Storage reuse](machine-and-memory.md#reuse-of-released-storage)

Suppose a buffer owns four slots from pool A and its caller supplies pool B for growth. If the existing slots suffice, reserve keeps A’s grant. If B declines a request, B can go out of scope and the caller can still use or release the original buffer through A. If B supplies replacement storage, the handler moves the initialized elements, returns the old grant through A, and gives the caller a buffer whose storage returns through B. In this example, moving an element and returning vacant storage both succeed once the loans have ended. A provider that can fail during return must specify who still owns the storage after that failure. [Growing a buffer that owns handles](#growing-a-buffer-that-owns-handles)

A separately checked result must account for any allocator context it borrows. If a successful reserve can depend on either A or B and the interface hides which, the caller must keep both possible contexts available for release. Returning that buffer from a scope that owns B would lose the release operation on the path that grew the buffer. An operation that promises to move the elements into B must deliver that result even when A has spare capacity. Its successful result can then name just B as the source of the allocator borrow. [Safe interface contracts](ownership.md#what-a-safe-interface-must-preserve)

## Appending bytes supplied by a reader

Suppose a `Buffer U8` has length `n` and capacity `c`. To append up to `m` bytes without reallocating, lend the reader exclusive write access to the spare range `[n, n + m)`, with `m ≤ c − n`. This adapter keeps the entire offer on loan until one terminal reply. The reader may initialize those slots. An ordinary `SliceMut U8` also permits reading its elements, so giving one to a reader requires initialized storage. A raw adapter that accepts spare storage must confine its writes to the offered range and respect its lifetime.

To advance the length to `n + k`, the adapter needs three facts about this request. The reported count fits the **offer**, the first `k` slots contain the corresponding input bytes, and those writes are visible to the caller with no further access through the loan. A [bounded count](collections.md#checking-an-element-index-or-a-split-point) of type `Fin (S m)` proves the first fact. The reader’s checked or trusted completion contract supplies the others. For example, writing only the second of three offered bytes and reporting one would leave the first byte unjustified. Filling both slots on a previous request would still supply no value for the current read.

A counted completion returns the loan once and appends exactly the certified prefix. The old `n` bytes keep their values. A failure that supplies no reliable prefix can return the buffer at length `n` once the writer has stopped. An interface that reports progress alongside an error can commit its certified count and return the error as well. Neither policy can restore input already consumed by the reader. These rules concern a byte buffer. Initializing arbitrary elements also requires valid representations and ownership of any resources they contain. [Building a buffer of handles](#initializing-a-buffer-of-owned-handles)

A pending device operation retains its loan, including after a cancellation request. Keep the allocation live at the granted address. A completion must identify the outstanding request whose range it returns. A late or duplicate notification cannot advance the length of a later append. If cancellation confirms quiescence but gives no prefix count, the caller may reuse the spare range with its old initialized length. Constructing the effect description performs no read. [Pending operations](region-borrows.md#when-a-pending-operation-releases-a-borrow) · [Pipe and device examples](operating-systems.md#reading-into-spare-buffer-capacity)

The [Agda fixture](../examples/AppendCompletion.agda) models the offer as a vector of `m` slots. A slot records whether **this request** supplied a byte there. The model accepts a count `k` exactly when the first `k` slots hold bytes, proves that `k ≤ m`, and returns those bytes in order. The slot facts describe execution. A real adapter obtains them from its handler’s contract. The fixture also checks two completions after cancellation was requested. A report for one initialized byte commits it. A stop without a count releases the loan at the old length. A duplicate completion has no effect, and a notification for the old request cannot satisfy a new one with a different ticket.

## Allocating aligned slots from entry memory

A freestanding program can build a small allocator over an exclusive grant of ordinary RAM. Consider an arena that hands out consecutive slots from its remaining bytes. The target layout in this example stores three payload bytes at a four-byte-aligned address. The allocator reserves four bytes per slot, including padding after the last element. A fresh buffer built on a two-slot grant has capacity two and initialized length zero. Initializing the first value leaves the second slot vacant.

Suppose the backing block starts at a 16-byte-aligned address, and the entry grant covers offsets `[1, 12)` in that block. The first aligned slot starts at offset 4. Requests below each start with the original grant unless described as a retry.

| Request | Result |
| --- | --- |
| Two slots | Skip offsets 1 through 3. Grant `[4, 12)`, containing slots `[4, 8)` and `[8, 12)`. No bytes remain in the arena. |
| Three slots | Fail. Only eight aligned bytes are available. Retrying with two slots succeeds at offset 4. |
| Two slots with the grant shortened to `[1, 11)` | Fail. The second payload would fit at offsets 8 through 10, but its full slot would extend to 12. |
| One slot twice | The grants begin at offsets 4 and 8. The caller can still use the first grant after receiving the second. |

For a positive count and stride, compute the padding to the first aligned address from the actual start of the remaining region. Check that the padding fits, then compare the requested count with `floor((remaining bytes − padding) / stride)`. This avoids overflowing a machine-sized byte extent. A checked multiplication followed by the same byte-range test gives the same result when the remaining length fits that size. On failure the allocator must still own the original suffix. On success it advances past the granted slots, including their padding. The granted slots include their trailing bytes, which carry no element value. The backing owner keeps the skipped prefix out of use for the arena’s lifetime. [Checked byte ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions) · [Zero-stride elements](#elements-with-zero-storage-stride)

The [Rust fixture](../examples/aligned-slots.rs) carves exclusive slices of uninitialized byte storage from a caller-supplied block. It checks every subrange of a 16-byte block for five payload sizes, five alignments, and counts from one through five. It also rejects a count whose four-byte extent would wrap to zero. The same `no_std` allocator compiled to objects for bare wasm32 and freestanding x86-64. A bare Wasm caller retried after both failures, wrote 17 and 42 to the two grants, and read both values back. Run the hosted tests with `rustc --edition=2024 --test aligned-slots.rs -o check-slots` and `./check-slots`. [Rust allocation layouts](https://doc.rust-lang.org/core/alloc/struct.Layout.html#method.pad_to_align) · [Pointer alignment offsets](https://doc.rust-lang.org/core/primitive.pointer.html#method.align_offset)

### Why successive allocations cover different bytes

Computing a placement is pure. For the entry grant above, compute the placement of one slot twice at cursor 1. Both results describe `[4, 8)`. Each contains byte 4. Copying that description gives the caller no additional authority over the bytes.

The arena handler owns the remaining suffix. Model one execution by threading its cursor and keeping the grant’s upper limit fixed. An unsuccessful request leaves the cursor where it was. A successful request returns a range `[start, end)` with `cursor ≤ start < end ≤ limit` and advances the cursor to `end`. Executing two one-slot requests under this contract produces `[4, 8)` and `[8, 12)`, even though both requests specify the same count and layout. A handler that accepts a saved placement must establish that it still applies to the current grant. Testing only its upper endpoint at the second call would let it return the first slot again. [Ownership of an exclusive action](region-borrows.md#moving-and-running-a-borrowed-action)

The [Agda model](../examples/ArenaGrants.agda) computes the first aligned start by Euclidean division on exact naturals. It proves that a later aligned start cannot make the same extent fit when the first one fails. The stride is a positive multiple of the alignment. Every slot consequently starts aligned, and each in-bounds element index designates a whole slot inside the allocation.

For any finite sequence of requests against one live grant, the proof shows that every successful range lies within the grant and that no two successes share a byte. Once a range has been issued, every later successful start is at least its end. The Rust fixture above separately checks the finite-width arithmetic and the exclusive slices used to implement that transition. Empty requests, zero-stride elements, and reuse after release have their own contracts. [Zero-stride elements](#elements-with-zero-storage-stride) · [Storage reuse](machine-and-memory.md#reuse-of-released-storage)

## Initializing a buffer of owned handles

Consider a builder that starts empty and requests space for at least four handles from an explicit allocator. Its initializer acquires one noncopyable handle per index, in increasing order. A successful acquisition transfers one handle to the builder. A failed acquisition leaves no handle outstanding for that call and returns an error independent of the buffer. The initializer has no access to the buffer itself. This fixture runs synchronously. Its resource handler closes handles in reverse acquisition order, then releases the original storage grant. Close and release both succeed. [Cleanup order and failure](ownership.md#cleanup-order-and-failure)

After `i` successful insertions the buffer has initialized length `i` and owns precisely those `i` handles. For each of the four insertions, `i < 4 ≤ capacity`, so the builder can move the new handle into slot `i` and advance the length without another allocation. A slice may expose only the initialized prefix. Running element cleanup on a vacant slot is invalid, even if its bytes look like a live handle.

| Outcome | Observations when the handler runs |
| --- | --- |
| Allocation fails | Return the allocation error. The initializer has never run and the builder holds no storage grant. |
| Acquisition at index zero fails | Release the empty allocation and return the acquisition error. There is no close. |
| Indices zero and one yield handles 17 and 42, then index two fails | Close 42, close 17, release storage, and return the error from index two. Index three is never requested. |
| All four acquisitions succeed | Return the buffer at length four with all four close obligations. When the caller releases it through this handler, close its elements in reverse order, then release storage. |

On rollback, moving the last element out reduces the initialized length and transfers its close obligation to the handler. The handler consumes that obligation once. Releasing the bare storage while a live element remains, closing a moved handle twice, or exposing a third element after only two successful insertions violates the safe interface. A buffer received from a caller can already own elements. The error rule here concerns the fresh allocation made by this builder.

The [Rust fixture](../examples/initialized-prefix.rs) starts the builder with four caller-supplied slots and records the requests made by its handler. It checks allocation failure, failure at each acquisition, and success. On success it checks the trace before the caller releases the buffer and again afterward. An empty slot in the model carries a tag. Raw storage can contain uninitialized bytes until the builder writes the element. Run the fixture from a copy with `rustc --edition=2024 initialized-prefix.rs -o check-prefix` and `./check-prefix`.

## Growing a buffer that owns handles

A buffer owns handles 17 and 42 in that order. It has two initialized elements and capacity four. Each handle can move to another slot and carries exactly one obligation to close it. Neither another element nor a foreign service retains a pointer into this buffer. The handler has exclusive access throughout the request, including allocation and release. Moving a handle and releasing empty storage both succeed. The handler closes remaining elements in reverse order when the buffer itself is released.

| Additional elements requested at length two | What the handler observes |
| --- | --- |
| Two | The two spare slots suffice. Return the original buffer without requesting storage. |
| A count whose sum with two exceeds the count representation | Return a range error before requesting storage. The caller still owns both handles in their original slots. |
| Three, allocator declines | Request space for at least five elements. Return the allocation error and the original buffer. Neither handle closes. |
| Three, retry supplies eight vacant slots | Move 17 and 42 to slots zero and one of the new grant. Release the empty four-slot grant. Return length two and capacity eight. |

The replacement grant is disjoint from the original one. After moving the first `i` handles, the new slots `[0, i)` own those handles and the old slots `[i, n)` still own the rest. Each transfer leaves its old slot vacant. The old spare slots beyond `n` also remain vacant. Only the transfer operation can see this intermediate state. Tracking ownership by slot counts each obligation separately, even for a handle representation that can occur more than once. Once `i = n`, the handler can release the old storage. This releases a storage grant without running element cleanup on its former contents. [Storage lifetime](machine-and-memory.md#reuse-of-released-storage)

Returning the new buffer leaves both close obligations outstanding. Releasing it through this handler closes 42, closes 17, and releases the eight-slot grant. In the [buffer fixture](../examples/initialized-prefix.rs), A supplies the four slots. B initially has its only block on loan. Once that block comes back, B supplies the eight slots on retry. After the buffer is released, each pool lends its original block again at its original address. The fixture checks both release destinations and repeats the move with two handles bearing the same number, each of which still owes a close. An address retained by a [foreign callback](ffi.md#unregistering-a-queued-callback) would prevent this relocation while its loan is live.

## Lending two slices of a buffer

Suppose a caller has exclusive access to a buffer with three initialized elements and capacity four. It can lend elements zero and two as separate mutable slices. The fourth slot is still vacant. Writing there requires [access to spare storage](#appending-bytes-supplied-by-a-reader).

Use the [same range proof](region-borrows.md#passing-a-proof-for-two-exclusive-loans) in element indices. The lending operation specifies whether its offsets count bytes or elements. Translate both views to the buffer’s element origin. Each range must fit in the initialized part the caller can lend, and the two ranges must share no element.

Suppose the layout gives each slot a stride of `d` bytes and the grant covers every whole slot, including any padding after the last element. The element range `[i,j)` then spans `[d·i,d·j)` bytes from the buffer origin. Disjoint element ranges give disjoint byte ranges. This calculation grants no permission to read padding. The implementation must still check that the address arithmetic fits the target.

For a positive stride, a byte check can establish the element bounds and disjointness when all three ranges represent whole slots. With four-byte slots, checking `[0,4)` and `[8,12)` against `[0,12)` establishes that the first and third elements fit separately. Checking against the full allocation `[0,16)` would also admit the uninitialized fourth slot. The [Agda proof](../examples/ArenaGrants.agda) uses the first byte of a shared element to show why a positive stride suffices. It assumes the same layout and origin for both views.

### Splitting a view inside a buffer

Take an exclusive view of elements `[5,8)`. A [cut](collections.md#checking-an-element-index-or-a-split-point) counts elements from the start of the view. Cut 1 gives `[5,6)` and `[6,8)`. Cut 0 leaves an empty piece at 5, and cut 3 leaves one at 8. Cut 4 fails even if the buffer has room for another element. The caller keeps the original view on failure.

For a view `[a,a+n)`, check the requested cut `c ≤ n` before adding the offset. The left piece must be `[a,a+c)` and the right piece `[a+c,a+n)`. Checking containment and disjointness alone would admit a gap. Even checking that every element belongs to exactly one piece would allow the two pieces to be exchanged.

The [Agda fixture](../examples/ArenaGrants.agda) checks both outcomes for an arbitrary request in `SlotRanges.Cuts`. The proof `exact` fixes the boundary at `a+c` and `tooFar` rules out success past the end. For each valid cut, `At.fits` proves containment and disjointness and `At.covers` accounts for every parent element. If a caller splits one piece again, [`narrowPair`](../examples/ByteRanges.agda) shows that each smaller piece stays disjoint from the untouched one.

At stride `d`, the pieces meet at byte offset `d·(a+c) = d·a + d·c`. Both byte ranges stay within the parent’s extent, even at zero stride. The proof uses natural numbers and assumes a live grant. The implementation still has to preserve the loan on failure and check that the target can represent the offsets it computes.

## Elements with zero storage stride

Suppose a target stores the sole `Unit` value in zero bytes and assigns an array of those values a stride of zero bytes. A slice of three initialized elements then occupies zero payload bytes. A fold that adds one to its seed for each element returns three from seed zero. Index two is in bounds and index three is out of bounds, even when their calculated byte offsets are identical.

Check split points in elements. Splitting this slice at one gives lengths one and two. The endpoints zero and three are also valid. Splitting at four fails and leaves the original slice usable. A safe interface that grants exclusive access to particular elements must track which indices it lent. A live shared slice of all three elements prevents the owner from removing any of them for the duration of the loan. At zero stride, `[0,3)`, `[1,2)`, and `[3,4)` all map to `[0,0)` in bytes. Checking only bytes misses both the overlap with `[1,2)` and the out-of-bounds slot at `[3,4)`. [Checked byte ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions)

Suppose a library issues noncopyable permits that occupy zero bytes. Each permit owes one return to the same issuer. The buffer owns three permits. Once its loans end, move one permit out and release the buffer through the resource handler. The issuer receives two returns. Releasing the moved permit supplies the third. Borrowing a permit for inspection leaves its return obligation with the owner. [Scope-exit cleanup](ownership.md#scope-exit-cleanup)

A profile may bound the element count independently of the byte count. For example, an interface with an eight-bit count cannot reserve one additional slot at length 255, even at zero stride. The range error preserves the buffer. A particular target or foreign interface still specifies its alignment, pointer representation, and allocator requirements.
