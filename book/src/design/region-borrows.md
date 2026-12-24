# Borrowed regions and deferred operations

A region grant identifies the storage, the bytes it covers, and the accesses it permits. A safe function can lend part of the region or return an action that retains the loan. A pending device write can keep the loan live after the caller drops its last handle. [Memory at entry](machine-and-memory.md#memory-at-entry) · [Ownership at a compile-unit boundary](ownership.md#ownership-at-a-compile-unit-boundary)

## Shared and mutable byte ranges

In the safe ownership layer, a borrow of ordinary RAM covers a range of bytes in the underlying storage. Shared borrows permit reads and may overlap. A mutable borrow permits writes and requires exclusive access to its range for its lifetime. For two independently usable loans on live storage, their byte-access permissions are compatible if both are shared or if the safe layer can establish that their ranges are disjoint. The same rule applies when different views name the same storage.

Suppose a reusable deferred read holds a shared borrow of just byte 4 in a 16-byte region. The following cases assume that borrow is still live.

| Additional borrow | Safe-layer outcome |
| --- | --- |
| A shared borrow of byte 4 | Allowed. Both borrows permit reads. |
| A mutable borrow of byte 4 | Rejected. Scheduling the write after the read does not end a borrow that the read can use again. |
| A mutable borrow of byte 5 | Allowed. The two one-byte ranges are disjoint. |

If the read borrows the whole region and only accesses byte 4, its borrow also covers byte 5. In that case the write to byte 5 must wait until the shared borrow ends. The borrow ends once no usable copy, continuation, or pending access can use it.

For a [C bit-field setter](ffi-layout.md#borrowing-a-c-record-with-unsigned-bit-fields), the loan covers the storage group the handler reads and updates. Two field names in that group can designate disjoint bits while their handlers require the same bytes. The existing range check then rejects a second independent loan when either is mutable. An ordinary neighboring member in a separate C memory location can remain usable when its bytes lie outside that loan.

### Deciding whether two ranges share a byte

Start with two live views of the same allocation. Translate their starts and ends to byte offsets from the same origin. For example, offset 4 in a view based at 3 and offset 2 in a view based at 5 both designate byte 7. An equal numeric address from a later allocation has a different lifetime. [Storage identity](machine-and-memory.md#storage-identity-and-overlapping-regions) · [Reuse of released storage](machine-and-memory.md#reuse-of-released-storage)

For half-open ranges `[a,b)` and `[c,d)`, take `k = max(a,c)`. If `k < b` and `k < d`, byte `k` belongs to both ranges. Otherwise they share no byte. The offset of any common byte must be at least `k` and less than both ends. The test uses mathematical offsets. A target implementation must [check its address arithmetic](machine-and-memory.md#checked-ranges-and-disjoint-subregions).

| First loan | Second loan | Byte in common |
| --- | --- | --- |
| `[1,4)` | `[4,6)` | None. Byte 4 is outside the first loan. |
| `[1,5)` | `[4,6)` | Byte 4. Independent access conflicts if either loan is mutable. |
| `[0,8)` | `[4,4)` | None. The second loan contains no byte, even though 4 lies inside the first. |

For a byte `k` to lie in `[i,i)`, it would have to satisfy `i ≤ k < i`. This is impossible for any `i`. Given the two containment proofs, `emptyLeft` and `emptyRight` in the [Agda fixture](../examples/ByteRanges.agda) construct a [`FitsPair` proof](#passing-a-proof-for-two-exclusive-loans) with the empty range on either side.

For concrete ranges the fixture returns either a byte with both membership proofs or a proof that no such byte exists. It also checks that children of byte-disjoint parents share no byte when their endpoints stay within their respective parents. A generic caller can supply evidence of disjointness or use a checked split. While disjointness remains unproved, the caller cannot take a second loan that requires it. A write while a returned shared view is live must be disjoint from [each possible source of that view](ownership.md#checking-the-actual-sources-at-a-call). A [returned position](ownership.md#returning-a-position-and-borrowing-it-later) can instead identify a byte to borrow later under the caller’s current grant.

The [compiler example](running-compiler.md#borrowing-disjoint-bytes-of-a-vector) uses the same test on the logical byte positions of a standard `Vec U8 n`. After checking `start ≤ n`, the checker tests `count ≤ n − start` in `Nat`. To test membership it checks `start ≤ k` and `k − start < count`. This works even when the offsets exceed a machine word. These positions specify which elements the caller can use. They make no promise about the vector’s physical layout.

### Passing a proof for two exclusive loans

A library can lend two byte ranges from one live exclusive RAM grant even when a gap separates them. Express the numerical obligations as an ordinary record. Here `Range` gives a start and a length in `Nat`. Its exclusive end is their exact sum. `Within a p` proves both endpoints of `a` fit in `p`, and `Common a b` carries a byte offset with evidence of membership in both ranges. Measure all three ranges from one origin where distinct offsets designate distinct storage bytes. If two views map to the same byte, translate them to that common coordinate before comparing offsets.

```sigmal
FitsPair = \ (p : Range) (a : Range) (b : Range) -> $ { 0 } = &{
    leftFits : Within a p;
    rightFits : Within b p;
    apart : Common a b -> Empty;
};
Plan = \ (p : Range) -> $ { 0 } = &{
    left : Range;
    right : Range;
    proof : FitsPair p left right;
};
```

A unit can return a value of `Plan p`. Suppose a client has that value at `.requested` and a live exclusive grant `g` covering `p`. An ordinary library call can take the two ranges and their evidence.

```sigmal
q = .requested;
lendPair g q.left q.right q.proof
```

The caller checks the proof at the actual ranges and checks the loans against its current permissions. The operation lends each range from `g`. While a child or its pending work can access those bytes, the parent must remain live and prevent conflicting accesses. The caller may use a disjoint part of the parent if the published contract permits it. A later allocation with the same bounds can reuse the arithmetic proof. Lending its bytes requires its own live grant. A child of the old allocation has no access to the new one. [Safe interfaces across compile units](ownership.md#ownership-at-a-compile-unit-boundary)

For a parent covering `[2,10)`, the pair `[2,4)` and `[7,8)` fits. The pair `[4,4)` and `[3,6)` fits too. Moving the empty range to `[11,11)` loses its containment proof. For views based at 3 and 5, asking for one byte at local offsets 4 and 2 asks for byte 7 twice. Evidence about the two untranslated offsets cannot discharge that call. With a shared base, [a local disjointness proof suffices](ownership.md#checking-symbolic-byte-offsets). If the caller holds only a view, both endpoints of any reborrow must also fit within that view.

A caller with unknown offsets can derive the proof for two smaller ranges from an existing plan. Compose each child's containment with its parent's containment. Any byte common to the children would then belong to both of the original ranges, contradicting the original `apart` field. A caller that learns its offsets at runtime can instead decide containment and overlap before lending either range. A failed test leaves the grant available under its prior permissions. The [Agda fixture](../examples/ByteRanges.agda) checks both ways of supplying the record and the boundary cases above.

## Reborrowing a range

A reborrow derives access from an existing borrow. Its range must fit within the parent's grant, and its access cannot exceed the parent's. A shared borrow can lend shared access. An exclusive borrow can lend shared or exclusive access, subject to the same conflict checks as any other borrow. The parent cannot end while the child or any pending access through it still needs the storage.

An unnamed exclusive view can transfer its grant into one child. The temporary has no holder to use afterward; the child keeps the original storage source and any earlier named parent obligations. A named reborrow leaves its parent in place and suspends conflicting access until the child ends.

The [compiler example](running-compiler.md#borrowing-a-handle-exclusively) reborrows a whole handle through a partial application. A separate [packet reader](running-compiler.md#returning-a-smaller-byte-range) shows how a caller can reuse disjoint bytes after a call returns a smaller view. The [tag and tail reader](running-compiler.md#reborrowing-bytes-through-a-view) lends two parts of one exclusive vector view. It reads a byte between them through the parent.

For example, an exclusive borrow covering bytes `[0,4)` can lend shared access to `[1,3)`. While the child is live, a write to byte 2 through the parent conflicts with that shared access. A write to byte 3 can proceed when the interface can establish its disjoint one-byte range. A child requesting `[2,5)` fails the range check. After the shared child and all its pending accesses end, the owner of the parent can again borrow byte 2 exclusively. Moving the child into a closure or returning it across a compile-unit boundary preserves its range and lifetime.

A child cannot be longer than its parent. The [proof of `lengthFits`](../examples/ByteRanges.agda) removes one byte from the end of each range until the child is empty. If the parent ran out first, the child’s first byte would have to fit inside an empty range. This argument works with both offsets unknown.

A length check alone cannot establish containment. Check both endpoints even for an empty child. For a parent covering `[0,8)`, the empty child `[8,8)` fits and `[9,9)` fails. A test that merely checked whether every child byte belongs to the parent would accept both. Byte disjointness also leaves any lifetime or cleanup obligation on the loan in force. A buffer can use [the same containment and overlap proofs in element indices](buffers.md#lending-two-slices-of-a-buffer). Tracking those indices remains necessary at [zero stride](buffers.md#elements-with-zero-storage-stride).

The [caller test](ownership.md#borrowing-through-two-named-views) checks every parent interval in an eight-byte allocation. For each parent it tries child intervals with local endpoints from 0 through 9, under both shared and exclusive access. It compares each decision with the child’s position in the original allocation. For every accepted pair it also checks one-byte writes through the allocation and through the parent.

A loan can cover more bytes than its holder returns. For a [view from either input](ownership.md#lending-bytes-from-a-view-with-either-source), first establish the child’s bounds within the actual view. The [translation proof](../examples/ViewOffsets.agda) adds the view’s base to the local offset, preserves the allocation and source, and shows that taking two slices in succession gives the same location as adding the two offsets. A write disjoint from both potential sources remains disjoint from the child.

## Borrows in deferred computations

A deferred computation that borrows a region carries that borrow for as long as it can still access the region. This includes access by a continuation or by another usable copy of the description. A function may return the computation if the caller can keep the borrow valid through its use.

Suppose a function borrows a nonempty buffer and returns a computation that reads its first byte.

| Sequence | Safe-layer outcome |
| --- | --- |
| Keep the borrow valid, execute the read, discard the description, then release the buffer. | Accepted. The buffer is live when the read executes. |
| Construct the read, release the buffer, then execute the read. | Rejected. Offset zero was in bounds at construction, but the borrow would outlive its storage. |

If the description is reusable, executing it once leaves the borrow in force while another execution is possible. Discarding an unexecuted description can end its borrow once no copy or pending operation can use it.

## When a pending operation releases a borrow

| Execution state | Consequence of discarding the user-visible handle |
| --- | --- |
| Constructed, never started | The description can release its capture if no other usable handle or continuation retains it. No device request occurred. |
| Started, still pending | The executor must keep the storage grant live for the device. Dropping the user's reference cannot make the bytes available for conflicting use. |
| Cancellation requested | The same restriction lasts until the executor knows that further access is impossible. Requesting cancellation alone supplies no such evidence. |
| Completed, or cancellation confirmed with no further access | The pending use releases its grant. Any reusable handle still capable of starting another access continues to hold its own borrow. |

For instance, if the last user-visible handle to a pending write disappears, an implementation can transfer the grant to a pending-operation table. It can also use another ownership representation with the same lifetime. Reusing the bytes while the device can still write is invalid in either representation. A target on which cancellation cannot be confirmed must keep the grant live until completion or until its execution contract otherwise establishes quiescence.

A pending read can also outlive the binding that supplied its offset. A [proof about the next iteration’s offsets](ownership.md#when-a-byte-offset-leaves-scope) may say nothing about the byte still in use.

For an [append into spare storage](buffers.md#appending-bytes-supplied-by-a-reader), cancellation can end the loan only when the writer has stopped. The completion must also establish which bytes the caller can publish.

## Moving and running a borrowed action

In the safe ownership layer, a deferred action that captures a mutable borrow carries the authority to write through that borrow. Its handle can move to a new binding, a record field, or a closure. After a move, only the destination can use the handle. Running the action borrows its handle exclusively for the duration of the run. When the run finishes, the holder can run it again. The captured borrow of the underlying bytes lasts as long as the action can use them, including between runs. A containing record can transfer just the [independently owned field captured by a closure](owned-fields.md#capturing-one-owned-field-in-a-closure).

Suppose `bump` adds one to a borrowed byte of ordinary RAM, initially zero. Assume each write succeeds and no other code writes that byte.

| Sequence | Safe-layer outcome |
| --- | --- |
| Run `bump` to completion twice in succession. | Accepted. The byte holds `2` after the second run. |
| Move `bump` to `next`, then run `bump`. | Rejected. The handle now belongs to `next`. |
| Start a run, then start another while the first write is pending. | Rejected. The first run still holds the exclusive borrow of the handle. |

A generic function that constructs `&{ left = x; right = x; }` needs a copyable argument. The safe layer rejects `bump` as that argument, even inside a record or a closure. An action that captures only a shared read borrow and otherwise copyable values can be copied. Its copies keep the shared borrow live until none can use it and all pending accesses have ended.

### Two reads into the same byte

A caller lends one buffer byte exclusively to a reusable read action. Starting a read borrows the action itself exclusively. These [two loans](ownership.md#writing-and-publishing-a-usage-contract) end at different times.

| Loan | Held by | Ends when |
| --- | --- | --- |
| Buffer byte | Reusable action | The holder releases the action (`Release`). |
| Action | Current request | The device finishes or confirms cancellation (`Completion`). |

The [Rust caller model](../examples/usage-contracts.rs) takes the two contracts as inputs and uses the [queue of bytes](machine-and-memory.md#machine-operations) as its device. Building the action `read` leaves both bytes in the queue. The first request takes `17`. While the request is pending, the caller cannot start another read or move `read`, even if it drops the request ticket.

After the first write completes, the caller moves `read` to `next`. The old binding is unusable. The byte is still on loan to `next`, so the caller cannot release the buffer. The second request through `next` writes `42` and leaves the queue empty. Releasing `next` after completion frees the byte for the caller.

The model checks calls against supplied contracts. Checking the producer’s body and importing its contract from a separately compiled unit remain compiler tests.
