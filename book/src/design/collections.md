# Collections

Sigmal provides finite sequences as library types. Choose the type by what the caller needs to do with its elements.

| Type | Contract |
| --- | --- |
| `List A` | An immutable inductive sequence. `Nil` is empty and `Cons` prepends an element to a tail of type `List A`. A function can recurse on that tail. |
| `Vec A n` | An immutable inductive sequence of exactly `n` elements. `Nil` has length zero and `Cons` increases the tail’s length by one. A function taking `Vec A 4` can rely on four elements. |
| `Buffer A` | An owned, growable sequence in contiguous storage. Its length counts initialized elements. Its capacity counts the elements the storage can hold. |
| `Slice A` | A shared, read-only borrow of a contiguous range of initialized elements, with a length in elements and constant-time indexing. |
| `SliceMut A` | An exclusive borrow of such a range that also permits writes. |

`List.Nil Nat` and `Vec.Nil Nat` give empty sequences at different types. In a match, the scrutinee's family determines which `Nil` the pattern selects. [Constructor lookup](core/syntax.md#referring-to-constructors)

`ByteString` holds immutable bytes of any finite length. A function taking `ByteString` accepts both `b"A"` and `b"AB"`. A caller that needs the length in the type can explicitly obtain a `Vec U8 n` at the string’s length `n`. A `Slice U8` carries a borrow of storage, with the corresponding lifetime obligations. [Literal types](core/source-literals.md#literal-contents)

The inductive types support pattern matching and proof by induction. Their constructors specify the order of elements and leave the physical layout to the implementation. [Definition of `Vec` and its recursor](core/type-system.md#inductive-families-and-elimination)

## Indexing a vector with a bounded natural

`Fin n` contains exactly the positions in a sequence of length `n`, counted from zero. The following definition illustrates its constructors. `First k` represents zero at bound `S k`. If `i : Fin k` represents a position, `Next k i` represents the next position at bound `S k`. Neither constructor produces `Fin 0`.

```sigmal
Fin = \ (n : Nat) -> $ { 0 } = #{
    First : \ (k : Nat) -> Fin (S k);
    Next : \ (k : Nat) -> Fin k -> Fin (S k);
};
```

A total lookup on a pure vector returns a function that accepts an index at that vector’s length. `At` names the motive of the outer match.

```sigmal
At = \ (A : $ { 0 }) (n : Nat) (_ : Vec A n) -> $ { 0 } = Fin n -> A;
lookup = \ (A : $ { 0 }) (n : Nat) (xs : Vec A n) -> Fin n -> A = ^ xs : (At A) {
    Nil => \ (i : Fin 0) -> A = ^ i {};
    Cons(k, x, tail) => \ (i : Fin (S k)) -> A = ^ i {
        First(j) => x;
        Next(j, prev) => lookup A k tail prev;
    };
};
```

In `Next`, the constructor’s bound `S j` matches `S k`, so `prev` fits the tail. The recursive call uses the function already supplied for `tail`. In kernel conversion, selecting the first position reduces to `x` even when the tail is unknown. The empty-vector branch checks because its index has no possible constructor. These equations leave the vector’s layout and lookup cost to the implementation. [Vector and index recursors](core/indexed-elimination.md#looking-up-an-element-at-a-finite-index)

Consider a two-element table containing `17` and `42` in that order. Checking the natural number 2 against the bound fails. Deliberately taking the low bit of `2 : Int` instead supplies position zero and selects `17`. Taking the low bit of −1 supplies position one and selects `42`. The same `Fin 2` can select a position in any other two-element table. [Low-bit extraction](core/numbers.md#extracting-a-chosen-number-of-bits)

The example gives the core type of `lookup`. In the ownership layer, repeated calls can return the same copyable element by value. Returning an owned, noncopyable element requires a checked transfer. A shared lookup can instead return a loan tied to the owner. [Ownership at a compile-unit boundary](ownership.md#ownership-at-a-compile-unit-boundary)

For a slice of bytes, `Fin n` establishes a position when the slice has `n` initialized elements. Reading that byte also needs a live shared or exclusive grant, and the memory handler executes the read. Keeping the index after the slice’s loan ends preserves its numeric value. A later read needs a live grant for the storage it accesses. [Borrowed ranges](region-borrows.md#shared-and-mutable-byte-ranges)

### Checking an element index or a split point

A caller with `requested : Nat` can check it before indexing. In this example `checkIndex n requested` returns `Result (Fin n) BoundsError`. If `requested < n`, `Ok` carries the index whose numeric value is exactly `requested`. Otherwise it returns `Err`. The test works for an unknown input at execution time and for a closed input during pure evaluation.

```sigmal
readAt = \ (n : Nat) (xs : Vec Nat n) (requested : Nat) -> Result Nat BoundsError =
    ^ (checkIndex n requested) {
        Ok(i) => Result.Ok Nat BoundsError (lookup Nat n xs i);
        Err(e) => Result.Err Nat BoundsError e;
    };
```

For the two-element table above, requesting 1 returns `Ok 42`. Requesting 2 returns the bounds error. The error arm makes no call to `lookup`. A checked slice read tests its element bound before issuing a load. [Bounded-region reads](machine-and-memory.md#bounded-region-reads)

Splitting admits one more position than indexing. For `n` initialized elements there are `n + 1` places to cut, from before the first element through after the last. A checked cut can therefore take type `Fin (S n)`. A raw `c : Nat` is a valid cut exactly when `c ≤ n`. The pieces have lengths `c` and `n − c`. Spare capacity beyond `n` belongs to neither piece. At `n = 0`, zero is the sole cut and both pieces are empty. The same zero cannot index an element. [Checked position laws](../examples/VectorLookup.agda)

An element has a cut on each side. For an index with numeric value `i`, choose cut `i` to put that element in the right piece or cut `S i` to put it in the left. At position one in the example table, both cuts are valid and only the second includes `42` in the left piece.

Suppose a slice length fits an unsigned eight-bit field and the slice contains 255 elements. Position 255 is a valid cut and gives lengths 255 and 0. It fails as an element index. Computing `S n` in that field would wrap the bound to zero. A target can check `c ≤ n` directly, even though the mathematical bound of `Fin 256` exceeds the largest eight-bit value. A request of 256 fails both checks before any narrowing could turn it into position zero.

## Buffers and slices

A buffer can lend its initialized elements as a slice. Borrowing a slice or taking an in-bounds subslice copies no elements. A slice can also borrow suitably aligned, initialized storage supplied at entry, so freestanding code can use slices without an allocator. Shared borrows may overlap. A mutable borrow requires exclusive access to its range. [Memory at entry](machine-and-memory.md#memory-at-entry) · [Borrowed ranges](region-borrows.md#shared-and-mutable-byte-ranges)

Growing beyond capacity requires an explicit allocator and can fail. Safe code must keep the borrowed storage valid. In particular, it cannot reallocate a buffer while a slice of it is live. A deferred traversal holds its borrow while it or any pending read can still access the elements. Converting a list to a buffer is an explicit traversal that may allocate. [Deferred borrows](region-borrows.md#borrows-in-deferred-computations) · [Recoverable errors](errors.md#recoverable-errors)

### Reserving space without losing the buffer

A safe fallible reserve operation takes an explicit allocator, a buffer with initialized length `n`, and a requested additional capacity `k` in elements. On success its capacity is at least `n + k`, its length is still `n`, and its initialized elements have the same values in the same order. While reallocation is possible, no overlapping slice or pending access may use the old allocation. On a range, layout, or allocation error, the caller retains the original allocation, length, capacity, and initialized elements.

Compute the requested element count and storage extent without machine wraparound before making a request. If the allocator cannot represent the layout, return an error. For a four-byte element, an allocation of 1,073,741,824 elements needs 4,294,967,296 bytes. An allocator with a 32-bit byte count cannot supply that request. Passing it a wrapped count of zero would violate the reserve contract. These outcomes allow a caller to retry, choose another allocator, or release the original buffer. A capacity growth factor remains an implementation choice.

A queued [foreign callback](ffi.md#unregistering-a-queued-callback) can retain the address of an element between calls. Even on a single thread, growing the buffer by moving that element would invalidate the saved address. The foreign interface must first release the loan, or the library must keep the context in storage whose address the growth preserves.

### Allocating aligned slots from entry memory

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

#### Why successive allocations cover different bytes

Computing a placement is pure. For the entry grant above, compute the placement of one slot twice at cursor 1. Both results describe `[4, 8)`. Each contains byte 4. Copying that description gives the caller no additional authority over the bytes.

The arena handler owns the remaining suffix. Model one execution by threading its cursor and keeping the grant’s upper limit fixed. An unsuccessful request leaves the cursor where it was. A successful request returns a range `[start, end)` with `cursor ≤ start < end ≤ limit` and advances the cursor to `end`. Executing two one-slot requests under this contract produces `[4, 8)` and `[8, 12)`, even though both requests specify the same count and layout. A handler that accepts a saved placement must establish that it still applies to the current grant. Testing only its upper endpoint at the second call would let it return the first slot again. [Ownership of an exclusive action](region-borrows.md#moving-and-running-a-borrowed-action)

The [Agda model](../examples/ArenaGrants.agda) computes the first aligned start by Euclidean division on exact naturals. It proves that a later aligned start cannot make the same extent fit when the first one fails. The stride is a positive multiple of the alignment. Every slot consequently starts aligned, and each in-bounds element index designates a whole slot inside the allocation.

For any finite sequence of requests against one live grant, the proof shows that every successful range lies within the grant and that no two successes share a byte. Once a range has been issued, every later successful start is at least its end. The Rust fixture above separately checks the finite-width arithmetic and the exclusive slices used to implement that transition. Empty requests, zero-stride elements, and reuse after release have their own contracts. [Zero-stride elements](#elements-with-zero-storage-stride) · [Storage reuse](machine-and-memory.md#reuse-of-released-storage)

### Initializing a buffer of owned handles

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

### Growing a buffer that owns handles

A buffer owns handles 17 and 42 in that order. It has two initialized elements and capacity four. Each handle can move to another slot and carries exactly one obligation to close it. Neither another element nor a foreign service retains a pointer into this buffer. The handler has exclusive access throughout the request, including allocation and release. Moving a handle and releasing empty storage both succeed. The handler closes remaining elements in reverse order when the buffer itself is released.

| Additional elements requested at length two | What the handler observes |
| --- | --- |
| Two | The two spare slots suffice. Return the original buffer without requesting storage. |
| A count whose sum with two exceeds the count representation | Return a range error before requesting storage. The caller still owns both handles in their original slots. |
| Three, allocator declines | Request space for at least five elements. Return the allocation error and the original buffer. Neither handle closes. |
| Three, retry supplies eight vacant slots | Move 17 and 42 to slots zero and one of the new grant. Release the empty four-slot grant. Return length two and capacity eight. |

The replacement grant is disjoint from the original one. After moving the first `i` handles, the new slots `[0, i)` own those handles and the old slots `[i, n)` still own the rest. Each transfer leaves its old slot vacant. The old spare slots beyond `n` also remain vacant. Only the transfer operation can see this intermediate state. Tracking ownership by slot counts each obligation separately, even for a handle representation that can occur more than once. Once `i = n`, the handler can release the old storage. This releases a storage grant without running element cleanup on its former contents. [Storage lifetime](machine-and-memory.md#reuse-of-released-storage)

Returning the new buffer leaves both close obligations outstanding. Releasing it through this handler closes 42, closes 17, and releases the eight-slot grant. The [buffer fixture](../examples/initialized-prefix.rs) checks the failed request, the successful retry, both storage releases, and the close order. It repeats the request with two separately issued tokens bearing the same number and observes two closes. An address retained by a [foreign callback](ffi.md#unregistering-a-queued-callback) would prevent this relocation while its loan is live.

### Elements with zero storage stride

Suppose a target stores the sole `Unit` value in zero bytes and assigns an array of those values a stride of zero bytes. A slice of three initialized elements then occupies zero payload bytes. A fold that adds one to its seed for each element returns three from seed zero. Index two is in bounds and index three is out of bounds, even when their calculated byte offsets are identical.

Check split points in elements. Splitting this slice at one gives lengths one and two. The endpoints zero and three are also valid. Splitting at four fails and leaves the original slice usable. A safe interface that grants exclusive access to particular elements must track which indices it lent. A live shared slice of all three elements prevents the owner from removing any of them for the duration of the loan. Testing byte-range overlap would miss this conflict because every byte range is empty. [Checked byte ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions)

Suppose a library issues noncopyable permits that occupy zero bytes. Each permit owes one return to the same issuer. The buffer owns three permits. Once its loans end, move one permit out and release the buffer through the resource handler. The issuer receives two returns. Releasing the moved permit supplies the third. Borrowing a permit for inspection leaves its return obligation with the owner. [Scope-exit cleanup](ownership.md#scope-exit-cleanup)

A profile may bound the element count independently of the byte count. For example, an interface with an eight-bit count cannot reserve one additional slot at length 255, even at zero stride. The range error preserves the buffer. A particular target or foreign interface still specifies its alignment, pointer representation, and allocator requirements.

## Ordered folds

A caller can traverse any of these sequences by supplying a dictionary with a `foldLeft` operation. Starting with the caller’s seed, it applies the supplied step once per element, from first to last, passing each result to the next step. An empty sequence returns the seed. For example, with collection type `C`, accumulator type `B`, and result constructor `M` in scope, a dictionary for bytes has this record type.

```sigmal
&{ foldLeft : (B -> U8 -> B) -> B -> C -> M B; }
```

The caller writes `ops.foldLeft step seed xs`. A pure list or length-indexed vector dictionary folds over the constructors with the identity result constructor, so `M B` reduces to `B`. For the [vector implementation](core/type-system.md#a-recursive-call-with-a-changing-accumulator), the dictionary applies the function computed from the vector to the caller's seed. For a slice of live memory, it produces a computation of type `M B` that reads elements in increasing index order when executed. A buffer can use that dictionary by lending a slice. The byte example passes each byte by value. A borrowed traversal of noncopyable elements must respect their ownership and supply borrowed access to the step. [Explicit dictionaries](typeclasses.md) · [Effect interpretation](effects.md#interpretation)


### When a slice fold gives the list result

Take a slice with a live grant, a starting element index `i` in its backing storage, and length `n`. Suppose its reader, in successive states, returns exactly the elements of a pure list of length `n`. Folding with the same pure step and seed then gives the list’s result. An immutable vector containing those elements gives the same result by recursion on its constructors. For example, start at zero and use `256 × accumulator + byte` modulo 2³². The hexadecimal bytes `01 02` give 258. Reversing them gives 513.

The [checked fold model](../examples/OrderedFolds.agda) proves the result for any step and seed. Its synchronous reader takes an index and a state and returns an updated state with either an element or an error. On success, the trace contains one request at each index from `i` through `i + n − 1`, in order, and preserves the reader’s final state. At length zero the trace is empty and the result is the original seed. A handler whose reads have observable effects can inspect this trace. For ordinary RAM, the [memory contract](machine-and-memory.md#what-a-ram-optimization-must-preserve) determines which accesses an optimizer can combine.

For example, the fixture reader supplies bytes 17 and 42 at indices four and five and counts every request. Folding two elements from index four with seed zero and step `256 × accumulator + byte` returns 4394 after two requests. This reader reports a recoverable error at index six. Ask the same dictionary to fold eight elements from index four and it returns that error with the counter at three. Its error policy stops on the first failed read. A successful prefix agrees with the list up to that point, and the dictionary requests no later element.

### Reading once into an immutable vector

A reader that can supply `n` copyable elements can offer a computation that returns a `Vec A n` on success. Here each copied value remains usable after the reader’s borrow ends. Check the target index range and read in increasing order from the starting index. Each successful read supplies one element. A failed read stops the traversal and returns its error to the caller. The error can leave the reader in a different state even though no vector was returned. For `n = 0`, the computation returns `Vec.Nil A` in the initial state.

For a pure, total fold step, collecting once and then folding the resulting vector agrees with folding the live reader directly from the same initial state. On success both produce the same accumulator, request the same indices in order, and leave the same reader state. On failure both stop at the same index with the same error and final state. The [Agda fixture](../examples/OrderedFolds.agda) proves these statements using the direct fold above for comparison. Its synchronous reader is a function of the index and state. For a device with external inputs, compare traversals supplied with the same observations. The model gives the collector space for the vector and the pure step has no observable cleanup. A target rewrite must also preserve any allocator requests, resource failures, and cleanup of the seed, intermediate accumulator, or partial collection.

For example, take a device reader whose next two calls return 0 and 1, and whose following calls return 2 and 3. Starting from zero, the byte fold `256 × accumulator + byte` gives 1 for the first vector. Folding that vector again still gives 1 and issues no device requests. Running a second collection from the reader’s new state gives a vector whose fold returns 515. The equality for one traversal cannot justify merging or repeating device reads. A snapshot of owned handles would also need authority to copy or transfer each handle. A shared element loan alone cannot supply that authority. [Consuming reads](machine-and-memory.md#machine-operations) · [Borrowing an element](#lending-an-element-to-a-fold-step)

### Lending an element to a fold step

Suppose a buffer owns two noncopyable handles. Each stores an immutable byte tag and carries a close obligation. A shared slice lets a fold inspect the tags in order. For an accumulator of type `B`, the step can have ordinary type `B -> Handle -> B`. Its checked usage contract passes the accumulator to the step and lends the current handle for that invocation. The traversal holds a shared borrow of the backing storage while it can still access the elements. The buffer retains ownership of both handles. [Checking a callback’s permissions](ownership.md#a-callback-with-the-right-type-and-the-wrong-permissions)

The caller fixes the accumulator type once for the fold. The usage judgment tracks each loan’s source, even when two values have the same core type. The callback runs synchronously, can be called once per element, and may be released unused for an empty slice. On return, nothing it wrote or retained may still use this invocation’s loan, including its result, a suspended continuation, or a cell reachable from the accumulator. An independent, longer-lived borrow supplied with the seed can pass through unchanged. A library that deliberately returns views into the slice needs a contract tying those views to the original storage.

| Call | Expected outcome |
| --- | --- |
| Fold tags 17 and 42 from zero, using `256 × accumulator + tag` at each step | Return 4394. Both handles remain available to their owner. |
| Fold an empty slice from an owned seed | Return the seed with its ownership intact. Never call the step. |
| Put the current handle into an accumulating list of owned handles | Reject the callback. Consuming the handle requires a grant that the shared element loan cannot supply. |
| Return a closure in the accumulator that will inspect the current handle later using this loan | Reject the escape even when the callback only reads the handle. |

When the dictionary returns a deferred computation, that computation carries the slice borrow and any owned seed until it transfers those obligations, is released unstarted, or finishes using them during execution. Pending reads keep the slice borrow live. Executing a fold that transfers a noncopyable seed to its result does not leave the seed available for another run. Any close still takes place through the explicit resource handler. [Closure transfer](ownership.md#returning-a-closure-that-borrows-an-owner) · [Borrows in deferred computations](region-borrows.md#borrows-in-deferred-computations)
