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

`ByteString` holds immutable bytes of any finite length. A function taking `ByteString` accepts both `b"A"` and `b"AB"`. A caller that needs the length in the type can explicitly obtain a `Vec U8 n` at the string’s length `n`. A `Slice U8` carries a borrow of storage, with the corresponding lifetime obligations. [Literal types](core/syntax.md#literal-contents)

The inductive types support pattern matching and proof by induction. Their constructors specify the order of elements and leave the physical layout to the implementation. [Definition of `Vec` and its recursor](core/type-system.md#inductive-families-and-elimination)

## Buffers and slices

A buffer can lend its initialized elements as a slice. Borrowing a slice or taking an in-bounds subslice copies no elements. A slice can also borrow suitably aligned, initialized storage supplied at entry, so freestanding code can use slices without an allocator. Shared borrows may overlap. A mutable borrow requires exclusive access to its range. [Memory at entry](machine-and-memory.md#memory-at-entry) · [Borrowed ranges](machine-and-memory.md#shared-and-mutable-byte-ranges)

Growing beyond capacity requires an explicit allocator and can fail. Safe code must keep the borrowed storage valid. In particular, it cannot reallocate a buffer while a slice of it is live. A deferred traversal holds its borrow while it or any pending read can still access the elements. Converting a list to a buffer is an explicit traversal that may allocate. [Deferred borrows](machine-and-memory.md#borrows-in-deferred-computations) · [Recoverable errors](errors.md#recoverable-errors)

### Reserving space without losing the buffer

A safe fallible reserve operation takes an explicit allocator, a buffer with initialized length `n`, and a requested additional capacity `k` in elements. On success its capacity is at least `n + k`, its length is still `n`, and its initialized elements have the same values in the same order. While reallocation is possible, no overlapping slice or pending access may use the old allocation. On a range, layout, or allocation error, the caller retains the original allocation, length, capacity, and initialized elements.

Compute the requested element count and storage extent without machine wraparound before making a request. If the allocator cannot represent the layout, return an error. For a four-byte element, an allocation of 1,073,741,824 elements needs 4,294,967,296 bytes. An allocator with a 32-bit byte count cannot supply that request. Passing it a wrapped count of zero would violate the reserve contract. These outcomes allow a caller to retry, choose another allocator, or release the original buffer. A capacity growth factor remains an implementation choice.

## Ordered folds

A caller can traverse any of these sequences by supplying a dictionary with a `foldLeft` operation. Starting with the caller’s seed, it applies the supplied step once per element, from first to last, passing each result to the next step. An empty sequence returns the seed. For example, with collection type `C`, accumulator type `B`, and result constructor `M` in scope, a dictionary for bytes has this record type.

```sigmal
&{ foldLeft : (B -> U8 -> B) -> B -> C -> M B; }
```

The caller writes `ops.foldLeft step seed xs`. A pure list or length-indexed vector dictionary folds over the constructors with the identity result constructor, so `M B` reduces to `B`. For the [vector implementation](core/type-system.md#a-recursive-call-with-a-changing-accumulator), the dictionary applies the function computed from the vector to the caller's seed. For a slice of live memory, it produces a computation of type `M B` that reads elements in increasing index order when executed. A buffer can use that dictionary by lending a slice. The byte example passes each byte by value. A borrowed traversal of noncopyable elements must respect their ownership and supply borrowed access to the step. [Explicit dictionaries](typeclasses.md) · [Effect interpretation](effects.md#interpretation)

The implementations obey the same result law. Suppose a valid shared slice holds the elements of a list in the same order, those elements stay stable during the fold, and each read succeeds. Executing the slice fold with the same pure step and seed must yield the list fold’s result. A proof can use a memory model satisfying those premises. For an order-sensitive checksum, start at zero and at each step multiply the accumulator by 256 and add the byte, modulo 2³². Bytes `01 02` in hexadecimal give `258` in either collection. Reversing the bytes gives `513`.
