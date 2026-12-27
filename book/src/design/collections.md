# Collections

Sigmal provides finite sequences as library types. Choose the type by what the caller needs to do with its elements. The distinct standard collection types have nominal identities. Their constructors, element parameters, and length indices retain their ordinary source syntax. [Standard type identities](compile-units.md#identity-of-standard-structs-and-enums)

| Type | Contract |
| --- | --- |
| `List A` | An immutable inductive sequence. `Nil` is empty and `Cons` prepends an element to a tail of type `List A`. A function can recurse on that tail. |
| `Vec A n` | An immutable inductive sequence of exactly `n` elements. `Nil` has length zero and `Cons` increases the tail’s length by one. A function taking `Vec A 4` can rely on four elements. |
| `Buffer A` | An owned, growable sequence in contiguous storage. Its length counts initialized elements. Its capacity counts the elements the storage can hold. |
| `Slice A` | A shared, read-only borrow of a contiguous range of initialized elements, with a length in elements and constant-time indexing. |
| `SliceMut A` | An exclusive borrow of such a range that also permits writes. |

`List.Nil Nat` and `Vec.Nil Nat` give empty sequences at different types. In a match, the scrutinee's family determines which `Nil` the pattern selects. [Constructor lookup](core/matches.md#referring-to-constructors)

`ByteString` holds immutable bytes of any finite length. A function taking `ByteString` accepts both `b"A"` and `b"AB"`. A caller that needs the length in the type can [convert the string](#converting-a-byte-string-to-a-vector) to a `Vec U8 n` at the string’s length `n`. A `Slice U8` carries a borrow of storage, with the corresponding lifetime obligations. [Literal types](core/source-literals.md#literal-contents)

The inductive types support pattern matching and proof by induction. Their constructors specify the order of elements and leave the physical layout to the implementation. [Definition of `Vec` and its recursor](core/type-system.md#inductive-families-and-elimination)

## Converting a list to a vector

Use `List A` when the length can vary and `Vec A n` when the caller needs a particular length. In the reference compiler, `.std.core` supplies both types, `Option`, and a record named `list`. The [list definitions](../examples/list.sigmal) take element types in `$ { 0 }`.

```sigmal
{{#include ../examples/sequence-types.sigmal:7:10}}
{{#include ../examples/list.sigmal:2:7}}
```

For instance, `list.head Nat (List.Nil Nat)` returns `Option.None Nat`. A caller with a nonempty vector can instead [select the first element](#indexing-a-vector-with-a-bounded-natural) using its length.

`list.toVec A xs` has type `Vec A (list.length A xs)` even when the caller knows nothing about `xs`. The recursive helper `pack` computes the length and the vector together. In the `Cons` arm, `rest.n` is exactly the length that `Vec.Cons` requires for `rest.items`. The helper returns an anonymous record. A reader can [check the conversion proofs](running-compiler.md#converting-between-lists-and-vectors) using the public types alone.

```sigmal
{{#include ../examples/list.sigmal:10:23}}
```

The [round-trip proofs](../examples/list-proof.sigmal) show that both conversions preserve the elements in order. In `back`, the checker infers the [length of the intermediate vector](running-compiler.md#inferring-a-length-chosen-at-runtime) from the result type of `toVec`. The proof for a list applies `List.Cons A x` to both sides of the induction hypothesis for the tail.

```sigmal
{{#include ../examples/list-proof.sigmal:10:16}}
```

For a vector `xs : Vec A n`, converting to a list and back gives a vector whose length is `list.length A (list.fromVec A n xs)`. With `xs` still unknown, that expression need not reduce to `n`. The proof packages each vector with its length and proves equality of the two packages. It can then prepend the same element to both, with the right length on each side. [Running the proofs](running-compiler.md#converting-between-lists-and-vectors)

## Converting a byte string to a vector

In the reference compiler, `bytes.length s` counts the octets in `s : ByteString`. The result of `bytes.toVec s` has type `Vec U8 (bytes.length s)`, while `bytes.toList s` has type `List U8`. All three operations belong to `.std.core.bytes` and preserve octet order. A zero byte counts as one element, even at the start of the string.

```sigmal
{{#include ../examples/byte-packet.sigmal}}
```

The packet contains 0, 42 and 255. The index `second : Fin 3` selects 42. The annotation `Vec U8 3` checks because the string has exactly three octets. Removing one byte makes that annotation fail. The [compiler example](running-compiler.md#reading-a-byte-string-as-a-vector) also selects between two strings of different lengths at runtime.

The [standard declaration](../examples/sequence-types.sigmal) gives `ByteString` one field, `octets : List (Fin 256)`. The [conversion](../examples/byte-string.sigmal) first turns that list into a vector, then changes the element type while keeping the length. The helper `low` counts `Next` constructors using byte addition. Each closed position in `Fin 256` has at most 255 such constructors, so the result fits in `U8`. The [low-bit library](running-compiler.md#extracting-the-low-bits-of-an-integer) exposes this same function at bound 256 as `toU8`.

```sigmal
{{#include ../examples/byte-string.sigmal:4:16}}
```

The [proof](../examples/byte-string-proof.sigmal) checks the empty string and the one-byte string containing zero against their constructors. For an arbitrary octet `x` and tail `xs`, `toVec` gives `Vec.Cons` with the converted head and tail; `toList` gives the corresponding `List.Cons`. The entire operation is pure. Passing the bytes to a target that expects a [borrowed slice](ffi.md#exporting-a-checksum) still requires a storage grant.

## Searching a list by a symbol value

A caller can search a finite list for a key it receives at runtime. Each row has two fixed fields, `key : Sym` and `value : P key`, where the caller chooses the family `P`. Given a key `k`, the result has type `Option (P k)`. A constant family gives the usual association list with one value type for all keys. The [example](../examples/keyed-list.sigmal) takes `Sym`, `List` and `Option` from `.std.core` and defines the equality family it needs.

```sigmal
{{#include ../examples/keyed-list.sigmal}}
```

The comparison supplies evidence that the stored key equals the requested one. It can also decline to recognize a pair of keys by returning `None`. In the successful arm, `atKey` uses that evidence to turn `row.value : P row.key` into a value of `P k`. On a miss, the recursive call searches the tail. Every record projection in the function has a fixed field name. The caller can supply an unknown `k` and an unknown list. [Static record keys](core/index.md#generic-projection-keys) · [Comparison dictionaries with evidence](typeclasses.md#using-a-comparison-result-as-evidence)

For example, let text keys carry natural numbers and numeric keys carry Booleans. The first row holds the text key `count` with 17. The second holds the numeric key zero with `True`, and the third holds `count` again with 42. With an exact comparison, searching for `count` returns `Some 17`, the numeric key zero returns `Some True`, and the text key `item` returns `None`. This function takes the first recognized row. A comparison that recognizes only text keys also returns `None` for numeric zero, although the row exists. The fixture proves a sufficient condition for interpreting a miss. If the supplied test recognizes the requested key `k` when compared with itself, `None` rules out every occurrence of `k` in the list. The caller needs this guarantee only for the key it queries. [Checked table examples and absence proof](../examples/PacketLookup.agda)

## Indexing a vector with a bounded natural

`Fin n` contains exactly the positions in a sequence of length `n`, counted from zero. The following definition illustrates its nominal declaration at the defining site. `First k` represents zero at bound `S k`. If `i : Fin k` represents a position, `Next k i` represents the next position at bound `S k`. Neither constructor produces `Fin 0`.

```sigmal
{{#include ../examples/sequence-types.sigmal:3:6}}
```

A total lookup on a pure vector returns a function that accepts an index at that vector’s length. `At` names the motive of the outer match.

```sigmal
{{#include ../examples/vector-lookup.sigmal:14:21}}
```

The `Next` arm can discard its first field. Matching the constructor’s bound against `S k` gives `prev : Fin k`, which fits the tail. The recursive call uses the function already supplied for `tail`. In kernel conversion, selecting the first position reduces to `x` even when the tail is unknown. The empty-vector branch checks because its index has no possible constructor. These equations leave the vector’s layout and lookup cost to the implementation. [Vector and index recursors](core/indexed-elimination.md#looking-up-an-element-at-a-finite-index)

The [reference compiler](running-compiler.md#looking-up-a-vector-element) checks the two lookup equations and compiles a choice between two machine words. The compiler checks [the index type](../examples/sequence-types.sigmal) and [the lookup function](../examples/vector-lookup.sigmal) once per request that uses them. The proof and the caller both use `.std.core.Fin` and `.std.core.Vec`.

Consider a two-element table containing `17` and `42` in that order. Checking the natural number 2 against the bound fails. Deliberately taking the low bit of `2 : Int` instead supplies position zero and selects `17`. Taking the low bit of −1 supplies position one and selects `42`. The same `Fin 2` can select a position in any other two-element table. [Low-bit extraction](core/numbers.md#extracting-a-chosen-number-of-bits)

The example gives the core type of `lookup`. In the ownership layer, repeated calls can return the same copyable element by value. Returning an owned, noncopyable element requires a checked transfer. A shared lookup can instead return a loan tied to the owner. [Ownership at a compile-unit boundary](ownership.md#ownership-at-a-compile-unit-boundary)

For a slice of bytes, `Fin n` establishes a position when the slice has `n` initialized elements. Reading that byte also needs a live shared or exclusive grant, and the memory handler executes the read. Keeping the index after the slice’s loan ends preserves its numeric value. A later read needs a live grant for the storage it accesses. [Borrowed ranges](region-borrows.md#shared-and-mutable-byte-ranges)

### Checking an element index or a split point

A caller with `requested : Nat` can check it before indexing. In this example `checkIndex n requested` returns `Result (Fin n) BoundsError`. If `requested < n`, `Ok` carries the index whose numeric value is exactly `requested`. Otherwise it returns `Err`. The test works for an unknown input at execution time and for a closed input during pure evaluation.

```sigmal
{{#include ../examples/vector-read-word.sigmal:1:7}}
```

The [Sigmal definition](running-compiler.md#checking-a-position-before-lookup) recurses on the bound. Every branch returns a function of the requested position. Here `S` names `Nat.S`.

```sigmal
{{#include ../examples/vector-lookup.sigmal:23:38}}
```

The [Sigmal proofs](../examples/vector-lookup-proof.sigmal) count the `Next` constructors in a position to recover its numeric value. Induction on the position shows that checking this number returns the original position. A second induction, on the bound, shows that a request at or beyond the end gives `Err BoundsError.OutOfBounds`. [Check both proofs](running-compiler.md#checking-a-position-before-lookup)

For the two-element table above, requesting 1 returns `Ok 42`. Requesting 2 returns the bounds error. The error arm makes no call to `lookup`. A checked slice read tests its element bound before issuing a load. [Bounded-region reads](machine-and-memory.md#bounded-region-reads)

Splitting admits one more position than indexing. For `n` initialized elements there are `n + 1` places to cut, from before the first element through after the last. A checked cut can therefore take type `Fin (S n)`. A raw `c : Nat` is a valid cut exactly when `c ≤ n`. The pieces have lengths `c` and `n − c`. Spare capacity beyond `n` belongs to neither piece. At `n = 0`, zero is the sole cut and both pieces are empty. The same zero cannot index an element. [Checked position laws](../examples/VectorLookup.agda) [Splitting a view inside a buffer](buffers.md#splitting-a-view-inside-a-buffer)

An element has a cut on each side. For an index with numeric value `i`, choose cut `i` to put that element in the right piece or cut `S i` to put it in the left. At position one in the example table, both cuts are valid and only the second includes `42` in the left piece.

Suppose a slice length fits an unsigned eight-bit field and the slice contains 255 elements. Position 255 is a valid cut and gives lengths 255 and 0. It fails as an element index. Computing `S n` in that field would wrap the bound to zero. A target can check `c ≤ n` directly, even though the mathematical bound of `Fin 256` exceeds the largest eight-bit value. A request of 256 fails both checks before any narrowing could turn it into position zero.

## Buffers and slices

A buffer owns its initialized elements and can lend a slice of them. When it needs more capacity, it must <span id="reserving-space-without-losing-the-buffer"></span>[reserve space](buffers.md#reserving-space-without-losing-the-buffer) through an explicit allocator. An arena can <span id="allocating-aligned-slots-from-entry-memory"></span>[allocate slots from entry memory](buffers.md#allocating-aligned-slots-from-entry-memory). Advancing its cursor on each successful request keeps <span id="why-successive-allocations-cover-different-bytes"></span>[the live allocations disjoint](buffers.md#why-successive-allocations-cover-different-bytes).

For noncopyable elements, the buffer must track which slots it owns during <span id="initializing-a-buffer-of-owned-handles"></span>[initialization](buffers.md#initializing-a-buffer-of-owned-handles) and <span id="growing-a-buffer-that-owns-handles"></span>[growth](buffers.md#growing-a-buffer-that-owns-handles). A <span id="elements-with-zero-storage-stride"></span>[zero-stride element](buffers.md#elements-with-zero-storage-stride) can carry a cleanup obligation even when it occupies no payload bytes. [Buffers and slices](buffers.md)

## Ordered folds

A caller can traverse any of these sequences by supplying a dictionary with a `foldLeft` operation. Starting with the caller’s seed, it applies the supplied step once per element, from first to last, passing each result to the next step. An empty sequence returns the seed. For example, with collection type `C`, accumulator type `B`, and result constructor `M` in scope, a dictionary for bytes has this record type.

```sigmal
&{ foldLeft : (B -> U8 -> B) -> B -> C -> M B; }
```

For a pure list of bytes, `ops = &{ foldLeft = .std.core.list.foldLeft U8 B; };` supplies that operation when `M B` reduces to `B`. The [Sigmal proof](../examples/list-proof.sigmal) checks that folding the list gives the same result as folding its vector for every step and seed. Each induction step uses the seed after processing the current head.

The reference compiler can [export one pure `List U8` left fold](running-compiler.md#folding-a-pure-list-of-caller-bytes) over caller-owned bytes. The export contract fixes how the borrowed range supplies the logical list during that call.

It can also [export a forward `List U8 -> List U8` producer](running-compiler.md#writing-a-pure-byte-list-into-a-caller-buffer) into a caller-owned output range. The two-pass adapter preserves the ordinary list result without allocating list nodes.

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

When the dictionary returns a deferred computation, that computation carries the slice borrow and any owned seed until it transfers those obligations, is released unstarted, or finishes using them during execution. Pending reads keep the slice borrow live. Executing a fold that transfers a noncopyable seed to its result does not leave the seed available for another run. Any close still takes place through the explicit resource handler. [Closure transfer](owned-fields.md#returning-a-closure-that-borrows-an-owner) · [Borrows in deferred computations](region-borrows.md#borrows-in-deferred-computations)
