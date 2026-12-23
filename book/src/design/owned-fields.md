# Owned fields and closure capture

Moving a field changes which parts of the record its owner can still use. A closure can take ownership of an individual field or borrow it for a later call. Both operations use the [same usage judgment](ownership.md#one-typing-judgment-with-usage-information) as a move between local bindings.

## Moving one field of a record

A safe client can move a noncopyable field out of an owned record when the field has independent ownership and cleanup. Track the move at the projected field. The old field and any use that needs the complete record become unavailable. A disjoint sibling stays available under its own contract. A borrow of the field still needs its grant to remain live, so the checker rejects a move that would invalidate the borrow.

For example, suppose `p` owns two independent handles. The following body returns both handles to the caller. Each destination takes over exactly one close obligation.

```sigmal
first = p.left;
&{ left = first; right = p.right; }
```

After the first line, moving `p.left` again or passing `p` to a function that consumes the pair fails. Moving `p.right` into the result succeeds. If the body instead returns only `first`, the scope still owns the right handle. Its explicit handler closes that handle on normal exit. A borrowed or copied field follows the corresponding use rule. Merely projecting a field's type during checking consumes no handle.

Apply the same check to nested projections after keys resolve. Moving `p.inner.left` prevents a whole-value use of either `p.inner` or `p`. A sibling field can still be moved if it owns an independent grant. Two field names alone establish neither different backing storage nor permission to split a loan. Across a branch join, an unconditional move is available only if it is valid on every incoming path. For example, if one arm moves `p.left` and the other leaves it alone, code after the match can use independent `p.right` on either path. Normal cleanup must account for who owns the left handle on each path.

A [fallible call](running-compiler.md#recovering-a-field-after-failure) can take `p.inner.left` and leave it with the caller on failure. Until the caller matches the result, that field counts as moved. The failure arm restores the field at the original binding and resolved sequence of keys. The caller can use `p.inner` as a whole again if all its fields are available. The same check applies to `p` and each enclosing record. A move from another field still stands.

The same rules apply when a [nominal record is destructured](core/syntax.md#destructuring-nominal-values). In `^ p { Wrap(r) => r.left; }`, moving `r.left` needs the same grant as moving `p.left`. If cleanup needs the intact pair, the arm needs a checked split. Returning `r` whole also has to transfer the whole-record obligation to a result whose contract carries it. Matching the public constructor or spelling out its core family grants no new authority. In the [compiler example](running-compiler.md#destructuring-an-owned-pair), `Wrap(row) = p;` makes `row.left` another way to reach `p.left`. Even after `p.left` moves, `Wrap(row) = p;` still gives access to `row.right`. The alias alone restores neither `row.left` nor the whole `row`. A selective binding such as `&{ left; } = p;` moves the handle into `left` immediately.

A record can have a cleanup operation that expects both handles, or an invariant that a caller could break by moving one alone. Its published safe contract must identify that whole-record obligation. A consuming projection or wildcard expansion cannot bypass it. To offer a split, provide a checked operation that takes the intact owner, discharges or transfers its obligations, and returns the resulting owners with their own contracts. The consumer needs no knowledge of the record's storage layout. [Borrowed ranges](region-borrows.md#shared-and-mutable-byte-ranges)

### Borrowing in a record initializer

Suppose `h` owns a handle, `tag` borrows it for one call and returns a copyable tag, and `pass` takes and returns ownership. This block returns the handle.

```sigmal
{
    r = &{ mark = tag h; owner = pass h; };
    r.owner
}
```

Check each initializer at its written position. The borrow for `mark` ends before `owner` takes the handle. Exchanging the fields gives `&{ owner = pass h; mark = tag h; }`. Both literals have the same core type, and substituting their local definitions gives the same term at each key. The second literal fails the usage check at `tag h`, even when the caller projects only `owner`. To inspect the handle after moving it, write `&{ owner = pass h; mark = tag owner; }`. The later initializer can borrow from the field that now owns it.

The Rust compiler records the grant of each initializer under its resolved key. A projection, a renamed binding and a wildcard binding all use that same grant. Moving a field in a later initializer would leave the finished record without that field, so the checker rejects `&{ owner = pass h; other = owner; }`.

For an example with two exclusive loans from the same vector, see [Moving a byte view out of a record](running-compiler.md#moving-a-byte-view-out-of-a-record). The caller can reuse the bytes of a released field while another field still holds the rest. [Borrowing through a field](running-compiler.md#borrowing-directly-from-a-field) keeps it in place until the child loan ends. If only one arm releases a field, the continuation loses access to that field on every path. This rule applies to views whose only obligation is to end the loan. A branch that moves an owner must still [account for it](ownership.md#moving-one-field-of-a-record).

The fixture checks the two field projections by key and runs the ownership check on the typed local definitions in written order. Sorting fields for type comparison or eliminating an unused projection during optimization must preserve that usage judgment. [Record initializer fixture](../examples/RecordInitializers.agda) · [Field initializer scope](core/syntax.md#scope-of-record-initializers)

### When a stored field is indexed by a moved handle

A device can return an owner together with a stamp that describes the handle it issued. Suppose `Packet` has fields `handle : H` and `stamp : Stamp handle`. The handle owns one grant and can move independently. The stamp is a stored, copyable value of fixed layout. Reading it requires neither a loan of the handle nor a call to the device. With these contracts, a client that owns `q : Packet` can return the following packet.

```sigmal
{
    moved = q.handle;
    saved : Stamp moved = q.stamp;
    &{ handle = moved; stamp = saved; }
}
```

The first binding transfers the grant to `moved`. The second reads the sibling field. Its declared type is `Stamp q.handle`. While comparing that type with `Stamp moved`, the kernel unfolds the local binding. This comparison issues no read through the old handle. The result takes the grant from `moved` and carries the stamp at the required index. If a different stamp representation needs to inspect the handle at runtime, its accessor must account for that access. [Dependent field projections](core/kernel-records.md#a-projection-with-a-dependent-result)

Two small edits fail for different reasons. Writing `handle = q.handle` in the result still typechecks, but would move the same grant a second time. Returning the whole `q` immediately after the first binding would also require its missing field. Now keep the original result and change the first line to `moved = pass q.handle;`. Suppose `pass : H -> H` is opaque to the client and its safe interface transfers the same grant to its result. With an abstract `Stamp`, the checker cannot convert `Stamp q.handle` to `Stamp (pass q.handle)`. A transparent identity implementation makes the conversion succeed. The client can [transport a stamp](ownership.md#transporting-a-fact-about-a-grant) along a suitable checked equality. A producer that already has a stamp for the returned value can supply it in an input with fields `handle : H` and `stamp : Stamp (pass handle)`. This input has a different field type from the original packet. [Equality and transport](core/indexed-elimination.md#equality-and-empty-elimination)

For a concrete example, let a handle contain a grant and a Boolean mark. Reissuing it keeps the grant and clears the mark. A stamp can certify that the mark is set. An owner who held this stamp before reissue cannot turn it into a certificate for the cleared mark. The old stamp also grants no right to use the old owner binding. Conversely, an operation that sets the mark can supply the new stamp even when the input handle was unmarked. Repacking then returns the marked handle with a valid stamp.

The [Agda fixture](../examples/IndexedTransfer.agda) replays the client with a typed accessor for each projection and a constructor function for the result. Its usage check follows the resulting typing derivation. It checks the successful transfers, the two uses of the spent owner, and the failed index conversion. It proves the counterexample for an operation that clears the mark and constructs an input for the one that sets it. It assumes the accessor and constructor contracts for this single grant. It leaves whole moves of intact packets outside the modeled fragment. General field layout and the validity of a provider's safe contract still require their own checks. [Safe interfaces](ownership.md#what-a-safe-interface-must-preserve)

### Selecting the same field twice

Suppose `q` is the packet above, with a copyable stamp and an independently owned handle. The same selection works on a branded packet with those field contracts. This block returns a stamp of type `Stamp q.handle`.

```sigmal
alias = .std.core.TextSym "stamp";
{
    &{ stamp = alias; @{ alias } = b; } = q;
    alias
}
```

Both selectors resolve before either destination name enters scope. Inside `@{ alias }`, `alias` denotes the outer symbol. After the binding it denotes the first copy of `q.stamp`, and `b` holds the second. The outer scope still owns `q.handle`.

Now change `"stamp"` to `"handle"` and `stamp = alias` to `handle = alias`. The first projection transfers the handle to the local `alias`. The second would move the same grant again, so the block fails the usage check even though it returns only the first local. Selecting the handle once and returning it succeeds.

The [Agda fixture](../examples/IndexedTransfer.agda) takes resolved keys and destination names for the two selections. It rejects a missing field or duplicate destination, emits the local bindings in written order, and checks them with the ordinary type and usage rules. The two copies check at the dependent stamp type. The double move passes ordinary typing and fails usage checking. In the pure core, substituting both local definitions reduces the result to the first projection. A checker that inspected only that result would accept the double move. [Selective binding expansion](core/syntax.md#destructuring-bindings)

### Cleanup after destructuring

Suppose a scope owns a nominal record `p` with independently owned fields `left` and `right`. Its handler can close either handle. The body `{ &{ ... } = p; left }` transfers the left handle to the result. The wildcard also binds `right`. On normal exit the handler closes the right handle once, even though the body never mentions that name. The expanded field projections owe the same cleanup. If the record's contract requires closing the intact pair, this body fails the ownership check. A caller can use the pair's checked split if its interface supplies one.

A selective binding can leave a sibling in an enclosing scope. Suppose the outer scope owns `p` and the inner block returns the selected handle.

```sigmal
first = { &{ left = h; } = p; h };
&{ left = first; right = p.right; }
```

The inner block takes only `p.left`. No close is due when it returns. The outer result takes both handles.

Now suppose `passPair` takes ownership of the whole pair and returns it unchanged.

```sigmal
first = { &{ left = h; } = passPair p; h };
first
```

The call’s result belongs to the inner block. With a synchronous, infallible close and no outstanding loans, its handler keeps the right handle live until the block produces `h`, closes the right handle once, then delivers `first`. Using `p.right` afterward would fail because the call consumed `p`. The core may unfold `passPair` to the identity when comparing types. The usage check retains the transfer at the call and the original field location in the direct selection. [Selective binding expansion](core/syntax.md#destructuring-bindings)

The [Rust fixture](../examples/selected-owner.rs) gives both noncopyable handles the same close recorder and checks its trace inside the block, just after exit, and after the caller releases the result. In the call case, projecting straight from an unnamed Rust temporary closes the sibling at the end of the statement. The fixture keeps the call result in a block local so cleanup occurs at the specified exit. Run `rustc --edition=2024 --test selected-owner.rs -o check-selected` and `./check-selected` from a copy of the fixture.

#### Selecting a field without naming it

A bare `_` target emits no projection. Suppose the outer scope owns `p` and an inner block names neither field.

```sigmal
_ = { &{ left = _; } = p; };
passPair p
```

The inner block checks that `p` has a `left` field and moves nothing. No close is due when it returns, and the outer scope can still pass the intact pair to `passPair`. Changing the key to `middle` fails because the field is absent. With `passPair p` on the right-hand side, the temporary owns both handles, and the handler closes both when the block exits. A constructor pattern differs. `Two(h, _)` consumes the matched value, so its unnamed field still owes a close.

The Rust fixture checks both cases with the pattern `Pair { left: _, .. }`. After the block that selects from `p`, the close trace is empty and `pass_pair(p)` still compiles. After the block that selects from the call result, the trace holds both closes.

The same accounting applies inside a constructor arm. For example, let an owned nominal family have constructors `One` and `Two` carrying one and two independent handles. In a computation with the same close handler, the match can return the first handle on either path.

```sigmal
^ batch {
    One(h) => h;
    Two(h, _spare) => h;
}
```

On `One(a)` the result owns `a` and the handler has nothing to close. On `Two(a, b)` the result owns `a` and the handler closes `b` once on exit. The leading underscore in `_spare` suppresses the unused-name warning. Writing `Two(h, _)` leaves the second handle unnamed. This consuming match still owes the same close for `b`. The kernel can type the match in isolation. The safe checker rejects the arm if the enclosing computation cannot discharge that obligation.

The [compiler example](running-compiler.md#moving-handles-through-an-enum) uses two constructors that both carry two handles. Each arm transfers both owners to the result. The prototype rejects a spare owner until it can check the handler that will close it.

A returned borrow must also survive cleanup. If `h` instead borrows storage kept alive by `_spare`, returning `h` while closing `_spare` fails the ownership check. An interface can return both together when its contract keeps the owner live for the borrow. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) · [Nominal patterns](core/syntax.md#destructuring-nominal-values)

## Capturing one owned field in a closure

When a lambda uses an outer binding, check which part of that binding the elaborated body needs at runtime. A reference to a public field uses the same resolved projection as an ordinary [partial move](#moving-one-field-of-a-record). If the field can be owned independently and the body only needs that field, capture the field. This applies to nominal records too. The generated wrapper projection adds no use of the entire owner. A reference that occurs only in a type can remain available to the kernel without capturing a runtime handle.

Apply the existing usage judgment at two points. At formation, move or lend each required grant from the enclosing state `Ω` to the closure environment under its checked capture contract. A moved grant carries its cleanup obligation. A loan still constrains its source. To establish the invocation contract, the producer checks the body with those captures and the permissions promised for its arguments. At application the caller checks that contract against its state. For every returning path, account for what the result or pending work holds and which captures remain usable. A promise of repeated calls requires the permissions for the next call to be available again under the contract’s stated completion conditions. A [caller passing the closure as a callback](ownership.md#permission-to-invoke-a-callback) must grant enough access to invoke the closure itself.

Suppose `p` owns two independent handles of type `Handle`. Each must be closed once through the enclosing resource handler unless it moves to another owner. This block returns a closure and the right handle.

```sigmal
{
    takeLeft = \ (_unused : Unit) -> Handle = p.left;
    &{ later = takeLeft; now = p.right; }
}
```

| Point in the program | Who owns the handles? |
| --- | --- |
| The closure is formed | Its environment takes `p.left`. The original scope still owns `p.right`. Moving `p.left` again or using the whole `p` fails. |
| The block returns | The result owns both the closure in `later` and the independent handle in `now`. The producer has transferred both cleanup obligations. |
| A caller applies `later` to `unit` | The call moves the captured handle to its result. Calling that same closure a second time would need the handle it has already returned. |
| A caller instead leaves scope with the uncalled closure | Its environment still owns the left handle. Normal scope exit arranges one close through the caller’s handler. Any right handle still owned follows its own cleanup contract. |

The closure has ordinary type `Unit -> Handle`. Its usage contract records what it captures and what a call does with those captures. Moving an owner *into* a closure does not by itself limit the closure to one call. For example, a closure that lends its captured handle to an inspection operation can run again once the loan ends, provided the checked operation returns the authority needed for another call. Copying such a closure still requires permission to duplicate its captures. A result or pending request that retains an exclusive loan prevents a conflicting reentrant call. If only one arm calls `later`, a second unconditional call after the join fails. The arm that still owns the uncalled closure keeps its cleanup obligation. [Borrowed actions](region-borrows.md#moving-and-running-a-borrowed-action)

Collect captures across the whole body, including solved arguments and nested closures. If a use requires an intact `p`, capture the whole binding with sufficient authority if available and check the projected uses through it. Reject that capture if `p` was already partially moved. Capturing the parent and its field as two independently owned grants would double-count the field. If the pair’s contract requires cleaning it up intact, returning `p.left` still requires a checked split. An escaping closure must carry every loan it can use, with an owner that lives long enough.

Across a compile-unit boundary the caller needs the closure’s transfer and invocation contract even when the producer hides its environment layout. A function that promises to call a callback twice cannot accept `later` from this example. The Rust compiler already follows [typed binders](ownership.md#one-typing-judgment-with-usage-information) through partial applications and [local lambdas](running-compiler.md#capturing-a-handle-in-a-local-lambda). It can [transfer two owners into a pair](running-compiler.md#returning-several-owners), move one into a local closure and use the other independently. Exporting `later` still needs a contract for calling the returned closure. Rust’s closure specification also gives examples of field-level capture. [Rust Reference](https://doc.rust-lang.org/reference/types/closure.html#capture-precision)

### When a returned closure holds a loan

Suppose one match arm creates a local action that borrows a byte exclusively. It moves that action into the returned closure. The other arm returns a closure that can run without the byte. At the join the local action’s name has gone out of scope. The result can still write the byte, so the caller cannot free it. Releasing the uncalled closure ends this loan. If the byte itself belongs to a local owner that would disappear on leaving the arm, returning the closure fails.

Track the loan by its holder. Moving a value into a closure changes the holder and preserves the source, access, byte range and end condition. Moving that closure into another does the same. Copying a shared view into a closure gives both the original view and the closure a loan. Either can outlive the other, provided the source stays live. A type that mentions a moved value needs no runtime capture.

The [Rust model](../examples/usage-contracts.rs) checks the captures together. If a later capture conflicts with an earlier one, the caller keeps its original permissions. [Branch joins](ownership.md#branches-loops-and-closures)

A [pending write](region-borrows.md#when-a-pending-operation-releases-a-borrow) needs separate treatment. Renaming its ticket preserves the ticket’s identity. Moving the ticket inside a closure gives the caller no evidence that the write has finished. In the model the executor keeps the pending loan. Releasing the closure or completing an unrelated operation on it cannot free the byte. The executor must confirm that all requests it holds have stopped using the storage.

### Passing an owned argument before the last call

Suppose `h : H` owns a handle and `token : Tag` is copyable. The first application of `saved` below takes ownership of `h`. It returns a closure whose body will give that handle to whoever supplies the tag.

```sigmal
saved = \ (owner : H) (_ : Tag) -> H = owner;
wait = saved h;
wait token
```

At `wait = saved h;` the binding `h` loses its grant and `wait` acquires the close obligation. Applying `wait` transfers both to the result. Writing `next = wait;` first moves the closure, so `next token` succeeds and `wait token` then fails. If the caller leaves scope with the uncalled closure, the enclosing handler closes the captured handle once on normal exit. Neither application describes a close.

Suppose `tag h` borrows the handle briefly to produce a copyable tag. Inserting `seen = tag h;` before the definition of `wait` lets the caller finish with `wait seen`. Inserting it after that definition fails because the first application has already transferred the handle. A client importing `saved` needs the first call’s transfer contract even if it never supplies the second argument. A client receiving `wait` needs to know what the closure owns and what invoking it transfers. [Function binder expansion](core/function-expressions.md#expanding-a-function-with-several-binders)

In `(saved h) (tag h)`, the function position is `saved h`. That first call moves the handle into the closure. Checking the operand `tag h` then fails at the borrow. Parentheses around the inner call make the grouping explicit. The usual spelling `saved h (tag h)` has the same grouping.

```sigmal
t = tag h;
saved h t
```

Here the first binding finishes the borrow while `h` is still available. Looking up an ordinary function can also leave the grant with the caller. For example, `pass { seen = tag h; h }` checks when `pass` takes and returns ownership. Looking up `pass` holds no grant, so its argument can read the handle and then supply it. Function-first order governs usage of runtime occurrences. The kernel can still reduce either side of an application when checking conversion.

The [Rust compiler example](running-compiler.md#passing-a-handle-before-the-last-argument) checks the producer and client in separate compile units. Supplying an argument to a function that already owns a handle moves that function before the argument is checked. If more arguments remain, the new partial application owns the handle. A partial application keeps the shared and [exclusive loans](running-compiler.md#borrowing-a-handle-exclusively) it needs to finish the call. For example, `read = sample view;` holds exclusive access to `view`. The caller can use `read 0` twice in succession. In `read (read 0)` the outer call still holds the loan when the inner call tries to use it.

Match arms can select different checked functions. The prototype compares the owner each arm has captured, the uses of the remaining parameters and the loans that flow to the result. For example, one arm can return `saved h` and the other `\ (_ : Tag) -> H = h`. Both choices own `h`, take a copied tag and return the handle. If the functions borrow from different sources, the caller must keep all possible sources live.

Suppose `choose a b flag` returns a view of either handle, while `pick b flag` always returns a view of `b`. A match can select between `choose a` and `pick`. Both borrow their next argument and copy the flag. The first choice also holds a loan on `a`. After a call through the selected function, both `a` and `b` must stay live while the caller can use the view.

The [single-grant fixture](../examples/HandleTransfer.agda) checks the producer’s typed body with its first parameter as the owner. Replacing `owner` in the body with a different handle from the enclosing scope preserves the ordinary function type but fails the promised transfer. The client then checks direct application, moving the intermediate closure, and an attempted second use with an opaque producer and its checked contract. It also checks both orders of borrowing and moving the handle, including a borrow inside the argument to `pass`.

### Returning a closure that borrows an owner

Suppose `tag h` reads an immutable `Nat` stored in a handle and releases its shared borrow before returning. The lambda `\ (_unused : Unit) -> Nat = tag h` borrows `h`. Returning that lambda is valid if its owner outlives the returned loan. If the current scope owns `h` and will close it on exit, the return fails. Using the lambda as a return value cannot change its capture from a borrow to a move.

To keep the handle alive, pass it to an ordinary ownership-library function. In this example the library supplies `bindOwned`. Its first application takes ownership of the handle. The intermediate closure now owns the handle and cannot be copied. Applying it to a reusable callback transfers the handle into a closure that holds both. Each call lends the handle to the callback for the duration of that call.

```sigmal
readTag = bindOwned p.left
    (\ (owner : Handle) (_unused : Unit) -> Nat = tag owner);
```

The caller can return `readTag` and still use the independent `p.right`. Calling `readTag unit` twice reads the same tag twice. The closure keeps the one close obligation until it transfers ownership or leaves scope. Normal exit then sequences cleanup through the explicit handler, even if the caller never invoked the closure.

The producer checks the transfer into the returned environment and the callback’s borrow with the existing usage judgment. The callback in this example can neither consume the handle nor retain the loan after return. An importer checks the callback’s usage contract as well as its core type. A callback that consumes its argument fails even if it also returns a `Nat`. Passing a borrowed handle where the function requires an owner fails. The example needs only ordinary lambdas and application. [Safe interfaces across units](ownership.md#ownership-at-a-compile-unit-boundary)
