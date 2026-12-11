# Ownership and cleanup

The ownership layer checks how a program uses a storage grant or resource handle. A safe interface describes what a caller may move, copy, or borrow, and what it must keep live after a call. [Borrowed regions](region-borrows.md) carry these obligations into deferred and pending operations. The [machine layer](machine-and-memory.md#unsafe-access-and-ownership) supplies the underlying grants.

## One typing judgment with usage information

A safe function has one Sigmal type. Elaborate its body once. Resolve its binders, field keys, motives, defaults, and inferred arguments with the ordinary type checker. The ownership layer adds usage information to those same occurrences. The planned Rust reference implementation must run usage analysis on the existing typed term and reuse the kernel operations for substitution, universe levels, and conversion. Its own state describes grants, loans, and cleanup. Generated cleanup terms go through the ordinary checker too. A raw program and a proof can use the underlying calculus without acquiring any authority to run safe resource operations.

Write the safe judgment schematically as `Γ ; Ω ⊢ t : A ▷ outcomes`. The ordinary part is `Γ ⊢ t : A`. The input `Ω` records the permissions held on entry, existing loans, and outstanding cleanup. For each reachable outcome the usage part accounts for what remains available, what a result or pending operation retains, and who owes cleanup. It refers to the very binders, projection keys, grants, and argument occurrences of the typed term. Two aliases of a grant still refer to the same storage. An implementation may collect these facts during typing or check them in a pass over its output. Both must accept the same safe calls.

| Occurrence in the typed term | What the usage check does |
| --- | --- |
| A reference inspected only to compare types, such as an index in `Vec Byte n` | Use ordinary conversion. Inspection moves no resource and issues no request. |
| An argument recovered by inference or a lexical default | Use its parameter’s checked usage. If the callee reads the argument during execution, account for how it obtains that value, including any borrow. |
| A let, projection, or captured variable | Follow the binding to its grant or loan. A move transfers it once. A closure retains each capture it can still use. |
| A constructor arm followed by a common continuation | Check each reachable arm with its incoming permissions. The continuation may use only permissions justified on every path to it. Preserve path-specific cleanup. |

Check the elaborated occurrences before an optimization discards or duplicates them. For example, suppose `consume h` transfers an owned handle and its contract arranges a close through the handler. Even if the result is always `unit`, replacing the call by `unit` during usage checking would lose both the transfer and the close. A type annotation can still mention the original binding when it costs no runtime access. If an inferred argument would *read* the moved handle at runtime, its use fails. Substitution in a type and substitution in executable code use the same binders, with these different obligations.

### Two uses of the same handle

Let `h : H` own one grant, and let `pass : H -> H` take that grant and return it in its result. This transfer issues no machine request. All three expressions below have the ordinary type `H`.

| Expression | Who owns the grant? |
| --- | --- |
| `pass h` | The result owns it. |
| `{ moved = pass h; pass moved }` | The initializer transfers it to `moved`. The final call transfers it to the result. |
| `{ moved = pass h; pass h }` | The initializer transfers it to `moved`. The second call through `h` fails the usage check. |

In the third expression, ordinary let substitution discards the unused binding and produces the first expression. A checker that receives only that reduct has lost the occurrence that moved `h`. The core can still use this reduction when comparing types. A compiler that reduces the term earlier must retain the original usage obligations.

Now add `tag : H -> Tag`, which borrows its argument until the call returns and yields a copyable tag. `{ seen = tag h; pass h }` checks because the borrow has ended before the move. After `moved = pass h;`, the checker permits `tag moved` and rejects `tag h`. A temporary borrow ends without returning a moved grant to its former holder.

The [Agda fixture](../examples/HandleTransfer.agda) passes these expressions through the [finite core checker](core/kernel.md#checking-raw-input). Its usage check consumes the returned typing derivation. It tracks the current holder through local bindings and applies the supplied transfer or borrow contract at each call. It skips conversion evidence. The fixture also checks that `pass pass` fails ordinary typing. The same fixture checks a [curried function that transfers a handle](#passing-an-owned-argument-before-the-last-call). It covers one grant, a borrow that ends on return, and a closure that returns its captured handle. General closures, escaping loans, cleanup, and the full rules for branch joins remain open.

### Which constructor arms can reach a later move

Suppose `h : H` owns one grant, `pass : H -> H` transfers it, and `xs : Vec Unit n` contains copyable values. A client tries to return both an optional saved handle and the original handle.

```sigmal
saved : Option H = ^ xs {
    Nil => Option.None H;
    Cons(_k, _item, _tail) => Option.Some H (pass h);
};
&{ saved = saved; original = pass h; }
```

Ordinary typing accepts the record. On an empty input, `saved` holds no grant and the move into `original` succeeds. On a one-element input, the `Cons` arm has already transferred the grant to `saved`. The second use of `h` fails. The generic body therefore fails the usage check even if every current caller passes an empty vector.

Now check a separate client with `xs : Vec Unit 0`. It can write `saved : Option H = ^ xs { Nil => Option.None H; };` and return the same record. For a `Cons` of tail length `k` to reach this continuation, its result index `S k` would have to equal zero. The ordinary [coverage proof](core/indexed-elimination.md#finding-a-contradiction-in-natural-number-indices) takes such an equality to `Empty`. The usage checker can reuse that proof. The generated eliminator still has a branch for `Cons`, but that branch contributes no returning path at index zero. The sole reachable arm leaves `h` available.

Use the checked branch evidence when accounting for returning paths. The impossible arm has no outgoing state. A reachable arm that has transferred every grant still has an outgoing state, and its caller must respect those transfers. Evaluating the scrutinee also retains its usual usage obligations. The contradiction here uses only the index equality and the natural-number constructors. If it depends on another unit’s theorem, [replay the proof and its dependencies](core/index.md#checking-an-imported-declaration-again). Neither an undecided comparison nor an unchecked host assertion can exclude a path.

The [Agda fixture](../examples/HandleTransfer.agda) models each path with its sequence of calls to `pass`, proves that the final move succeeds for every vector at length zero, and exhibits a one-element counterexample to the generic claim. It uses the same natural-number contradiction as the coverage checker.

### Registering an owned handle as a default

Suppose `h : H` owns a handle and the contracts for `pass` and `tag` are as above. When the following body runs, its registration takes ownership just as `owner = pass h;` would. The fresh binding holds the grant even if no later call asks for a default.

```sigmal
{
    _ (H) = pass h;
    seen = tag _;
    moved = pass _;
    moved
}
```

The first call through a hole borrows the registered handle until `tag` returns. The second transfers it to `moved`, which the block returns with its cleanup obligation. An additional `tag _` after the move would still select the registered binding and fail the usage check. Writing `tag moved` there would succeed. Writing `tag h` would already fail immediately after registration. Conversion can still inspect the registered value in a type after the move. A use that needs no runtime access requires no live grant.

An outer default does not take over when an inner default has been moved. A hole can select the outer binding again after the inner scope ends. Whether the selected binding can supply the argument depends on the uses and loans on that path. Merely hiding a live binding leaves its owner and cleanup obligation in place. If a scope still owns a registered handle on normal exit, the same [handler cleanup](#scope-exit-cleanup) applies as for any other local owner. Pure type checking performs no close.

The [default lookup fixture](../examples/LexicalDefaults.agda) feeds the selected binding positions into the same single-grant checker used above. It accepts a borrow before the move, rejects a borrow through the default after the move, and accepts the same call through the new owner.

### A callback with the right type and the wrong permissions

Suppose `inspect` and `consume` both have type `Handle -> M Unit`. The first borrows its argument for a run and returns with the loan ended. The second moves the handle. A safe `twice` promises to retain its input handle and sequences two completed runs of its callback on that handle. Its callback contract requires a temporary borrow on each run and permission to invoke the callback again. Passing `inspect` satisfies those requirements. Passing `consume` fails at the call to `twice`. The first run would take the authority that the second run needs. A callback capturing a once-usable action can also fail the second-invocation requirement.

This check applies even if the callee was imported or selected from a dictionary. At a higher-order call, the actual value must support every use the parameter contract permits and preserve every grant that contract promises to return. Publish the checked usage summary alongside the ordinary type and associate it with the checked definition, its dependencies, and its profile. Replay or validate that association on import. A stable [nominal brand](core/symbols.md#identity-of-a-local-symbol) identifies a type across builds. It cannot authenticate a usage summary after the producer changes its implementation.

## What a safe interface must preserve

For a function that puts its argument into two record fields, ordinary typing checks the type of each field. The usage premise asks whether both fields can carry independently usable access to that argument. If the argument owns one writable grant, the interface must establish copyability or otherwise justify both uses. A closure, dictionary, default argument, or record field cannot hide an additional use.

A library can call its dictionary `Copy` and provide a function that returns two values. Safe code can use that function if its checked contract accounts for both results. Writing `&{ copyable = Bool.True; }` or registering that record as a lexical default cannot turn one exclusive grant into two. A user-defined name adds no ownership rule.

A separately checked safe call must establish the access it transfers or borrows, the grants retained by its result or pending work, and when the caller can reuse them. The upper-layer ownership checker verifies these conditions and publishes them with the safe interface. It can use checked Sigmal types and evidence to establish individual obligations. A host implementation must satisfy the same conditions. An unchecked assertion by a host is an unsafe boundary and cannot serve as a kernel proof.

| Client operation | Required outcome |
| --- | --- |
| Supply a copied shared-read handle to a function that performs two reads | Allowed when the handle and its captures are copyable and the grant remains live. Each executed read still occurs. |
| Supply an exclusive action to a generic function that puts its argument into two independently usable fields | Reject at the safe boundary. The core typing of the ordinary pair constructor alone supplies no copy permission. |
| Build a record with the same fields as an ownership interface | Matching structural fields supplies no fresh storage grant. Every operation that needs one must obtain its authority from a valid source. |
| Construct a public nominal wrapper around a number equal to a machine address | The wrapper distinguishes types. It grants access only if the checked interface also establishes the required authority. |

In a branch that moves an exclusive handle, its old binding becomes unusable. After a join, a use of that binding must be valid along every path that can reach it. For example, if one branch moves `x` into a returned action while another retains `x`, a common following statement cannot use `x` unconditionally. Two inserted references to the same noncopyable lexical default undergo exactly the checks that two written references would. Merely mentioning a value in a type during checking issues no request and grants no extra runtime access.

### Transporting a fact about a grant

Suppose a library models views by an indexed type `View i`. It has a view `v : View x`, a checked equality `e : Eq0 I x y`, and a fact about which grant `v` designates. The library can use ordinary equality elimination to carry both the view and that fact to index `y`. The grant identifier stays fixed.

Write `Holds i w g` for the library’s claim about view `w : View i` and identifier `g : G`. Given `h : Holds x v g`, the result has type `Holds y (transport I View x y e v) g`. Match on `e` with a motive that takes a varying endpoint `z` and witness `q` to `Holds z (transport I View x z q v) g`. In the reflexivity arm, transport reduces to `v` and the body is just `h`. This proof also applies when the caller’s witness is a variable. For instance, choosing `Holds i w g` to mean that a pure observation `grantOf i w` equals `g` proves that the observed identifier survives the change of index. [Sigmal proof at level zero](../examples/record-rebuild.sigmal) · [Equality elimination](core/indexed-elimination.md#equality-and-empty-elimination)

The claim would fail if the caller could supply an arbitrary *new* identifier for the conclusion. For a counterexample, take two Boolean identifiers and a fact with a single constructor at `True`. Even a reflexive change of index would then turn that constructor into a witness at `False`. The [Agda fixture](../examples/IndexedTransfer.agda) checks the preservation proof and derives `Empty` from the proposed replacement rule.

The kernel can still use an equality about a grant identifier after that grant moves. Executing an access through the view requires the caller to hold the corresponding permission at that point. If a safe operation moves the view’s sole grant into its result, a second move from the old owner fails the usage check. Whether compiled code needs an equality witness or an index at runtime follows the usual [erasure rules](argument-erasure.md).

## Moving one field of a record

A safe client can move a noncopyable field out of an owned record when the field has independent ownership and cleanup. Track the move at the projected field. The old field and any use that needs the complete record become unavailable. A disjoint sibling stays available under its own contract. A borrow of the field still needs its grant to remain live, so the checker rejects a move that would invalidate the borrow.

For example, suppose `p` owns two independent handles. The following body returns both handles to the caller. Each destination takes over exactly one close obligation.

```sigmal
first = p.left;
&{ left = first; right = p.right; }
```

After the first line, moving `p.left` again or passing `p` to a function that consumes the pair fails. Moving `p.right` into the result succeeds. If the body instead returns only `first`, the scope still owns the right handle. Its explicit handler closes that handle on normal exit. A borrowed or copied field follows the corresponding use rule. Merely projecting a field's type during checking consumes no handle.

Apply the same check to nested projections after keys resolve. Moving `p.inner.left` prevents a whole-value use of either `p.inner` or `p`. A sibling field can still be moved if it owns an independent grant. Two field names alone establish neither different backing storage nor permission to split a loan. Across a branch join, an unconditional move is available only if it is valid on every incoming path. For example, if one arm moves `p.left` and the other leaves it alone, code after the match can use independent `p.right` on either path. Normal cleanup must account for who owns the left handle on each path.

The same rules apply when a [nominal record is destructured](core/syntax.md#destructuring-nominal-values). Its compiler-generated wrapper introduces no extra ownership grant. Resolving a public field supplies its type and access contract. Moving it still requires authority over that field.

A record can have a cleanup operation that expects both handles, or an invariant that a caller could break by moving one alone. Its published safe contract must identify that whole-record obligation. A consuming projection or wildcard expansion cannot bypass it. To offer a split, provide a checked operation that takes the intact owner, discharges or transfers its obligations, and returns the resulting owners with their own contracts. The consumer needs no knowledge of the record's storage layout. [Borrowed ranges](region-borrows.md#shared-and-mutable-byte-ranges)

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

Two small edits fail for different reasons. Writing `handle = q.handle` in the result still typechecks, but would move the same grant a second time. Returning the whole `q` immediately after the first binding would also require its missing field. Now keep the original result and change the first line to `moved = pass q.handle;`. Suppose `pass : H -> H` is opaque to the client and its safe interface transfers the same grant to its result. With an abstract `Stamp`, the checker cannot convert `Stamp q.handle` to `Stamp (pass q.handle)`. A transparent identity implementation makes the conversion succeed. The client can [transport a stamp](#transporting-a-fact-about-a-grant) along a suitable checked equality. A producer that already has a stamp for the returned value can supply it in an input with fields `handle : H` and `stamp : Stamp (pass handle)`. This input has a different field type from the original packet. [Equality and transport](core/indexed-elimination.md#equality-and-empty-elimination)

For a concrete example, let a handle contain a grant and a Boolean mark. Reissuing it keeps the grant and clears the mark. A stamp can certify that the mark is set. An owner who held this stamp before reissue cannot turn it into a certificate for the cleared mark. The old stamp also grants no right to use the old owner binding. Conversely, an operation that sets the mark can supply the new stamp even when the input handle was unmarked. Repacking then returns the marked handle with a valid stamp.

The [Agda fixture](../examples/IndexedTransfer.agda) replays the client with a typed accessor for each projection and a constructor function for the result. Its usage check follows the resulting typing derivation. It checks the successful transfers, the two uses of the spent owner, and the failed index conversion. It proves the counterexample for an operation that clears the mark and constructs an input for the one that sets it. It assumes the accessor and constructor contracts for this single grant. It leaves whole moves of intact packets outside the modeled fragment. General field layout and the validity of a provider's safe contract still require their own checks. [Safe interfaces](#what-a-safe-interface-must-preserve)

### Cleanup after destructuring

Suppose a scope owns a nominal record `p` with independently owned fields `left` and `right`. Its handler can close either handle. The body `{ &{ ... } = p; left }` transfers the left handle to the result. The wildcard also binds `right`. On normal exit the handler closes the right handle once, even though the body never mentions that name. The expanded field projections owe the same cleanup. If the record's contract requires closing the intact pair, this body fails the ownership check. A caller can use the pair's checked split if its interface supplies one.

The same accounting applies inside a constructor arm. For example, let an owned nominal family have constructors `One` and `Two` carrying one and two independent handles. In a computation with the same close handler, the match can return the first handle on either path.

```sigmal
^ batch {
    One(h) => h;
    Two(h, _spare) => h;
}
```

On `One(a)` the result owns `a` and the handler has nothing to close. On `Two(a, b)` the result owns `a` and the handler closes `b` once on exit. The leading underscore suppresses the unused-name warning. The binding still owns its handle. The kernel can type the match in isolation. The safe checker rejects the `Two` arm if the enclosing computation cannot discharge the close obligation for `b`.

A returned borrow must also survive cleanup. If `h` instead borrows storage kept alive by `_spare`, returning `h` while closing `_spare` fails the ownership check. An interface can return both together when its contract keeps the owner live for the borrow. [Scope-exit cleanup](#scope-exit-cleanup) · [Nominal patterns](core/syntax.md#destructuring-nominal-values)

## Capturing one owned field in a closure

When a lambda uses an outer binding, check which part of that binding the elaborated body needs at runtime. A reference to a public field uses the same resolved projection as an ordinary [partial move](#moving-one-field-of-a-record). If the field can be owned independently and the body only needs that field, capture the field. This applies to nominal records too. The generated wrapper projection adds no use of the entire owner. A reference that occurs only in a type can remain available to the kernel without capturing a runtime handle.

Apply the existing usage judgment at two points. At formation, move or lend each required grant from the enclosing state `Ω` to the closure environment under its checked capture contract. A moved grant carries its cleanup obligation. A loan still constrains its source. To establish the invocation contract, the producer checks the body with those captures and the permissions promised for its arguments. At application the caller checks that contract against its state. For every returning path, account for what the result or pending work holds and which captures remain usable. A promise of repeated calls requires the permissions for the next call to be available again under the contract’s stated completion conditions.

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

Across a compile-unit boundary the caller needs the closure’s transfer and invocation contract even when the producer hides its environment layout. A function that promises to call a callback twice cannot accept `later` from this example. The planned Rust reference implementation must reuse the same [typed binders and field identities](#one-typing-judgment-with-usage-information) as the kernel to establish these facts. Rust’s closure specification also gives examples of field-level capture. [Rust Reference](https://doc.rust-lang.org/reference/types/closure.html#capture-precision)

### Passing an owned argument before the last call

Suppose `h : H` owns a handle and `token : Tag` is copyable. The first application of `saved` below takes ownership of `h`. It returns a closure whose body will give that handle to whoever supplies the tag.

```sigmal
saved = \ (owner : H) (_ : Tag) -> H = owner;
wait = saved h;
wait token
```

At `wait = saved h;` the binding `h` loses its grant and `wait` acquires the close obligation. Applying `wait` transfers both to the result. Writing `next = wait;` first moves the closure, so `next token` succeeds and `wait token` then fails. If the caller leaves scope with the uncalled closure, the enclosing handler closes the captured handle once on normal exit. Neither application describes a close.

Suppose `tag h` borrows the handle briefly to produce a copyable tag. Inserting `seen = tag h;` before the definition of `wait` lets the caller finish with `wait seen`. Inserting it after that definition fails because the first application has already transferred the handle. A client importing `saved` needs the first call’s transfer contract even if it never supplies the second argument. A client receiving `wait` needs to know what the closure owns and what invoking it transfers. [Function binder expansion](core/syntax.md#expanding-a-function-with-several-binders)

The [single-grant fixture](../examples/HandleTransfer.agda) checks the producer’s typed body with its first parameter as the owner. Replacing `owner` in the body with a different handle from the enclosing scope preserves the ordinary function type but fails the promised transfer. The client then checks direct application, moving the intermediate closure, and an attempted second use with an opaque producer and its checked contract. This case uses an independently available tag and performs no I/O.

### Returning a closure that borrows an owner

Suppose `tag h` reads an immutable `Nat` stored in a handle and releases its shared borrow before returning. The lambda `\ (_unused : Unit) -> Nat = tag h` borrows `h`. Returning that lambda is valid if its owner outlives the returned loan. If the current scope owns `h` and will close it on exit, the return fails. Using the lambda as a return value cannot change its capture from a borrow to a move.

To keep the handle alive, pass it to an ordinary ownership-library function. In this example the library supplies `bindOwned`. Its first application takes ownership of the handle. The intermediate closure now owns the handle and cannot be copied. Applying it to a reusable callback transfers the handle into a closure that holds both. Each call lends the handle to the callback for the duration of that call.

```sigmal
readTag = bindOwned p.left
    (\ (owner : Handle) (_unused : Unit) -> Nat = tag owner);
```

The caller can return `readTag` and still use the independent `p.right`. Calling `readTag unit` twice reads the same tag twice. The closure keeps the one close obligation until it transfers ownership or leaves scope. Normal exit then sequences cleanup through the explicit handler, even if the caller never invoked the closure.

The producer checks the transfer into the returned environment and the callback’s borrow with the existing usage judgment. The callback in this example can neither consume the handle nor retain the loan after return. An importer checks the callback’s usage contract as well as its core type. A callback that consumes its argument fails even if it also returns a `Nat`. Passing a borrowed handle where the function requires an owner fails. The example needs only ordinary lambdas and application. [Safe interfaces across units](#ownership-at-a-compile-unit-boundary)

## Ownership at a compile-unit boundary

The upper layer enforces moves and borrows at compile time by checking the [usage of the typed term](#one-typing-judgment-with-usage-information). It checks the producer’s implementation against its published contract and each safe caller against the same contract. Ownership introduces no kernel reduction rule. Safe calls use ordinary application syntax.

A published safe interface accompanies the value it describes, including a function returned in a record or captured in a closure. It must give the importing checker enough information to answer these questions.

| At a call | What the interface specifies |
| --- | --- |
| Which inputs does the callee use? | For each resource-bearing argument or capture, whether the call moves it, copies it under a copyability requirement, or borrows it with shared or exclusive access. Identify the storage and range of each borrow in terms of the inputs or supplied grants. |
| What can escape? | For each return path, which grants or borrows a result, closure, or pending operation retains. Identify the source and lifetime of each. Distinguish a fresh grant from a view into caller-owned storage. |
| When can the caller use the storage again? | Which accesses end on return, and which require release of a returned value, completion of an operation, or confirmed cancellation. A recoverable failure can have different ownership consequences from success. |

The producer checks the body with the permissions promised for its parameters. Moving an input consumes the old binding on that path. Copying a resource requires evidence of copyability. Borrowing requires a live grant with compatible access for the borrowed range. The checker follows these uses through projections, applications, captures, and branch results. Each return must justify its advertised grants and account for every borrow that can still access the storage. A body that stores a borrowed buffer in a returned closure cannot publish a contract claiming that its last borrow ends on return.

The consumer instantiates these obligations at the actual arguments, checks for conflicts with its own live grants, and records the moves and borrows justified by the call. Re-exporting a function preserves the obligations. Wrapping it in another function requires checking the wrapper against its own published contract. A matching core function type alone cannot justify a call involving a noncopyable resource. A raw or host implementation exposed to safe clients needs an explicit trusted boundary for any execution guarantees that the checker cannot establish. Such a boundary contributes no evidence to a pure proof.

For example, suppose one unit exports `deferWrite`, which borrows one byte exclusively and returns an unstarted reusable write action. Its checked result contract retains the input borrow. A second unit obtains the action and moves it into `next`. An attempt to overwrite the byte through the original owner now fails at the caller, even if the producer's source is unavailable. If `next` is released unused, with no other retained access, the caller regains access. If a write has started, the [pending-operation rules](region-borrows.md#when-a-pending-operation-releases-a-borrow) also apply. Checking the producer from source and replaying its safe interface must give the same call-site judgments. The wire encoding and source notation for usage contracts remain open.

A safe caller also needs the provenance of an operation that reaches raw memory. For instance, a foreign function may accept a pointer and length and promise to stop using the bytes when it returns. A safe wrapper can borrow the indicated storage for the call if its trusted foreign contract gives that guarantee. If the foreign function retains the pointer, the wrapper must retain the grant for the longer lifetime. Giving the raw function a new lexical name, packing it into a dictionary, or importing it through another unit cannot shorten that lifetime. An ordinary address integer or a public record with matching fields supplies no grant. [Foreign bindings](ffi.md#logical-binding-description)

## Scope-exit cleanup

When a safe scope acquires ownership of an OS handle, its normal exit arranges to close the handle through the function's explicit effect handler. The function's effect interface must support that cleanup. Evaluating the Sigmal expression constructs a computation. The handler observes a close only when it executes the computation and control leaves the owning scope.

The ownership checker tracks which scope is responsible for each live handle. For each result, the acquisition contract says which resources the operation transferred. Each transferred handle brings its cleanup obligation, including a handle carried in an error value. Moving a handle transfers the obligation with it, including when the function returns the handle or embeds it in a returned owner. An explicit close that consumes the handle discharges the obligation according to its contract. Moving a handle between bindings in one scope cannot arrange two closes.

Suppose `acquire` returns an owned handle or a resource-free error, and `close` consumes the handle and completes with `Unit`. For this interface the normal-exit expansion runs the body, takes its result, sequences the close for any handle still owned by the scope, and then returns that result through the same effect interface. A returned `Err` is an ordinary value, so this sequencing also applies on the recoverable-error path.

| Outcome during execution | Required observations |
| --- | --- |
| Acquisition fails | Return the acquisition error. There is no handle to close. |
| Acquires `h`, body returns `Ok 7` | Close `h` once, then deliver `Ok 7` to the caller. |
| Acquires `h`, body returns `Err e` | Close `h` once, then deliver `Err e`. |
| Acquires `h`, body transfers `h` to the caller | Deliver the owned handle with its cleanup obligation. Closing it on producer exit would invalidate the result. |

A borrowed input stays under its owner's cleanup contract. A scope cannot close storage or a handle while pending work still needs it. It must first establish completion, confirm cancellation, or transfer responsibility to an owner that can keep the resource live. A target abort can prevent a scope from reaching normal exit. Any abort-time cleanup needs an [execution and unwinding contract](errors.md#executing-an-abort-at-a-boundary).

## Cleanup order and failure

When several handles remain owned at scope exit, the enclosing resource handler chooses and documents their cleanup order. Callers can rely on that handler's contract. For two independent handles acquired as `a` then `b`, a handler that promises acquisition order must request `close a` before `close b`. A handler promising reverse acquisition order must request `close b` first. Both satisfy the language rule. Any order must respect live borrows and pending operations. For example, if closing `b` needs a live `a`, the handler cannot invalidate `a` before that use.

With a fallible close, the resource API declares how it reports the body's outcome together with the cleanup outcomes. Preserve the body result while running cleanup. Give the policy that result and each completed cleanup outcome, associated with its resource in the handler's documented order. A cleanup failure cannot silently overwrite the stored body result before the policy sees it. The API specifies whether close failure consumed the grant, permits a retry, or transfers responsibility for a resource that is still live.

Suppose the body returns `Err ReadFailed`. The handler promises to close `b` then `a`. Closing `b` reports `Err FlushFailed` after consuming the handle, and closing `a` returns `Ok unit`. The policy receives all three outcomes. One API can return a result carrying both errors. Another can return the read error and send the cleanup failure to a supplied reporter. The latter API must declare that choice and the reporter effect. Likewise, if the body returns `Ok 7` and a close fails, the policy receives the value `7` and the cleanup failure. Sigmal supplies no universal combined error type.
