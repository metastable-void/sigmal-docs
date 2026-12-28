# Ownership and cleanup

The ownership layer checks how a program uses a storage grant or resource handle. A safe interface describes what a caller may move, copy, or borrow, and what it must keep live after a call. [Borrowed regions](region-borrows.md) carry these obligations into deferred and pending operations. The [machine layer](machine-and-memory.md#unsafe-access-and-ownership) supplies the underlying grants.

## One typing judgment with usage information

A safe function has one Sigmal type. Elaborate its body once. Resolve its binders, field keys, motives, defaults, and inferred arguments with the ordinary type checker. The ownership layer adds usage information to those same occurrences. The Rust reference implementation must run usage analysis on the existing typed term and reuse the kernel operations for substitution, universe levels, and conversion. Its own state describes grants, loans, and cleanup. Generated cleanup terms go through the ordinary checker too. A raw program and a proof can use the underlying calculus without acquiring any authority to run safe resource operations.

Write the safe judgment schematically as `Γ ; Ω ⊢ t : A ▷ outcomes`. The ordinary part is `Γ ⊢ t : A`. The input `Ω` records the permissions held on entry, existing loans, and outstanding cleanup. For each reachable outcome the usage part accounts for what remains available, what a result or pending operation retains, and who owes cleanup. It refers to the very binders, projection keys, grants, and argument occurrences of the typed term. Two aliases of a grant still refer to the same storage. An implementation may collect these facts during typing or check them in a pass over its output. Both must accept the same safe calls.

| Occurrence in the typed term | What the usage check does |
| --- | --- |
| A reference inspected only to compare types, such as an index in `Vec Byte n` | Use ordinary conversion. Inspection moves no resource and issues no request. |
| An argument recovered by inference or a lexical default | Use its parameter’s checked usage. If the callee reads the argument during execution, account for how it obtains that value, including any borrow. |
| An application `f x` | Check the function position first. Keep its captures and loans live while checking the argument under the parameter’s contract. Apply the call’s transfer and result rules to the permissions that reach the call. [Curried example](owned-fields.md#passing-an-owned-argument-before-the-last-call) |
| A let, projection, or captured variable | Follow the binding to its grant or loan. A move transfers it once. A closure retains each capture it can still use. |
| A constructor arm followed by a common continuation | Check each reachable arm with its incoming permissions. The continuation may use only permissions justified on every path to it. Preserve path-specific cleanup. |

In a curried call, apply the rule at each application in the elaborated term. An inferred runtime argument occupies the same position as an explicit one. A loan needed to invoke the function stays live through that call and for as long as its result retains it. For example, an operand cannot move a closure’s owner while the callable still borrows it. Constructing an effect description follows its capture contract. Its handler determines when the described action runs.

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

The [Agda fixture](../examples/HandleTransfer.agda) passes these expressions through the [finite core checker](core/kernel.md#checking-raw-input). Its usage check consumes the returned typing derivation. It tracks the current holder through local bindings and applies the supplied transfer or borrow contract at each call. It skips conversion evidence. The fixture also checks that `pass pass` fails ordinary typing. The same fixture checks a [curried function that transfers a handle](owned-fields.md#passing-an-owned-argument-before-the-last-call). It covers one grant, a borrow that ends on return, a [returned shared view](#re-exporting-an-owner-or-a-shared-view), and a closure that returns its captured handle. General lifetime inference, cleanup, and the full rules for branch joins remain open.

### Which constructor arms can reach a later move

Suppose `h : H` owns one grant, `pass : H -> H` transfers it, and `xs : Vec Unit n` contains copyable values. A client tries to return both an optional saved handle and the original handle.

```sigmal
saved : Option H = ^ xs {
    Nil => Option.None H;
    Cons _k _item _tail => Option.Some H (pass h);
};
&{ saved = saved; original = pass h; }
```

Ordinary typing accepts the record. On an empty input, `saved` holds no grant and the move into `original` succeeds. On a one-element input, the `Cons` arm has already transferred the grant to `saved`. The second use of `h` fails. The generic body therefore fails the usage check even if every current caller passes an empty vector.

Now check a separate client with `xs : Vec Unit 0`. It can write `saved : Option H = ^ xs { Nil => Option.None H; };` and return the same record. For a `Cons` of tail length `k` to reach this continuation, its result index `S k` would have to equal zero. The ordinary [coverage proof](core/indexed-elimination.md#finding-a-contradiction-in-natural-number-indices) takes such an equality to `Empty`. The usage checker can reuse that proof. The generated eliminator still has a branch for `Cons`, but that branch contributes no returning path at index zero. The sole reachable arm leaves `h` available.

Use the checked branch evidence when accounting for returning paths. The impossible arm has no outgoing state. A reachable arm that has transferred every grant still has an outgoing state, and its caller must respect those transfers. Evaluating the scrutinee also retains its usual usage obligations. The contradiction here uses only the index equality and the natural-number constructors. If it depends on another unit’s theorem, [replay the proof and its dependencies](core/index.md#checking-an-imported-declaration-again). Neither an undecided comparison nor an unchecked host assertion can exclude a path.

The [Agda fixture](../examples/HandleTransfer.agda) models each path with its sequence of calls to `pass`, proves that the final move succeeds for every vector at length zero, and exhibits a one-element counterexample to the generic claim. It uses the same natural-number contradiction as the coverage checker.

### Registering an owned handle as a default

The [producer](../examples/handles.sigmal) supplies a handle type `H` and the functions `pass` and `tag`. In the [client](../examples/owned-default.sigmal), registering the default takes ownership just as `owner = pass h;` would. The fresh binding holds the grant even if no later call asks for a default.

```sigmal
{{#include ../examples/owned-default.sigmal}}
```

The first call through a hole borrows the registered handle until `tag` returns. The second transfers it to `moved`, which the block returns with its cleanup obligation. An additional `tag _` after the move would still select the registered binding and fail the usage check. Writing `tag moved` there would succeed. Writing `tag h` would already fail immediately after registration. Conversion can still inspect the registered value in a type after the move. A use that needs no runtime access requires no live grant.

An outer default does not take over when an inner default has been moved. A hole can select the outer binding again after the inner scope ends. Whether the selected binding can supply the argument depends on the uses and loans on that path. Merely hiding a live binding leaves its owner and cleanup obligation in place. If a scope still owns a registered handle on normal exit, the same [handler cleanup](#scope-exit-cleanup) applies as for any other local owner. Pure type checking performs no close.

The [Rust compiler](running-compiler.md#moving-a-default-handle) checks the registration and the two calls using the binding selected for each hole. The [default lookup fixture](../examples/LexicalDefaults.agda) feeds the selected binding positions into the same single-grant checker used above. It accepts a borrow before the move, rejects a borrow through the default after the move, and accepts the same call through the new owner.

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

## Owned fields and closure capture

A record owner can <span id="moving-one-field-of-a-record"></span>[move an independently owned field](owned-fields.md#moving-one-field-of-a-record) and continue using a sibling. The sibling’s <span id="when-a-stored-field-is-indexed-by-a-moved-handle"></span>[type may still mention the moved field](owned-fields.md#when-a-stored-field-is-indexed-by-a-moved-handle). After destructuring, the resource handler <span id="cleanup-after-destructuring"></span>[closes any handles the scope still owns](owned-fields.md#cleanup-after-destructuring).

A lambda that uses one field can <span id="capturing-one-owned-field-in-a-closure"></span>[capture that field](owned-fields.md#capturing-one-owned-field-in-a-closure). A <span id="passing-an-owned-argument-before-the-last-call"></span>[partial application](owned-fields.md#passing-an-owned-argument-before-the-last-call) can already own its argument while it waits for the next one. To <span id="returning-a-closure-that-borrows-an-owner"></span>[return a closure that borrows a local owner](owned-fields.md#returning-a-closure-that-borrows-an-owner), the caller can explicitly transfer the owner into the closure’s environment.

## Ownership at a compile-unit boundary

The upper layer enforces moves and borrows at compile time by checking the [usage of the typed term](#one-typing-judgment-with-usage-information). It checks the producer’s implementation against its published contract and each safe caller against the same contract. Ownership introduces no kernel reduction rule. Safe calls use ordinary application syntax.

A published safe interface accompanies the value it describes, including a function returned in a record or captured in a closure. It must give the importing checker enough information to answer these questions.

| At a call | What the interface specifies |
| --- | --- |
| Which inputs does the callee use? | For each resource-bearing argument or capture, whether the call moves it, copies it under a copyability requirement, or borrows it with shared or exclusive access. Identify the storage and range of each borrow in terms of the inputs or supplied grants. |
| What can escape? | For each return path, which grants or borrows a result, closure, or pending operation retains. Identify their sources and lifetimes. A returned shared view can name [either of two inputs](#a-shared-view-with-either-of-two-sources) as its source. Distinguish a fresh grant from a view into caller-owned storage. |
| When can the caller use the storage again? | Which accesses end on return, and which require release of a returned value, completion of an operation, or confirmed cancellation. A recoverable failure can have different ownership consequences from success. |

The producer checks the body with the permissions promised for its parameters. Moving an input consumes the old binding on that path. Copying a resource requires evidence of copyability. Borrowing requires a live grant with compatible access for the borrowed range. The checker follows these uses through projections, applications, captures, and branch results. Each return must justify its advertised grants and account for every borrow that can still access the storage. A body that stores a borrowed buffer in a returned closure cannot publish a contract claiming that its last borrow ends on return.

The consumer instantiates these obligations at the actual arguments, checks for conflicts with its own live grants, and records the moves and borrows justified by the call. Re-exporting a function preserves the obligations. Wrapping it in another function requires checking the wrapper against its own published contract. A matching core function type alone cannot justify a call involving a noncopyable resource. A raw or host implementation exposed to safe clients needs an explicit trusted boundary for any execution guarantees that the checker cannot establish. Such a boundary contributes no evidence to a pure proof.

For example, suppose one unit exports `deferWrite`, which borrows one byte exclusively and returns an unstarted reusable write action. Its checked result contract retains the input borrow. A second unit obtains the action and moves it into `next`. An attempt to overwrite the byte through the original owner now fails at the caller, even if the producer's source is unavailable. If `next` is released unused, with no other retained access, the caller regains access. If a write has started, the [pending-operation rules](region-borrows.md#when-a-pending-operation-releases-a-borrow) also apply. Checking the producer from source and replaying its safe interface must give the same call-site judgments. A producer writes each contract as an [ordinary value registered for its function](#writing-and-publishing-a-usage-contract).

A safe caller also needs the provenance of an operation that reaches raw memory. For instance, a foreign function may accept a pointer and length and promise to stop using the bytes when it returns. A safe wrapper can borrow the indicated storage for the call if its trusted foreign contract gives that guarantee. If the foreign function retains the pointer, the wrapper must retain the grant for the longer lifetime. Giving the raw function a new lexical name, packing it into a dictionary, or importing it through another unit cannot shorten that lifetime. An ordinary address integer or a public record with matching fields supplies no grant. [Foreign bindings](ffi.md#logical-binding-description)

### Writing and publishing a usage contract

A usage contract is an ordinary value. The standard ownership library uses one [nominal family](core/kernel-inductives.md#expansion-of-a-nominal-family) for the contract and another for the callbacks it describes. The [library](../examples/usage-contracts.sigmal) imports `List`, `Option`, `Nat`, `Bool`, and `Sym` from `.std.core`. The Rust compiler loads these declarations as `.std.ownership`. The [handle example](running-compiler.md#checking-a-handle-transfer) uses its `transfer` and `inspect` builders.

```sigmal
{{#include ../examples/usage-contracts.sigmal}}
```

The [parameter rule](core/kernel-inductives.md#inferring-the-parameter-prefix) gives `Contract` three source parameters. The result of `Publish` repeats `u`, `A`, and `f` unchanged. A particular `Contract u A f` lives in `$ { 0 }` because each stored field fits there. The type of the whole family ranges over `u` and has [inferred level ω](core/universes.md#functions-over-finite-universe-levels).

`uses` gives one entry for each parameter in order. `Static` marks a parameter that only types mention. `Copy` requires a copyable argument. `Borrow` lends the argument with the given access, and `Move` transfers it. `Into` also specifies a destination in the result. Each outcome lists the loans its result retains, by parameter position from zero. A borrow that no outcome retains ends when the call returns.

A static argument counts toward parameter positions even when the checker infers it. The ordinary type checker validates the whole argument. The caller supplies no runtime grant for it. The callee may use the parameter in a type or pass it to another static position. Reading it, matching on it at runtime or retaining a loan from it fails the usage check. For example, after moving `h`, a caller can still write `stamp h` if `stamp` takes a static argument. An ordinary call to `tag h` would read the moved handle.

The prototype checks a [generic contract](running-compiler.md#using-one-ownership-contract-at-several-types) before specialization. A parameter that supplies a type or a type constructor, such as `A : $ { 0 }` or `F : Nat -> $ { 0 }`, must use `Static`. Later parameter types and the result type may depend on static arguments. For instance, a static `n : Nat` can index both the input and output of a transfer of `Vec H n`. A parameter of unknown type `A` gives no evidence for `Copy`. At a call, `Move` still requires a single owner. A scalar such as `7` or a record holding separate grants cannot supply it.

A borrow covers the whole argument or a byte range inside it. `Bytes` gives the parameter positions for the first byte and the byte count. Each position must name a `Copy` parameter. For example, `Bytes 1 1` uses argument 1 for both, so passing `2` borrows `[2,4)`. Two independent byte loans on one owner conflict exactly when they share a byte and at least one loan is exclusive. A count of zero rules out overlap even when the start is unknown. The position must still [lie within the parent](region-borrows.md#reborrowing-a-range). When the caller cannot rule out overlap by computation, it needs [evidence of disjointness](#checking-the-actual-sources-at-a-call) or must allow for overlap.

The [reference compiler](running-compiler.md#borrowing-disjoint-bytes-of-a-vector) accepts `Bytes` on a named standard `Vec U8 n` with a known length and one source. Supply all arguments in one call. The start and count must be copied `Nat` arguments with known values. A [local default](running-compiler.md#moving-a-default-handle) selected by `_` supplies its checked value just like a named argument. A wrapper may forward the same range by passing its original start and count parameters in the corresponding positions. A call holds each loan while checking later arguments. The compiler can retain one byte range directly until release, with the same or weaker access.

The standard `lookup` can read a scalar through a whole vector. A byte view keeps the original vector type and indices. For a [named byte view](running-compiler.md#reborrowing-bytes-through-a-view) or a [view stored in a field](running-compiler.md#borrowing-directly-from-a-field), the standard [`lookup`](running-compiler.md#looking-up-a-vector-element) borrows just the byte at the known `Fin` position. The checker holds that loan while checking the index expression. Other child views may cover disjoint bytes. A whole-vector match, a call that requires the whole vector and a function that merely shares the name `lookup` cannot use this permission. The checker tracks the ranges of [individual record fields](running-compiler.md#moving-a-byte-view-out-of-a-record). A closure can still keep the whole source borrowed.

A retained loan covers the extent its parameter borrows, unless `narrowed` gives a range inside it. The producer proves that the narrowed range lies inside the borrowed one. For example, a caller can ask a function to fill the first two bytes of an eight-byte exclusive borrow and return a shared view of those two. The caller can write the other six while the view lives. Here the requested count is an input. This contract has no position for a count learned only from the result.

In the [compiler example](running-compiler.md#returning-a-smaller-byte-range), the producer must return a view of the declared source with enough access for the result. The prototype checks containment at each call using the actual offsets and counts. Each byte view comes from one whole vector or one byte range. The function can return it directly or in [a standard `Result` or `Option`](running-compiler.md#saving-a-result-that-holds-a-byte-view). The checker rejects a smaller range if it cannot establish the bounds. A match that chooses a function must agree on which arguments specify the returned range, even when both functions have the same type.

`until` says when a retained loan ends. A `Release` loan ends when the caller releases the result. A `Completion` loan belongs to a started operation. It ends when the operation completes or [confirms its cancellation](region-borrows.md#when-a-pending-operation-releases-a-borrow). Dropping the handle first leaves the loan with the executor. `keeps` lists moved parameters that stay with the caller on that path, as when a failed reserve returns without taking the buffer.

#### Keeping an owner on one outcome

In a [fallible transfer](running-compiler.md#recovering-a-handle-after-failure), the caller gives up access when it supplies the `Move` argument. Each outcome must account for the grant exactly once. The standard `Result` and `Option` families associate the first outcome with `Ok` or `Some` and the second with `Err` or `None`.

| Outcome | What the producer must establish | What a consuming match gives the caller |
| --- | --- | --- |
| The argument position appears in `keeps` | The original parameter still owns the grant. The payload, if any, is a copied scalar. | Access through the binding or field that supplied the argument. |
| The argument position is absent from `keeps` | The payload owns the grant. Its type converts to the argument type, or it is the standard `Result H H` when the argument has type `H` and both inner payloads own that grant. | Ownership through the payload binding. The original binding or field stays moved. |

The checker validates the two outcomes before specialization. For example, in `Result U32 U32` an error number and an owned handle can have the same type. Only the contract and the checked uses tell the caller where the grant went. A function can also return an owner in either payload of `Result H H` with both `keeps` lists empty.

The same accounting applies to `Option (Result H H)`: `None` can keep the original `H`, while `Some` transfers it through either `Ok` or `Err`. The inner family must be the standard `Result` with both payload types converting to `H`. Neither inner branch can keep the original binding under this contract. A consuming match on `Some` must inspect its `Result` to recover the owner. The [producer and client](running-compiler.md#returning-an-owner-through-a-nested-result) exercise all three paths. A nested branch that returns a fresh `H` while leaving the input behind fails the ordinary owner join.

When one arm constructs `Ok h` and another constructs `Err 7`, the checker records where the owner went as it joins the arms. The same rule applies when one arm returns `Ok p.left` and another leaves that field in place. Rebuilding a result to change a scalar error preserves the field that the caller can recover. The producer can save the result in a local binding before returning it. Moving the result moves the obligation too. A partial call that already took the owner can run only once. When an outcome promises to leave the owner with the caller, the checker records the original binding and any [field keys](owned-fields.md#moving-one-field-of-a-record). Rebinding the result preserves that identity. Moving the handle to a new local before forwarding a fallible call cannot justify a promise about the original parameter.

The prototype accepts one moved argument and at most one outcome that keeps it. That outcome lists the position once. Supply a named binding, an independently owned field of a named record or a [lexical default](#registering-an-owned-handle-as-a-default). The root binding must stay in scope through the match. Bind a temporary first. A wrapper can forward a checked result if it preserves the original binding. These transfers cannot also retain loans. Discarding an unresolved result would require [cleanup](#scope-exit-cleanup).

#### Returning an owner in a field

`Use.Into k` moves one argument into the field with key `k` in the returned record. Like `Use.Move`, it takes ownership when the caller supplies that argument. The [pair example](running-compiler.md#returning-several-owners) uses this contract to give each handle its own destination.

For this form of `Contract.Publish`, check the following conditions.

- Each destination reduces to a concrete `Sym`. The keys must be distinct after reduction. Together they name exactly the fields of the structural or nominal result record.
- The type of each destination must convert to its argument type. The prototype compares these types under the static parameters. Each destination must be independent of the other result fields. Other parameters may be copied or borrowed for the call.
- Every returning path must put the original grant in the promised field. The checker rejects a copy of the handle’s number, a swap of two arguments of the same type, or a closure in place of the owner.
- The result carries the owners independently. This contract cannot also promise a whole-record transfer or require an intact record for cleanup. The current form has no callbacks, retained loans, or transfers conditional on failure. Both outcomes have empty `retains` and `keeps` lists.

A caller can [move one field](owned-fields.md#moving-one-field-of-a-record) and keep using the others. It must account for every remaining owner. If a parameter accepts one opaque owner of the same record type, its body needs a checked split to obtain independent field grants. A matching type alone gives no such permission.

#### When a callback takes a function

Suppose `scoped body` calls `body log`, passing its own logging function. Let `c : Callback` describe how `scoped` calls parameter 0, and let `s : Supplied` describe the function it supplies at argument 0 of that call. If `log` invokes no callback, the complete list for `scoped` is

```sigmal
Entries.Calls c
    (Entries.Offers s Entries.NoCallbacks Entries.NoFunctions)
    Entries.NoCallbacks
```

The second argument of `Calls` lists the functions passed to the callback. The second argument of `Offers` lists the callbacks the supplied function may invoke. Each third argument continues the current list. In the example, replacing the inner `NoCallbacks` with `NoFunctions` fails at the role index.

This encoding keeps the [recursive fields](core/kernel-inductives.md#checking-a-directly-recursive-declaration) direct. Defining `Callback` with a field of type `List Supplied` and `Supplied` with a field of type `List Callback` would require mutual recursion. Here `r` is an index because the constructors fix it to different roles. The implicit brand is uniform. The [Agda example](../examples/CallbackEntries.agda) counts one top-level entry and two entries in all.

Give one `Calls` entry for each function parameter the callee may invoke. Within that entry, give each supplied function position one `Offers` entry. Count positions from zero in the corresponding parameter list. Reject duplicate positions at any depth. If two offers disagree about whether `log` can run twice, choosing the first one would make the caller’s permissions depend on their order.

`supplies` records how the callee passes each argument. Give one `from` entry per argument. A `Some` names a parameter of the enclosing function. Use `None` when there is no such source, as for a local logging function. For an argument supplied by `Copy`, `Some p` means the producer forwards the value of its own `Copy` parameter `p` unchanged on every invocation. Use `None` for a computed count or an offset that varies between calls. Check all positions against the corresponding arity. The producer must justify every invocation with the same entry, including permission to use all the arguments together. Listing one owner twice cannot authorize two overlapping exclusive borrows.

Check the actual function against what the callee supplies. A moved argument permits a move or a borrow. A borrowed argument permits the same or weaker access within the granted range. If `body` runs its argument 0, look up the offer at position 0. Now `body` supplies the arguments and `log` is the function that needs permission to use them. A missing offer fails. The roles switch at each step, and each comparison descends into the two finite lists.

#### When a callback returns a borrowed value

Suppose `keep start buffer` returns the ticket from `start buffer`. The device can still write after the caller drops that ticket. If `keep` reports that its exclusive loan ends on release, the caller can free the buffer too soon. The reverse error matters too. A reusable view may still reach the buffer after the device finishes. The [two-read example](region-borrows.md#two-reads-into-the-same-byte) uses both end conditions.

The callback entry’s `retains` field tells the checker how to compare the contracts.

| Entry | What must hold |
| --- | --- |
| `Never` | Neither callback outcome retains a loan. |
| `Released` | The callee ends every retained loan before it returns. Releasing a view discharges a `Release` loan. Dropping a ticket cannot discharge a `Completion` loan. |
| `Kept` | Each supplied borrow names a source in `from`. Both callee outcomes retain that source with at least the supplied access over the supplied range. |

For `Kept`, check every loan the actual callback can return on success or failure. The callee must have lent that argument to the callback. Passing an owner by move gives no source for a loan on the caller’s result. The callee can handle a callback error and return success or fail after a successful callback. Check both callee outcomes in either case.

In each outcome, one loan must cover the source, access and range together and have the same `until`. Suppose the result holds an exclusive `Release` loan and a shared `Completion` loan. Dropping it leaves only the shared loan. That would allow the caller to read the buffer while the device is still writing.

Apply this check again at each nested call, using the contract of the function that makes that call. The producer must justify each invocation against all loans still live from earlier calls. If one ticket covers several requests, completion must establish that all of them have stopped accessing the borrowed storage. [Pending operations](region-borrows.md#when-a-pending-operation-releases-a-borrow)

#### Keeping the range lent to a callback

Suppose `keep view buffer base size count start` borrows `size` bytes at `base` exclusively. It calls `view buffer start count` with shared access and keeps that view on either exit. The caller can then write the other bytes in the original range.

Positions are local to each signature. The callback describes its range as `Bytes 1 2`. Its `from` entries name positions 1, 5 and 4 of `keep`. Both results of `keep` therefore retain a shared loan from position 1 narrowed to `Bytes 5 4`. With `base = 0`, `size = 8`, `count = 3` and `start = 2`, the view covers `[2,5)`. Writes to `[0,2)` and `[5,8)` pass. Writing byte 4 must wait for release.

To justify that substitution, check that every call forwards the same storage, the same [byte origin](region-borrows.md#deciding-whether-two-ranges-share-a-byte) and the two copied numbers unchanged. The producer must also prove that the supplied range fits the original borrow. A view starting at a different base can give the same offset a different meaning. For example, offset 2 in a view based at byte 5 denotes byte 7. The direct substitution fails for that view. A producer can instead retain the entire original borrow or provide separate evidence of coverage.

#### Permission to invoke a callback

The checked interface records the use of the function itself alongside the contract for its arguments and captures. A supplied function carries this use in `invoke`. It must be a borrow of the whole function or a move. Infer it from the [uses of the captures in the body](owned-fields.md#capturing-one-owned-field-in-a-closure), including calls through a captured function. The callee must receive enough authority to make that use.

| Body | Required use of the function | Can it run again? |
| --- | --- | --- |
| Reads a captured setting | `Use.Borrow Access.Shared Extent.Whole` | Yes |
| Writes to an exclusively borrowed log | `Use.Borrow Access.Exclusive Extent.Whole` | Once the previous exclusive use ends |
| Gives away its captured handle | `Use.Move` | No |

A shared borrow of the second function cannot authorize a write. If the callee borrows it exclusively, the caller checks for conflicting aliases throughout the call and for as long as the result holds that loan.

Set `repeats` when the callee may invoke the same callback more than once. If each invocation supplies a consuming function, the producer must have a live owner to transfer each time. Each invocation uses the function as described above. A callee can take ownership of a logger and borrow it exclusively for each of two successive calls. Invoking a closure that gives away its handle consumes the closure, so a second call fails. Even one call requires the callee to take ownership. Otherwise the caller could lend the same closure for another call after the first loan ended.

On a path that returns the original closure through `keeps`, the producer must still own it intact. Calling a consuming closure spends it even if that call returns an error. If the callee neither invokes nor returns an owned closure, its captures follow the usual [cleanup rules](#scope-exit-cleanup).

#### Registering a contract

A producer attaches a contract with a [default registration](core/lexical-defaults.md#lexical-defaults). Suppose the unit has already defined `deferWrite : ByteRef -> WriteAction`. The following contract says that the function borrows its argument exclusively and the resulting action holds the loan until release.

Checking a type expression does not spend or borrow authority from the enclosing function. A contract registered inside that expression establishes its own checked usage.

```sigmal
_ (Contract 0 (ByteRef -> WriteAction) deferWrite) =
    Contract.Publish 0 (ByteRef -> WriteAction) deferWrite
        (List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use))
        &{ retains = List.Cons Loan
               &{ from = 0; access = Access.Exclusive; until = Until.Release;
                  narrowed = Option.None Extent; } (List.Nil Loan);
           keeps = List.Nil Nat; }
        &{ retains = List.Nil Loan; keeps = List.Nil Nat; }
        Entries.NoCallbacks;
```

This is the intended contract shape. The current Rust checker accepts a direct retained view at the borrowed argument's type and a [record of direct loan and copied fields](running-compiler.md#holding-a-loan-in-a-record-result) at another type. A record result keeps the whole borrowed extent; a narrowed byte loan in that shape is rejected. The checker handles supported `Result` and `Option` payloads separately. The record example establishes a `Release` loan, but it does not implement a deferred write or publish a callable action. The checker still rejects `Until.Completion` loans: a pending loan must survive release of the ticket and needs checked evidence of completion before the source can be used again.

Two functions that convert to each other at the same type also give convertible contract types. Registering both in one scope would violate the [duplicate default rule](core/lexical-defaults.md#lexical-defaults). The ownership checker still needs the link to the checked declaration.

- At registration the producer checks the function body against the contract. A contract must also be well formed. A result can retain only a parameter the call borrows, with no more access than the borrow. An outcome can keep only a parameter the call moves. A byte range names two copied parameters.
- A unit that returns the function publishes the registered value as a closed term of type `Contract u A f` alongside its invocation and capture information.
- A call uses the contract of the checked declaration. A transparent alias or re-export preserves that link. A registration for a function defined elsewhere must convert to the published contract. A function with no contract accepts no noncopyable argument from safe code.

A value of type `Contract u A f` therefore grants no authority by itself. Anyone can construct one. Only the registration checked against the body, or a [trusted boundary](#what-a-safe-interface-must-preserve) for a body the checker cannot see, makes it the contract of `f`.

#### Checking callers

The [Rust model](../examples/usage-contracts.rs) covers callbacks and stores the lists as vectors. The [compiler tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/ownership.rs) cover `Into` on direct calls and partial applications. A contract’s `callbacks` holds its `Calls` entries. A callback’s `functions` holds its `Offers` entries, each with a nested contract. The model checks positions and use modes on supplied contracts. It assumes the producer has checked the body. For a callback’s byte ranges it recognizes containment in a whole argument or an identical range.

For `Kept`, the model checks each exit independently. It accepts a loan covering the whole borrow or [the exact interval passed to the callback](#keeping-the-range-lent-to-a-callback). Success can retain the interval and failure the whole borrow. The model checks the forwarded positions and assumes the producer proved the storage and offset conditions. Equal numbers in one call cannot justify a different mapping. A callback that keeps only one byte of an eight-byte argument still needs coverage for all eight bytes it was offered.

For `Released`, the model accepts only loans that end on release. The entry alone gives no evidence that the callee waits for a device to stop. A [checked adapter](#waiting-before-returning-a-view) can wait for completion or confirmed cancellation before returning to the callee.

Run `rustc --edition=2021 --test usage-contracts.rs -o check-usage` and `./check-usage` from a copy of the fixture.

| Call | Caller’s permissions |
| --- | --- |
| Defer a write, then move the action to another binding | The exclusive loan lasts until the action is released. A write through the owner fails while either binding holds the loan. |
| Take a shared view from one of two possible owners | Both owners stay in place until release. A view that names only one source leaves the other free. |
| Fill up to eight bytes and keep a view of the first two | A write to the other six passes. A write to byte 1 fails until release. Keeping nine bytes fails. Keeping zero leaves all eight bytes writable. |
| Start a write of bytes 0 through 3 | A write to byte 3 fails even after the handle is dropped, until the operation completes. A write to byte 4 passes. A failed start retains nothing. |
| Reserve space and keep the buffer only on failure | The caller can use the original buffer on the failure path. After the two outcomes join, it counts as moved. |

Suppose a caller already holds a shared view of byte 1. An exclusive loan of zero bytes at a valid offset `i` passes even when the checker cannot compute `i`. For a one-byte loan there, the caller must rule out `i = 1`. The model recognizes a zero count supplied as a numeral. If both ranges could be nonempty and either loan is exclusive, the model needs a [proof of disjointness](region-borrows.md#deciding-whether-two-ranges-share-a-byte) when the bounds are unknown.

A [quoted identifier](core/source-tokens.md#quoted-identifiers) can name a binding with the text `0`. Suppose a shared view starts at byte zero and its count comes from the parameter `` `0` ``. The caller needs evidence before writing byte zero, since that count could be positive. With the literal `0` as the count, the view is empty. The distinction also applies when a callback returns the view. If a handle has the name `` `0` ``, moving it twice fails just as it would for `h`.

The model represents a resolved binding and a known number separately. A known number can supply a copied or static argument. For moves and borrows, the model expects the caller to give any temporary a binding so it can track ownership.

For an [immediate borrow of part of an allocation](#checking-the-actual-sources-at-a-call), the model takes the live owner, base and length as `Arg::Window`. The caller establishes permission and bounds for that part. The window has a concrete base and length. A local request can use [a symbolic start or count](#checking-symbolic-byte-offsets). For a [separately bound view](#borrowing-through-two-named-views), the model also checks the window against the loan held by that binding.

The model keeps the owner live until the loan ends, even for a zero-byte view. It also conservatively rejects an exclusive borrow of the whole owner during that time. Dropping a ticket for a pending operation leaves its loan with the executor until completion or confirmed cancellation.

The model assumes the caller has checked that the borrowed range fits its owner. It checks containment of a retained range when it knows all four endpoints. For example, an empty view of `[2,10)` may start at 2 or 10. Starting it at 1 or 11 fails. When only the lengths are known, retaining three bytes from a loan of two still fails. If the original loan is empty, the model requires a known zero count for the retained range. It relies on the producer’s containment proof for any remaining bounds.

Use `narrowed = Option.None Extent` to retain the entire range the call borrowed. For a `Bytes` parameter, the model rejects `Option.Some Extent Extent.Whole` on both the success and failure paths. It lacks the owner’s size, so it cannot establish that the loan covers the whole argument.

The [`twice` example](#a-callback-with-the-right-type-and-the-wrong-permissions) runs its callback twice on a shared borrow. `inspect` passes. `consume` needs a move, `stash` retains a loan, and `fire` can run only once, so each fails. A callee that takes `fire` and runs it once passes. The caller can no longer run `fire` after either outcome. A callee that moves the handle into its callback can accept either `inspect` or `consume`. The caller loses the handle in both cases.

With `Kept`, passing either `stash` or `inspect` to `keep` leaves the handle borrowed by the result. Dropping the loan on failure would break that contract. With `Released`, `measure` can run `stash` and release its view before returning. The caller can then move the handle. In a nested call, `scoped` passes `log` to `work`, which passes `tap` to `log`. Calling `tap` needs exclusive access. Even if `work` offers that access, `log` must take it to run `tap`.

#### Checking symbolic byte offsets

A caller asks for `n` bytes at offset `i` in a five-byte window. Even if the caller knows that the request misses every other loan, it must still establish `i + n ≤ 5`. When `n = 0`, this checks whether the empty interval starts in the window or at its end.

The [caller model](../examples/usage-contracts.rs) checks the sum directly for numerals. Otherwise it looks up a checked bound for that start, count and window length. The caller supplies these arithmetic facts using resolved bindings. A fact about `i` and `n` in a five-byte window applies at any base, provided the window itself fits. A four-byte window needs its own bound.

Now take two such windows in one allocation. A shared loan covers one byte at local offset `i` in the first. A write needs one byte at local offset `j` in the second.

- With the same base, a proof that the two local ranges are disjoint suffices. [Adding the same base](../examples/ViewOffsets.agda) preserves and reflects overlap.
- With bases 3 and 5, the caller needs evidence about `3 + i` and `5 + j`. The choices `i = 4` and `j = 2` satisfy both bounds and designate byte 7 twice.

The model records the base with each symbolic range, including a narrower loan retained only on failure. It cancels a common base when comparing two symbolic ranges. Otherwise it looks for evidence about the exact translated pair. At a branch join, only facts established on both paths survive.

#### Reborrowing at a symbolic offset

Suppose a view holds a loan on one byte at `3 + i`. The caller knows the view contains that byte. It can lend local byte 0 to a child without computing `i`. The child borrows from the view. A write through the original allocation must still avoid `3 + i`, even while the child is live.

Now suppose the loan covers `n` bytes at `i` in a five-byte window. The proof of `i + n ≤ 5` admits the original loan. It says nothing about whether the view has three bytes. To lend two bytes starting at local offset 1, the caller first proves that the window `[1,3)` fits the actual view. The fixture also checks `1 + 2 ≤ n` for the retained loan. It uses the same checked inequalities as for direct borrows, with the resolved count as the upper bound. The empty window `[0,0)` fits every count. An empty window starting at 1 still needs a bound.

A [view with several possible sources](#lending-bytes-from-a-view-with-either-source) needs this check for each retained loan. If the counts are `n` and `m`, a bound on either one alone leaves the other unchecked.

#### Waiting before returning a view

A ticket can give its holder a shared view of a buffer while a device still reads that buffer. This gives the ticket two loans from the same source. The device needs one until completion. The reader needs the other until release.

Consider an adapter for one known operation. On either success or failure the operation gives the adapter a ticket it can wait on. The adapter cannot handle a failure that leaves work pending but returns only an error with no way to wait.

The callback’s effects must permit a blocking wait. Assume the adapter cannot be abandoned during that wait. Each return from the wait confirms that all operations on that ticket have finished or [acknowledged cancellation](region-borrows.md#when-a-pending-operation-releases-a-borrow). A timeout gives no such guarantee. Progress depends on the executor. Blocking its only completion thread could prevent the wait from ever returning.

| What the adapter does | What survives the return |
| --- | --- |
| Waits and returns the ticket as a view | The view retains the `Release` loan. |
| Waits and drops the ticket before returning an error | Neither loan remains. |
| Drops the ticket before confirmation | The executor still holds the `Completion` loan. The adapter cannot publish a plain error with no outstanding access. |
| Confirms a different reader’s completion and returns the original ticket | Both original loans remain. |

The [Rust example](../examples/usage-contracts.rs) models this adapter’s body directly. It derives the success contract from the first row and the failure contract from the second. It starts with another shared reader to check that the adapter can run with only shared access. At each exit the input and that reader must still be live. The adapter accounts for the result’s loans, preserves the original reader’s loan and leaves no other loans or live local tickets. `complete` records the executor’s confirmation for a particular ticket. The model cannot produce that confirmation itself.

A caller that releases the returned view can use the adapter under `Released`. The same adapter fails under `Never` because its success result still holds a view. Passing the original operation directly fails under `Released` because the caller has no evidence of a wait. Checking a generic wrapper that waits for an arbitrary callback would also require a way to establish that each relevant outcome supplies an awaitable result.

#### Branches, loops, and closures

At a join, keep the permissions both paths establish and the outstanding obligations of either path. Match bindings by resolved identity. Two local variables with the same spelling in separate arms remain separate.

| At the end of the arms | After the join |
| --- | --- |
| One path moved a handle | The continuation cannot use that binding. |
| Only one path established copyability, a bound, or disjointness | The continuation needs its own evidence to rely on that fact. |
| A returned view borrows `a` on one path and `b` on the other | Both owners stay lent, as in an [either-source contract](#a-shared-view-with-either-of-two-sources). |
| A local view leaves scope in one arm | End its release loan when the view is released. |
| A local handle to a pending write leaves scope in one arm | The executor keeps the loan. The storage must stay live. |

The [Rust compiler](running-compiler.md#transferring-a-handle-through-a-match) checks each arm from the permissions left after reading the scrutinee. An empty elimination contributes no returning path. If one arm transfers an exclusive view and the other lets it go, the continuation loses access through the original binding. To use that binding again, pass a reborrow and let the child loan end first. It rejects a move on just one path where the other path would still owe cleanup. A recursive call on a checked child uses the same contract that the producer must establish for the whole body.

A callback selected by a branch needs a contract justified on both paths. In the [Rust model](../examples/usage-contracts.rs), only identical contracts with the same invocation use survive the join. If one alternative spends a capture, selecting the other arm’s shared borrow would let the caller spend that capture twice. Losing the common contract leaves the captures’ loans and cleanup obligations intact. A producer can check a wrapper on each path against a common contract.

Completing an operation on just one path leaves a possible pending use. The model tracks live handles individually and groups abandoned operations. It releases the group only when the target establishes [quiescence for the entire group](region-borrows.md#when-a-pending-operation-releases-a-borrow). A real executor can keep the individual requests and release each loan as its request completes.

For a loop, begin with the entry state. Check the body, join the state before the iteration with the state after it, and repeat until the join leaves the state unchanged. The body must check in that state. Compare the entire state, including copy permissions, proofs of bounds and disjointness, and callback contracts. Losing a callback contract alone can make the next iteration fail. The model uses a fixed set of binding and range identities. A [local offset can change on each pass](#when-a-byte-offset-leaves-scope). Permissions can only disappear, and the set of possible loans is finite. Moving an outer owner fails on the second pass, as does starting an exclusive pending write on the same bytes each time. Shared pending reads can coexist, and the owner stays lent after the loop.

The model can follow [a view into a closure](owned-fields.md#when-a-returned-closure-holds-a-loan) because it knows which value receives the view. For an ordinary call, `keeps` leaves a moved parameter and its loans with the caller on the specified outcome. If the callee takes a ticket, the model transfers the pending loan to the executor. The model rejects moving a view away from the caller or copying it into a call when it cannot track the destination of its loans. A general checker needs the callee’s checked account of where those loans go.

The [capture rules](owned-fields.md#capturing-one-owned-field-in-a-closure) take the strongest use of each binding in the body. A use in a type needs no capture. A copyable binding can be copied. Other uses require a shared borrow, an exclusive borrow, or a move. Returning a closure cannot silently turn a borrow into a move. Capture stops at a record field. To capture only part of a buffer, [split the owner](machine-and-memory.md#checked-ranges-and-disjoint-subregions) first.

In the model, a closure that writes to `log` holds it exclusively, even under a new name. Two closures that only read it can coexist. A third that writes then fails. A closure that gives away `key` can run only once.

#### When a byte offset leaves scope

Each iteration of a loop writes byte `j`, starts a shared device read of byte `i` and drops the ticket. The loop establishes `i ≠ j` on every pass. Can the next write proceed while the first read is pending?

| Iteration | Read position `i` | Write position `j` | What can happen |
| --- | --- | --- | --- |
| First | 0 | 1 | The write finishes and the device starts reading byte 0. |
| Second | 1 | 0 | The write would touch the byte the device may still be reading. |

The proof compares two positions from the *same* iteration. The second write needs a comparison with the *previous* read or evidence that the read has finished. The [pending loan](region-borrows.md#when-a-pending-operation-releases-a-borrow) survives the ticket.

At a join, the [Rust fixture](../examples/usage-contracts.rs) keeps each outstanding loan. If its offset or count leaves scope, the fixture forgets where the loan lies. It also discards arithmetic facts that mention bindings no longer in scope. Reusing the same local name cannot restore those facts.

For a loan at an unknown location, the fixture assumes overlap with any other potentially nonempty byte range of the same owner. A conflict requires at least one exclusive access. A known zero count still rules out overlap without releasing the owner. If the offset and count come from immutable bindings outside the loop, the caller can still prove disjointness.

The same rule applies to a returned view. Suppose the offset was local to one branch but the caller knows the result has one byte. The retained count still lets the caller [lend that byte through the view](#reborrowing-at-a-symbolic-offset). If the count itself leaves scope later, the fixture forgets it too. Once locations are unknown, several loans can look identical. The fixture cannot justify an exclusive reborrow from that information alone.

### Re-exporting an owner or a shared view

Suppose two units both export the identity function `\ (h : H) -> H = h` on a noncopyable handle. One unit accepts ownership and returns it. The result holds the same grant and owes any close that the caller owed. The other unit accepts a shared loan and returns a view under that loan. The caller keeps the owner, and the result can be used only while its source grant is live.

A third unit can forward either function with `\ (h : H) -> H = .access h`. Check the call to `.access` against the dependency’s published contract at the original call site. The kernel may unfold the body when checking conversion. The forwarding function can promise ownership if it receives and returns the grant. It can promise a shared view if the dependency accepts the borrow and returns a view of the promised input. Changing the dependency can invalidate the wrapper’s contract even when both versions reduce to the same identity function.

Here `.forward` is that checked wrapper, `h` is the caller’s owner, `pass` takes exclusive ownership and returns it, and `tag` reads a handle and returns a copyable value. Each row starts with a fresh owner.

| Caller expression | Ownership contract | Shared-view contract |
| --- | --- | --- |
| `pass (.forward h)` | Transfers the returned owner. | Fails because the result grants only shared access. |
| `{ t = { v = .forward h; seen = tag h; tag v }; pass h }` | Fails at `tag h` because `v` owns the grant. | Both reads succeed. Only a copyable tag leaves the inner scope, so the caller can move `h`. |
| `{ v = .forward h; u = pass h; tag v }` | Fails at the second move from `h`. | Fails at `pass h` because the later read through `v` still needs the loan. |
| `{ local = pass h; .forward local }` | The result carries the local owner out of scope. | The returned view would outlive its local owner. |

The fixture checks the producer, the forwarding unit, and each caller with the same ordinary core typing rules. It also checks the two reduction steps that turn the wrapper back into the identity function. Its shared views have explicit scopes, and the conflicting move above has a later use of the view. [Agda fixture](../examples/HandleTransfer.agda)

#### Checking the forwarding chain from source

The [producer](../examples/handle-access.sigmal) takes its handle type explicitly. The [wrapper](../examples/handle-forward.sigmal) takes the producer’s function as `access`. The [client](../examples/handle-client.sigmal) takes the wrapper as `forward`. Supplying these dependencies as parameters lets the fixture check three complete units with the existing [source reader](core/kernel.md#reading-the-proof-from-sigmal-source).

```sigmal
{{#include ../examples/handle-access.sigmal}}
```

```sigmal
{{#include ../examples/handle-forward.sigmal}}
```

```sigmal
{{#include ../examples/handle-client.sigmal}}
```

Run `sh book/src/examples/check-identity-source.sh` from the repository root. The [script](../examples/check-identity-source.sh) checks each complete unit against its expected type, then checks how its body uses the parameters. It supplies the same `H` at each step. The client context includes `tag` so the same context also works for the inspection example above.

The script also checks a client that returns `forward h` directly. If `access` transfers the grant, the wrapper must return the owner to satisfy the ownership contract. If `access` lends a shared view, the wrapper can return that view. The check rejects both attempts to advertise the opposite contract.

The original client’s `pass (forward h)` has type `H` in both cases. Only the owner can pass the usage check at `pass`. Changing the wrapper body to `access (access h)` transfers the same grant twice in succession under the owning contract. Changing it to `access access` fails ordinary typing.

A wrapper must also name the right source. Consider a producer with an outer view and a parameter `h` of the same type.

```sigmal
forward = \ (H : $ { 0 }) (outer : H) (h : H) -> H = outer;
forward
```

The source reader and core checker accept the unit. After the caller supplies `H` and `outer`, the remaining function has type `H -> H`. The result comes from `outer`. A promise that it comes from `h` must hold even when those two views have different owners. The [usage check](../examples/HandleTransfer.agda) records which binding supplies the returned view. Saving `outer` in a local binding and returning that binding still names `outer`. Saving it and returning `h` passes.

#### Lending a view again

Suppose `forward` returns a shared view of the grant supplied by its argument. The caller tries to move `h` while the second view is live.

```sigmal
v = forward h;
r = forward v;
u = pass h;
tag r
```

The [Agda check](../examples/HandleTransfer.agda) rejects the move into `u`. If only `tag r` leaves the views’ scope, the caller can then move `h`. What if the caller returns `r` itself?

The caller checks the source named by the second call’s usage contract. The ordinary type `H -> H` alone cannot determine the lifetime.

| Source of `r` | Can `r` outlive the binding `v`? |
| --- | --- |
| The grant already held through `v` | Yes, while the original grant from `h` stays live. |
| The local handle `v` itself | No. A live child still needs that handle. |

In the Agda example, `forward` preserves the supplied grant. The checker follows `r` to `v` and then to `h`. The caller can return `r` from the inner scope while keeping `h` borrowed.

The [Rust caller model](../examples/usage-contracts.rs) checks the second case by taking a loan on the binding `v`. The caller can release `r`, release `v`, then move `h`. If one branch returns a child of its local `v`, the join fails even if the other branch borrows directly from `h`. A [pending read](region-borrows.md#when-a-pending-operation-releases-a-borrow) through `v` also blocks scope exit. Returning `v` itself under the name `r` passes because that move carries the existing loan on `h`.

#### Returning an action that holds a loan

Suppose `h` owns an idle [write action](region-borrows.md#moving-and-running-a-borrowed-action) that borrows a byte exclusively. The client now returns `forward h` directly. Who can release the byte?

| Contract | Who owns the action after the call? | What happens when the result is released? |
| --- | --- | --- |
| Return the same owner | The result owns the action and holds its loan. | Releasing the action ends the loan. |
| Return a shared view | The caller still owns the action. The view prevents the caller from releasing it. | The caller can release the action. Until then the byte remains borrowed. |

The [source check](#checking-the-forwarding-chain-from-source) distinguishes the two results for one abstract grant. The [Rust model](../examples/usage-contracts.rs) checks the byte loan when a caller releases a view or [moves the action between runs](region-borrows.md#two-reads-into-the-same-byte). A binding move gives the loan a known destination. A function taking its argument by `Move` could store it elsewhere, so the model refuses that call. How a general interface promises to return the same owner with its loans remains open.

### Following a returned loan through a wrapper

Suppose `.Views` has two fields, `left` and `right`, both of ordinary type `.H`. A producer exports `\ (p : .Views) -> .H = p.left` as `.pick`. Its safe interface takes the pair by value with a shared view in each field. The two views may refer to different owners or to the same owner. The result borrows from the left field, and the call retains no other access. A second unit exports the following function as `.swapped`.

```sigmal
\ (p : .Views) -> .H = .pick (&{ left = p.right; right = p.left; })
```

The wrapper passes `p.right` as the left field of the argument to `.pick`. Its returned view therefore borrows from `p.right`. Check the wrapper’s published contract by following the actual argument at the call. Advertising a result borrowed only from `p.left` fails for independent owners, even though both projections have type `H`. A client can use the checked contract without unfolding either function.

Let `lend` borrow an owner and return a shared view. Start with two independent owners `a` and `b` and no other loans. The caller passes both views in a temporary record.

```sigmal
v = .swapped (&{ left = lend a; right = lend b; });
&{ owner = pass a; mark = tag v; }
```

With the precise result contract, only `v` retains a loan after the call, and its source is `b`. The caller can move `a` and then read `v`. Changing the move to `pass b` fails because `tag v` still needs the loan. Changing just the right initializer to `lend a` also makes the original move fail. Both shared loans can coexist during that call, and the result still borrows from `a`.

### A shared view with either of two sources

A safe interface may promise that a returned shared view comes from either input and keep the choice private. The producer must establish on every returning path that the view borrows within one of the two declared input grants and ranges. A wrapper whose result always comes from its right input can publish this less precise contract. A wrapper checking a call with only the either-source contract needs further evidence to promise the right input alone.

In the [compiler example](running-compiler.md#checking-a-view-with-two-possible-sources), the result is a single shared view. Its success outcome lists one whole shared loan for each possible source in `retains`. The two arms return views of different inputs, so omitting either entry would make the producer fail its contract. A producer that always returned the first input could still list both. A wrapper can narrow that set only when its actual arguments justify the narrower claim.

At the call, substitute the actual sources for the two formal inputs. While the view can still be used, keep both possible owners live and preserve shared access to both advertised ranges. Shared reads remain valid. Moving an owner with `pass`, closing it, or writing bytes covered by either possible loan would conflict. If both fields borrow the same range of one grant, there is only one source to protect. Equal bytes in separate grants still give two possible sources. The result gives its caller one shared view.

Substitution also applies when one input is itself a returned view. If the left input can borrow from `a` or `b` and the right input borrows from `c`, a caller must keep all three possible owners live. A result that might borrow a block-local owner cannot escape its scope, even on a run where the function selected the outer owner.

For example, suppose `.larger` takes the same pair, returns a view of the larger byte, and publishes the either-source contract. Substituting `.larger` for `.swapped` in the previous caller makes `pass a` fail. The same happens with `pass b`. A caller that only needs the byte can finish reading before moving either owner.

```sigmal
mark = {
    v = .larger (&{ left = lend a; right = lend b; });
    tag v
};
&{ left = pass a; right = pass b; mark = mark; }
```

Here only a copyable tag leaves the block. If a copy of the view or a pending operation can still access it, both possible sources remain subject to the loan. [Borrows in deferred computations](region-borrows.md#borrows-in-deferred-computations)

The [Rust fixture](../examples/returned-view.txt) compiles the producer, wrapper, and caller as separate crates. It checks both choices of byte and the moves a caller can make under each signature. The Rust lifetimes bound how long the reference can be used. To establish the Sigmal source guarantee, the producer must also account for the reference itself. Returning a reference to an unrelated static byte would satisfy the lifetime bound and violate the advertised sources. Run the fixture from a scratch directory.

```sh
split-file returned-view.txt cases
(cd cases && sh check.sh)
```

#### Checking the actual sources at a call

A wrapper can promise a result borrowed from its left input when it supplies that shared view for *both* arguments to an imported chooser. Either returning path then leads to the same input. A caller may move the independent right owner once its temporary loan ends, even while it still uses the result. Changing the chooser’s second argument to `p.right` invalidates this promise for arbitrary inputs. The Rust fixture above checks both versions.

```sigmal
\ (p : .Views) -> .H = .larger (&{ left = p.left; right = p.left; })
```

Keep each possible source together with its byte range. For example, suppose the caller lends one byte from each of two RAM views to the chooser. Assume the result accounts for everything the chooser retains after the call. The caller holds the right to write disjoint subranges, and each proposed write borrows exactly one byte. The offsets below count bytes from the start of the indicated backing allocation.

| Possible sources of the returned view | Proposed write | While the view is live |
| --- | --- | --- |
| `A[1,2)` or `B[5,6)`, with distinct allocations | `A[5,6)` | Allowed. Only the second source covers offset 5, and it belongs to `B`. |
| The same two sources | `A[1,2)` or `B[5,6)` | Each write conflicts with a possible result. |
| `A[1,2)` or `A[5,6)` | `A[5,6)` | Rejected. Both arguments now refer to the same allocation. |
| The same two ranges of `A` | `A[3,4)` | Allowed. Neither possible result covers byte 3. |

A wrapper can carry the chooser’s source guarantee across the call. To justify a write, establish disjointness at the actual arguments or supply evidence that the call preserves an earlier disjointness proof. Two parameter names cannot establish distinct storage. Translate each view’s local offsets before comparing ranges. A view based at byte 4 of `A` lends `A[5,6)` when it lends its local byte 1. A write that takes an exclusive loan of the whole allocation would conflict even if it ultimately stores only to byte 3. [Checking byte ranges](region-borrows.md#deciding-whether-two-ranges-share-a-byte) · [Permissions on a reborrow](region-borrows.md#reborrowing-a-range)

The [Rust caller model](../examples/usage-contracts.rs) checks all four rows with a single offset argument shared by both parameters. The caller lends two four-byte ranges directly from their owners. Both parameters use local offset 1 and count 1. The model adds each base separately, checks the call and keeps both possible loans on each exit. Changing the shared offset itself would shift the first loan too.

In a second call the first parameter borrows all of `A[4,8)` exclusively. Success releases it. Failure retains shared access to local `[1,2)`, so the caller can write byte 5 on success but must wait on failure. A result retaining local `[0,8)` would exceed that argument. The empty interval at local offset 4 fits and keeps `A` live. The empty interval at 5 fails even if the next byte belongs to the same allocation.

The producer must trace the returned borrow to a permitted input. Matching an allocation and its offsets cannot establish that origin by itself. For adjacent inputs `A[1,2)` and `A[2,3)`, returning `A[1,3)` would exceed each offered range. The Agda fixture composes possible sources through a wrapper. For a contract that permits either input range in full or any subrange of one input, it proves that a write misses every permitted result exactly when it misses both inputs. This checks byte conflicts. The caller still needs live authority for the write. [Source and range proofs](../examples/ByteRanges.agda)

Wrapping a view in an ordinary enum does not establish its origin. Suppose a producer returns `Chosen.Left v` and its interface says only that `v` borrows from either input. The producer could have obtained `v` from the right. Matching `Left v` therefore still requires keeping both possible sources live. The prototype can distinguish the outcomes of the standard [`Result`](running-compiler.md#matching-a-saved-result) and [`Option`](#borrowing-through-an-option) when its contract supplies that evidence. A general way to publish this information for other families remains open.

#### Borrowing through two named views

Take two exclusive views of one allocation, `left = A[0,4)` and `right = A[4,8)`. The chooser borrows local byte 1 of each view and can return either byte as a shared view. Its result keeps both parents live. The route a caller uses to reach a byte now matters.

| Access while the result is live | Outcome |
| --- | --- |
| Write local byte 1 through either parent | Conflicts with a possible result |
| Write local byte 2 through `left` or `right` | Allowed at allocation byte 2 or 6 respectively |
| Write byte 2 directly through `A` | Conflicts with the exclusive loan to `left` |
| Release either parent | Blocked by the result’s loan |

Release the result and the caller can write local byte 1 through `right` again. Releasing `left` then restores direct access to byte 2 of `A`. Byte 5 remains on loan until the caller releases `right`.

The [compiler example](running-compiler.md#reborrowing-bytes-through-a-view) checks a single source for each child. The parent can be a local binding or a [field of a named record](running-compiler.md#borrowing-directly-from-a-field). While a child is live, the caller cannot move that field or an enclosing record. Independent sibling fields remain available. Each child must fit inside that parent, even when the underlying vector is larger. A move, a narrower result or a saved `Result` preserves the dependency on the parent. A child cannot outlive its parent by crossing a block boundary inside a record or closure. Moving a field transfers its range and keeps the same parent. Releasing that field leaves its siblings’ loans in place.

An unnamed exclusive view can transfer its one definite grant to a child. The temporary has no parent holder to keep live. The child retains its storage source and any named parents inherited from that view.

The [Rust fixture](../examples/usage-contracts.rs) keeps each loan in its parent’s coordinates. The caller supplies the allocation bounds. The fixture checks the two loans against other uses of `A`. Borrowing their bytes checks the [range and access](region-borrows.md#reborrowing-a-range) against each view. Moving a view to a fresh binding carries its parent loan with it.

The caller supplies a window that it has proved fits the actual byte view. Borrowing a view handle as a whole gives no byte offsets or extra permission to access the underlying storage. A ticket awaiting completion cannot serve as a parent. For a [saved result](#a-saved-result-in-a-consuming-match), the caller first needs a checked match to establish which loans apply to its payload.

#### Lending bytes from a view with either source

Suppose a chooser keeps shared loans on `A[1,5)` and `A[6,10)`. It promises a result within one of those ranges. On this call it returns `A[8,10)`. Its local byte 1 is allocation byte 9. The two loans each cover four bytes, yet the result has no local byte 2.

A caller who can establish that the result has at least two bytes may borrow its local byte 1 without learning which input supplied it. The child holds a loan on the result. The result keeps both original loans, so writing byte 5 through `A` remains possible while writing byte 9 conflicts. After the child’s loan ends, releasing the result ends both original loans.

The [offset proof](../examples/ViewOffsets.agda) gives the exact bound when the contract permits every subview of either input with at least `n` bytes. Assume at least one result satisfies the contract. A local interval `[i,j)` fits every permitted result exactly when `j ≤ n`. To see why, shorten any permitted result to its first `n` bytes. That prefix still satisfies the contract. With no positive length guarantee, only `[0,0)` fits every possibility. Checking the actual length can establish a stronger bound for one call.

The [Rust model](../examples/usage-contracts.rs) takes the checked two-byte window separately from the two four-byte loans. It assumes that the producer accounted for the actual source. It checks each loan the binding holds, including those retained across a branch join. Each loan must grant the requested access unconditionally until release. For a window `[i,j)`, each retained range must cover at least `j` bytes. Its [start and count can be symbolic](#reborrowing-at-a-symbolic-offset). This consistency check cannot establish the result’s length and can reject a view that also holds an unrelated, shorter loan. The model still requires a single loan for an exclusive reborrow.

A further test passes a choice between `a` and `b` to a second chooser along with `c`. Dropping a ticket for a pending read through the second result keeps all three owners live. Once the executor confirms quiescence, the caller can release the views from child to parent.

#### When success and failure borrow different inputs

Suppose `a` is the sole entry in a set and `b` is a search key. Each owns a byte handle of type `H`. The lookup borrows both handles and compares their bytes with `sameByte`. On a hit it lends the stored entry. On a miss it returns the borrowed search key as a diagnostic. Either loan lasts until the caller releases the result.

```sigmal
lookup = \ (entry : H) (key : H) -> Result H H = ^ sameByte entry key {
    True => Result.Ok H H entry;
    False => Result.Err H H key;
};
^ lookup a b {
    Ok hit => &{ owner = pass b; mark = tag hit; };
    Err miss => &{ owner = pass a; mark = tag miss; };
}
```

The [contract](#writing-and-publishing-a-usage-contract) already describes success and failure separately. Suppose the checker can associate the arms of this direct match with those two outcomes. With independent owners `a` and `b` and no other loans, the caller can move one owner before reading the other.

| Checked outcome | Retained loan | Move allowed before the read |
| --- | --- | --- |
| Success | Parameter 0, the stored entry | `pass b` |
| Failure | Parameter 1, the search key | `pass a` |

Returning `key` on a hit would break the success contract even though the bytes agree. Keeping just the view from each arm loses the outcome. At the join the caller must keep both possible sources live.

Even disjoint bytes can belong to one allocation. In that case neither arm can move the whole owner. When the entry itself borrows from either of two sources, a hit keeps both live. A miss lets the caller release the entry view and move its two owners while the diagnostic still borrows the independent key.

The [Rust caller model](../examples/usage-contracts.rs) checks these permissions from the supplied outcomes. In the [separate Rust crates](../examples/returned-view.txt), giving the two inputs separate lifetimes permits both moves. A wrapper that ties both inputs and both payloads to one lifetime makes the same client fail.

#### A saved result in a consuming match

Suppose the caller saves the result and moves an unrelated handle `z` before matching. Here is the same lookup with the error arm first.

```sigmal
r = lookup a b;
saved = r;
moved = pass z;
^ saved {
    Err miss => &{ owner = pass a; mark = tag miss; spare = moved; };
    Ok hit => &{ owner = pass b; mark = tag hit; spare = moved; };
}
```

The [Rust experiment](../examples/usage-contracts.rs) keeps both possible loans in the caller’s current state. Each carries a condition on the constructor of the result that holds it. The ordinary checker supplies the resolved constructors of the standard `Result` family. The model uses those identities even when the two payload types agree. A different family with the same constructor names gives no such evidence.

| Program point | Loan on `a` | Loan on `b` | Where the third handle lives |
| --- | --- | --- | --- |
| After the call | Held by `r` on `Ok` | Held by `r` on `Err` | `z` |
| Before the match | Held by `saved` on `Ok` | Held by `saved` on `Err` | `moved` |
| In `Err miss` | None | Held by `miss` | `moved` |
| In `Ok hit` | Held by `hit` | None | `moved` |

The checker compares each returning arm of the producer with its [published contract](#registering-a-contract). For example, returning `entry` in `Ok` requires the success contract to cover the loan from parameter 0. The model takes two typed exits as input and checks the source of each returned view. It rejects an unidentified constructor or a source missing from the corresponding outcome. The caller uses the checked contract without inspecting the producer’s body.

Until the match, both possible loans block conflicting uses. Transferring `r` to `saved` carries both conditions. A live borrow of `saved` blocks the consuming match. Each arm consumes `saved`, transfers its matching loans to the payload and forgets their conditions. Only a loan held by `saved` and conditioned on the other constructor can disappear. All intervening moves still count. In particular, using `z` in either arm fails. The [ordinary join](#branches-loops-and-closures) applies to the states that leave the arms.

This distinction matters when two calls borrow the same owners. Matching the first result leaves the second result’s loans intact. If `a` and `b` name one owner, either arm still borrows it. A closure that captures the whole result keeps both possible sources live. If a loan carries no condition, the match cannot remove it.

The payload needs a fresh binding identity. Suppose a second call has returned `Err` and still holds a loan on `b`. If the first call’s `Ok hit` reused the second result’s identity for `hit`, the match would discard the second loan as well. Shadowing a name is harmless when the checker gives the two bindings distinct identities.

[ResultLoans.agda](../examples/ResultLoans.agda) checks this example and three properties of the loan lists. For the proof, each binding has a known constructor or an unknown one. An unknown constructor keeps both possibilities open.

* `returned` selects exactly the promised loans for the constructor the producer returned.
* `saved` shows that moving the result to a fresh binding carries its conditions with it.
* `retained` shows that the caller in a consuming arm keeps every loan consistent with that arm, even if it knows no other result’s constructor.

The proof starts with the producer’s promised loans and assumes that each result keeps its constructor until the match. It leaves checking the producer’s body, intervening operations and the Rust implementation to separate checks.

The [Rust compiler](running-compiler.md#matching-a-saved-result) checks this distinction for the standard `Result` family. It checks the family identity before associating `Ok` with success and `Err` with failure. It then checks every payload against its outcome. The caller substitutes the actual sources separately for each outcome. Whole borrows support partial application. For byte ranges, supply all the arguments in one call so the checker can read both the start and the count. A copied scalar holds no loan. A shared or exclusive view keeps all sources the producer lists for that outcome.

The runnable example takes exclusive access to the other handle in each arm. Both arms leave the same owners available. The example above moves different owners on the two paths, which the prototype still rejects at the join. A result held in a record or closure can keep both sources borrowed through the scope of that holder. Publishing separate loans for each constructor of a user-defined family remains open.

The [packet example](running-compiler.md#saving-a-result-that-holds-a-byte-view) keeps two possible byte ranges on the same vector. Until the caller matches the result, it can still borrow bytes outside both ranges. Matching transfers only the selected range to the payload.

Suppose one path consumes the saved result and another leaves it unused. For a flat result with an exclusive byte view and no shared loans or owners, the checker rejects any use of the old binding [after the paths join](#branches-loops-and-closures). The caller can reuse the bytes unless a view leaves an arm in another value. The compiler still requires consistent consumption on both paths for results that hold shared loans or only whole views.

Suppose `Ok` holds an exclusive view and `Err` holds a shared view of the same input. Until the match, the caller must respect the exclusive loan. In the `Err` arm the caller can read through the parent while the shared view lives. If `Err` carries only [an error number](running-compiler.md#returning-an-exclusive-view-on-success), that arm regains exclusive access immediately.

#### Borrowing through an option

For a function that returns the standard `Option A` with a loan in its payload, `Contract.Publish` uses the success outcome for `Some` and the failure outcome for `None`. The second slot describes absence. The function returns normally in both cases. The checker verifies the standard family by conversion, so an alias works. An independently branded copy with the same keys cannot use this rule.

The [optional lookup](running-compiler.md#borrowing-through-an-optional-lookup) returns a shared view. The prototype also accepts an exclusive view or a copied scalar in `Some`. The failure outcome must be empty. Consuming the option in a match transfers the loan to the `Some` payload or ends it in the `None` arm. Other holders keep their loans.

A function can instead borrow an entire option. For example, let `T = Option H;` and give `f : T -> T` the contract `share T f`. Its loan names an input of type `T`. After `v = f x;`, matching `v` and finding `None` still leaves `x` borrowed for the lifetime of `v`. The same rule applies when `Some` carries a view of an entire inner option. Finding `None` inside that view leaves its loan intact. The prototype cannot yet describe separate loans inside a nested payload.

#### Returning a position and borrowing it later

A chooser can return just a side and a byte offset. Its interface takes two shared RAM views for the duration of the call and retains neither. The result contains an ordinary `Nat` in either constructor. A client can move both owners after the call and use the position with their new bindings.

This unit chooses the longer view, preferring its first argument on a tie, and returns half its length as the offset. The resolver supplies the shared view type `Bytes`, its byte length, natural-number comparison, and `half`, which rounds down. For two empty views the result is `Position.Left 0`. Trying to read that position gives a bounds error. [Source fixture](../examples/choose-position.sigmal)

```sigmal
{{#include ../examples/choose-position.sigmal}}
```

Suppose the resolver supplies the unit as `.positions`. A wrapper that passes its arguments in reverse order can return positions relative to its own arguments. It exchanges the constructor keys and preserves the local offset because it passes each view in full.

```sigmal
&{ Position; choose; } = .positions;
\ (a : .positionInputs.Bytes) (b : .positionInputs.Bytes) -> Position = ^ choose b a {
    Left i => Position.Right i;
    Right i => Position.Left i;
}
```

Suppose `a` holds the bytes 3, 4, 5, 6 and `b` holds 7, 8, 9, 10. The chooser sees `b` first. It returns `Position.Left 2`, so the wrapper returns `Position.Right 2`. The client moves both owners, takes a fresh view of the moved `b`, and reads 9 at offset 2. To read from the old binding of `b` after the move would fail the usage check.

The client needs a live grant and an in-bounds position at the time of the read. Presenting only the first two bytes of `b` makes offset 2 fail the bound. Presenting a different three-byte allocation reads its third byte if the caller has permission. The position carries neither a loan nor a guarantee that the bytes stayed the same. An API that promises continued access to the originally selected storage can return a [borrowed view](#a-shared-view-with-either-of-two-sources).

For two views into one allocation, the chosen side still determines which base to add. If the views cover `[3,6)` and `[5,8)`, `Position.Right 1` selects allocation offset 6. The [Agda fixture](../examples/ByteRanges.agda) checks a one-byte subrange against the supplied parent and preserves its borrow origin. It proves that exchanging the side and exchanging the actual inputs select the same result, even when both inputs are the same view. The [separate-crate Rust fixture](../examples/returned-view.txt) exercises the move and the subsequent bounds check.

## Scope-exit cleanup

When a safe scope acquires ownership of an OS handle, its normal exit arranges to close the handle through the function's explicit effect handler. The function's effect interface must support that cleanup. Evaluating the Sigmal expression constructs a computation. The handler observes a close only when it executes the computation and control leaves the owning scope.

The handler and the published usage contract must also account for execution authority. A `Free` value can describe a close without performing it; constructing that value does not discharge the owner's obligation. Running the same description twice would request two closes unless its safe interface prevents a second run with the same grant. A handler that retains a continuation must keep its captured owner live until it resumes or cancels that work. Scope cleanup is accepted only when these obligations are checked for every normal exit.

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

## Reference cycles and an owed close

A safe reference-counted library can share graph data. If a strong cycle can keep a handle alive past its promised close, the library needs one of two arrangements. A separate owner can retain responsibility and authority to close the handle. Alternatively, the checked cleanup code must establish that it breaks the cycle in time to perform the promised close. The producer checks all ordinary returns, including recoverable errors, and publishes the obligation with the safe interface. The checker rejects a transfer into the graph if neither arrangement is established. [Ownership at a compile-unit boundary](#ownership-at-a-compile-unit-boundary)

Consider a parent that owns its child. A mutable field in the child holds a strong reference back to the parent. Releasing both outside references leaves one strong reference to each node. Under ordinary reference counting, neither payload can be the first one destroyed while the two links stay intact. The same argument applies around a longer strong cycle. A node that the cycle continues to own through a chain of strong references also stays live. A weak observer can still obtain an owner of either node. If the child’s link was weak from the start, the parent can instead reach a count of zero while the child remains live. A successful weak upgrade itself keeps the parent alive until that owner is released. Once the parent payload has been destroyed, the child’s weak link can no longer recover it. A library can retain the allocation that serves weak observers.

For a separate-owner example, let a scope own a socket. The graph stores only a connection identifier. Once all operations borrowing the socket have finished, the scope can close it through its handler even if the nodes still own each other. Any later use of the identifier still needs a valid grant from the service.

For a checked teardown, let the parent own the socket and give the cleanup scope one strong reference to the parent. The scope retains exclusive access to the child’s back link through teardown. Its interface establishes that once the link is cleared, only the scope owns the parent. On exit the scope clears the link, takes the payload through its remaining reference, and submits the close through the handler. An extra parent owner captured by a callback would defeat this argument even after the link was cleared. A callback that can upgrade a weak link during teardown also needs accounting. Outstanding loans must have ended before close. A function that *could* clear the link supplies insufficient evidence if the error path can return without calling it. [Pending accesses](region-borrows.md#when-a-pending-operation-releases-a-borrow)

The [Agda fixture](../examples/CycleCleanup.agda) checks two-node teardown plans with fixed counts for other owners and loans. Every path through an accepted plan requests a close exactly once, after clearing an initially strong back link. This example assumes that the close succeeds. The [resource API](#cleanup-order-and-failure) specifies how to handle a fallible close.

The [Rust fixture](../examples/reference-cycles.rs) uses an unnamed Unix socket pair to observe the writer’s lifetime. With no bytes waiting, the peer’s one-byte read would block. After the sole writer closes, the peer reads EOF before process exit. In one case the cleanup scope clears the back link and tries to unwrap the parent. An extra owner keeps the writer open. The failed unwrap returns the parent, with its back link already cleared and its close still owed. Releasing the extra owner lets the retry succeed. This checks what the reference counts permit at runtime. A Sigmal interface promising close on this exit must justify reaching the successful case. [Rust strong and weak references](https://doc.rust-lang.org/std/rc/index.html)

On a Unix host, run the four socket cases from a directory containing the fixture.

```sh
rustc --edition=2021 --test reference-cycles.rs -o reference-cycles
./reference-cycles --test-threads=1
```
