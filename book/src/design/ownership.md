# Ownership and cleanup

The ownership layer checks how a program uses a storage grant or resource handle. A safe interface describes what a caller may move, copy, or borrow, and what it must keep live after a call. [Borrowed regions](region-borrows.md) carry these obligations into deferred and pending operations. The [machine layer](machine-and-memory.md#unsafe-access-and-ownership) supplies the underlying grants.

## One typing judgment with usage information

A safe function has one Sigmal type. Elaborate its body once. Resolve its binders, field keys, motives, defaults, and inferred arguments with the ordinary type checker. The ownership layer adds usage information to those same occurrences. The planned Rust reference implementation must run usage analysis on the existing typed term and reuse the kernel operations for substitution, universe levels, and conversion. Its own state describes grants, loans, and cleanup. Generated cleanup terms go through the ordinary checker too. A raw program and a proof can use the underlying calculus without acquiring any authority to run safe resource operations.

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

A usage contract is an ordinary value. The standard ownership library declares its type as an inductive family indexed by the function it describes, so contracts for two functions have different types.

```sigmal
Access = #{ Shared; Exclusive; };
Extent = #{ Whole; Bytes(start : Nat)(length : Nat); };
Use = #{ Static; Copy; Borrow(access : Access)(extent : Extent); Move; };
Until = #{ Release; Completion; };
Loan = &{ from : Nat; access : Access; until : Until; narrowed : Option Extent; };
Outcome = &{ retains : List Loan; keeps : List Nat; };
Callback = &{ parameter : Nat; supplies : List Use; from : List (Option Nat);
             repeats : Bool; retains : Retains;
             functions : List Supplied; };
Supplied = &{ position : Nat; uses : List Use; success : Outcome; failure : Outcome;
             callbacks : List Callback; once : Bool; };
Retains = #{ Never; Kept; Released; };
Contract = \ (u : Nat) (A : $ { u }) (f : A) -> $ { 0 } = #{
    Publish(uses : List Use)(success : Outcome)(failure : Outcome)
           (callbacks : List Callback);
};
```

`uses` gives one entry for each parameter in order. `Static` marks a parameter that only types mention. `Copy` requires a copyable argument. `Borrow` lends the argument with the given access, and `Move` transfers it. Each outcome lists the loans its result retains, by parameter position from zero. A borrow that no outcome retains ends when the call returns.

A borrow covers the whole argument or a byte range inside it. `Bytes` names two other parameters by position. Their arguments give the first byte and the byte count, and the contract must mark both `Copy`. A caller that knows both numbers compares the range with its live loans. Two loans on one owner conflict only if they share a byte and one of them is exclusive. An empty range shares no byte. A caller that cannot evaluate the numbers needs [evidence of disjointness](#checking-the-actual-sources-at-a-call) or treats the range as the whole argument. A retained loan covers the extent its parameter borrows, unless `narrowed` gives a range inside it. The producer proves that the narrowed range lies inside the borrowed one. A read that borrows eight bytes exclusively can then return a shared view of the two it filled, and the caller may write the other six while the view lives.

`until` says when a retained loan ends. A `Release` loan ends when the caller releases the result. A `Completion` loan belongs to a started operation. It ends when the operation completes or [confirms its cancellation](region-borrows.md#when-a-pending-operation-releases-a-borrow). Dropping the handle first leaves the loan with the executor. `keeps` lists moved parameters that stay with the caller on that path, as when a failed reserve returns without taking the buffer.

`callbacks` describes each parameter that is a function. `supplies` says how the callee passes each argument when it runs the function, and `repeats` says whether it may run it more than once. At a call, the caller looks up the contract of the function it passes. That function may need no more than the callee supplies. A moved argument satisfies a function that moves or borrows it. A borrowed argument satisfies a function that borrows it with the same or weaker access. A once-only function fails where the callee may repeat. A function that retains a loan fails where the entry says `Never`. Under `Kept`, `from` names, for each argument, the parameter of the callee it comes from, and both outcomes of the callee must keep a loan on that parameter with at least the supplied access. The caller then sees the loan on the callee’s result, whichever function it passed. Under `Released` the callee ends every such loan before it returns, and the caller sees none. Checking the callee’s body against that promise is the producer’s obligation.

A callback can itself take a function. `functions` lists the arguments of the callback that are functions of the callee. Each entry gives the position, the four fields of that function’s contract, and whether it can run only once. The function the caller passes may run only those arguments, and each of its own callback entries is checked against the supplied contract by the same four rules, to any depth. This is the check that rejects [`consume` as the callback of `twice`](#a-callback-with-the-right-type-and-the-wrong-permissions).

A producer attaches a contract with the existing [default registration](core/lexical-defaults.md#lexical-defaults). No new syntax is involved.

```sigmal
deferWrite = \ (target : ByteRef) -> WriteAction = …;
_ (Contract 0 (ByteRef -> WriteAction) deferWrite) =
    Contract.Publish 0 (ByteRef -> WriteAction) deferWrite
        (List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use))
        &{ retains = List.Cons Loan
               &{ from = 0; access = Access.Exclusive; until = Until.Release;
                  narrowed = Option.None Extent; } (List.Nil Loan);
           keeps = List.Nil Nat; }
        &{ retains = List.Nil Loan; keeps = List.Nil Nat; }
        (List.Nil Callback);
```

The kernel checks this declaration like any other registration. The ownership checker gives it three further meanings.

- At the registration it checks the body of the function against the contract. A contract must also be well formed. A result can retain only a parameter the call borrows, with no more access than the borrow. An outcome can keep only a parameter the call moves. A byte range names two copied parameters.
- A unit that returns the function publishes the registered value in its checked interface, as a closed term of type `Contract u A f` in the same encoding as any other checked value.
- A call finds the contract by the identity of the function’s declaration. The importing unit writes nothing. A registration for a function defined elsewhere must convert to the published contract. A function with no contract accepts no noncopyable argument from safe code.

A value of type `Contract u A f` therefore grants no authority by itself. Anyone can construct one. Only the registration checked against the body, or a [trusted boundary](#what-a-safe-interface-must-preserve) for a body the checker cannot see, makes it the contract of `f`.

The [Rust model](../examples/usage-contracts.rs) checks straight-line callers against such contracts. A deferred write retains its exclusive loan. A second write through the owner fails while the action lives, also after the action moves to a new binding, and succeeds after its release. A view that names two sources keeps both owners in place until its release, and a view that names one leaves the other free. The model rejects a second move, a copy of a noncopyable handle, and an exclusive and a shared borrow of one binding in a single call. It accepts a type-level mention of a moved handle. After a reserve whose failure outcome keeps its buffer, the caller can use the buffer on the failure path only. Six malformed contracts fail before publication.

Two further tests cover ranges and pending work. While a view holds byte 1 of a buffer, writes to bytes 5 and 2 through 4 pass, and so does a write of zero bytes at offset 1. Writes to any range that includes byte 1 fail, as do a whole-buffer write, a move of the buffer, and a write whose offset the caller cannot evaluate. A started write of bytes 0 through 3 blocks a write to byte 3 and allows one to byte 4. After its handle is dropped, the write to byte 3 still fails until the operation completes. A start that fails retains nothing. Run `rustc --edition=2021 --test usage-contracts.rs -o check-usage` and `./check-usage` from a copy of the fixture.

A last test passes four functions to `twice`, which runs its callback two times on a shared borrow. `inspect` passes. `consume` needs a move, `stash` retains a loan, and `fire` can run only once, so each fails. `fire` passes where the callee runs it once. A callee that moves the handle into its callback accepts both `inspect` and `consume`, and the caller has lost the handle afterward. A further test fills up to eight bytes and keeps a shared view of the first two. A write to the other six passes and a write to byte 1 fails until the view is released. A kept range of nine bytes is rejected, and a kept range of zero bytes holds nothing. In the last test, `keep` runs its callback once and returns what the callback returned. Passing `stash` or `inspect` leaves the handle borrowed by the result until its release. A contract that lets the callback retain a loan and drops it on failure is malformed. Two further tests cover the newer fields. `measure` runs `stash` and releases its view, so the handle can move after the call, and the same call fails once the entry says `Never`. `scoped` passes its own `log` function to the callback `work`, which calls it several times. The call fails if `log` can run only once, if `log` needs an exclusive borrow, or if `scoped` supplies a plain value there. A further test joins two paths. A binding stays usable only if both paths left it usable, a name bound on one path alone leaves scope with its loans, and the loans of both paths stay. A view taken from `a` on one path and from `b` on the other therefore holds both owners after the join, as an [either-source contract](#a-shared-view-with-either-of-two-sources) does. The two outcomes of a fallible call join the same way: after a reserve that keeps its buffer only on failure, the buffer counts as moved. A loop is checked the same way. Its body must check in a state that holds before every iteration, which is the first join of the entry state with the state after the body that the body leaves unchanged. Bindings only become unusable and loans only accumulate, so the search ends. A body that moves an outer owner fails on the second pass, and so does a body that starts an exclusive pending write on the same bytes each time. Shared pending reads accumulate, and the owner stays lent after the loop. A caller that knows a range only by the names of its start and length treats it as overlapping every other range of the same owner. A [proof that two ranges share no byte](region-borrows.md#deciding-whether-two-ranges-share-a-byte) lets both be lent, and it speaks for those two ranges only.

A closure enters the same check. Forming it lends each owner it borrows until the closure is released, and takes each owner it moves, as the [capture rules](owned-fields.md#capturing-one-owned-field-in-a-closure) require. The closure then has a contract for its own parameters like any function. In the model, a closure with an exclusive borrow of `log` keeps `log` lent under a new name and through two runs as a callback, and releasing it frees `log`. A closure that takes `key` and gives it away when it runs can run only once, so `twice` refuses it. The elaborator infers each mode from the body alone. It captures a binding in the strongest mode any use in the body needs: no capture for a use in a type, a copy for a copyable binding, then a shared borrow, an exclusive borrow, and a move. A body that moves a capture out can run only once. Nothing outside the body changes a mode, so returning a closure that borrows a local owner fails and does not become a move. In the model, a body that reads and writes `log` holds it exclusively, two closures that only read it coexist, and a third that writes is refused. A capture is never finer than a record field. A body that uses one element or byte range of an owner captures the whole owner, and a program that wants to lend one part [splits the owner](machine-and-memory.md#checked-ranges-and-disjoint-subregions) first and captures the part. Rust draws the same line: its compiler accepts a closure that writes `p.left` beside a borrow of `p.right` and rejects one that writes `a[0]` beside a borrow of `a[1]`.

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

The producer must trace the returned borrow to a permitted input. Matching an allocation and its offsets cannot establish that origin by itself. For adjacent inputs `A[1,2)` and `A[2,3)`, returning `A[1,3)` would exceed each offered range. The Agda fixture composes possible sources through a wrapper. For a contract that permits either input range in full or any subrange of one input, it proves that a write misses every permitted result exactly when it misses both inputs. This checks byte conflicts. The caller still needs live authority for the write. [Source and range proofs](../examples/ByteRanges.agda)

Wrapping a view in an ordinary enum does not establish its origin. Suppose a producer returns `Chosen.Left v` and its interface says only that `v` borrows from either input. The producer could have obtained `v` from the right. Matching `Left(v)` therefore still requires keeping both possible sources live. Whether the first profile will publish a more precise borrow contract for each constructor remains open.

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
    Left(i) => Position.Right i;
    Right(i) => Position.Left i;
}
```

Suppose `a` holds the bytes 3, 4, 5, 6 and `b` holds 7, 8, 9, 10. The chooser sees `b` first. It returns `Position.Left 2`, so the wrapper returns `Position.Right 2`. The client moves both owners, takes a fresh view of the moved `b`, and reads 9 at offset 2. To read from the old binding of `b` after the move would fail the usage check.

The client needs a live grant and an in-bounds position at the time of the read. Presenting only the first two bytes of `b` makes offset 2 fail the bound. Presenting a different three-byte allocation reads its third byte if the caller has permission. The position carries neither a loan nor a guarantee that the bytes stayed the same. An API that promises continued access to the originally selected storage can return a [borrowed view](#a-shared-view-with-either-of-two-sources).

For two views into one allocation, the chosen side still determines which base to add. If the views cover `[3,6)` and `[5,8)`, `Position.Right 1` selects allocation offset 6. The [Agda fixture](../examples/ByteRanges.agda) checks a one-byte subrange against the supplied parent and preserves its borrow origin. It proves that exchanging the side and exchanging the actual inputs select the same result, even when both inputs are the same view. The [separate-crate Rust fixture](../examples/returned-view.txt) exercises the move and the subsequent bounds check.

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
