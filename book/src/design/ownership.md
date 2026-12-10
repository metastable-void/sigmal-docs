# Ownership and cleanup

The ownership layer checks how a program uses a storage grant or resource handle. A safe interface describes what a caller may move, copy, or borrow, and what it must keep live after a call. The [machine layer](machine-and-memory.md#unsafe-access-and-ownership) supplies the underlying grants.

## What a safe interface must preserve

The pure kernel can type a function that places its argument in two record fields. Whether executing code may give both fields independent access to one writable grant is a separate judgment of the safe ownership layer. An interface admitting two runtime uses must require copyability or otherwise justify those uses. A closure, dictionary, default argument, or record field cannot hide an additional use.

A separately checked safe call must establish the access it transfers or borrows, the grants retained by its result or pending work, and when the caller can reuse them. The upper-layer ownership checker verifies these conditions and publishes them with the safe interface. It can use checked Sigmal types and evidence to establish individual obligations. A host implementation must satisfy the same conditions. An unchecked assertion by a host is an unsafe boundary and cannot serve as a kernel proof.

| Client operation | Required outcome |
| --- | --- |
| Supply a copied shared-read handle to a function that performs two reads | Allowed when the handle and its captures are copyable and the grant remains live. Each executed read still occurs. |
| Supply an exclusive action to a generic function that puts its argument into two independently usable fields | Reject at the safe boundary. The core typing of the ordinary pair constructor alone supplies no copy permission. |
| Build a record with the same fields as an ownership interface | Matching structural fields supplies no fresh storage grant. Every operation that needs one must obtain its authority from a valid source. |
| Construct a public nominal wrapper around a number equal to a machine address | The wrapper distinguishes types. It grants access only if the checked interface also establishes the required authority. |

In a branch that moves an exclusive handle, its old binding becomes unusable. After a join, a use of that binding must be valid along every path that can reach it. For example, if one branch moves `x` into a returned action while another retains `x`, a common following statement cannot use `x` unconditionally. Two inserted references to the same noncopyable lexical default undergo exactly the checks that two written references would. Merely mentioning a value in a type during checking issues no request and grants no extra runtime access.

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

A record can have a cleanup operation that expects both handles, or an invariant that a caller could break by moving one alone. Its published safe contract must identify that whole-record obligation. A consuming projection or wildcard expansion cannot bypass it. To offer a split, provide a checked operation that takes the intact owner, discharges or transfers its obligations, and returns the resulting owners with their own contracts. The consumer needs no knowledge of the record's storage layout. [Borrowed ranges](machine-and-memory.md#shared-and-mutable-byte-ranges)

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

## Ownership at a compile-unit boundary

The upper-layer ownership checker enforces moves and borrows at compile time. It checks the producer against its published contract and checks each safe caller against the same contract. The kernel checks the ordinary term and its type. Ownership judgments add no reduction rule to the kernel. Safe calls use ordinary application syntax.

A published safe interface accompanies the value it describes, including a function returned in a record or captured in a closure. It must give the importing checker enough information to answer these questions.

| At a call | What the interface specifies |
| --- | --- |
| Which inputs does the callee use? | For each resource-bearing argument or capture, whether the call moves it, copies it under a copyability requirement, or borrows it with shared or exclusive access. Identify the storage and range of each borrow in terms of the inputs or supplied grants. |
| What can escape? | For each return path, which grants or borrows a result, closure, or pending operation retains. Identify the source and lifetime of each. Distinguish a fresh grant from a view into caller-owned storage. |
| When can the caller use the storage again? | Which accesses end on return, and which require release of a returned value, completion of an operation, or confirmed cancellation. A recoverable failure can have different ownership consequences from success. |

The producer checks the body with the permissions promised for its parameters. Moving an input consumes the old binding on that path. Copying a resource requires evidence of copyability. Borrowing requires a live grant with compatible access for the borrowed range. The checker follows these uses through projections, applications, captures, and branch results. Each return must justify its advertised grants and account for every borrow that can still access the storage. A body that stores a borrowed buffer in a returned closure cannot publish a contract claiming that its last borrow ends on return.

The consumer instantiates these obligations at the actual arguments, checks for conflicts with its own live grants, and records the moves and borrows justified by the call. Re-exporting a function preserves the obligations. Wrapping it in another function requires checking the wrapper against its own published contract. A matching core function type alone cannot justify a call involving a noncopyable resource. A raw or host implementation exposed to safe clients needs an explicit trusted boundary for any execution guarantees that the checker cannot establish. Such a boundary contributes no evidence to a pure proof.

For example, suppose one unit exports `deferWrite`, which borrows one byte exclusively and returns an unstarted reusable write action. Its checked result contract retains the input borrow. A second unit obtains the action and moves it into `next`. An attempt to overwrite the byte through the original owner now fails at the caller, even if the producer's source is unavailable. If `next` is released unused, with no other retained access, the caller regains access. If a write has started, the [pending-operation rules](machine-and-memory.md#when-a-pending-operation-releases-a-borrow) also apply. Checking the producer from source and replaying its safe interface must give the same call-site judgments. The wire encoding and source notation for usage contracts remain open.

A safe caller also needs the provenance of an operation that reaches raw memory. For instance, a foreign function may accept a pointer and length and promise to stop using the bytes when it returns. A safe wrapper can borrow the indicated storage for the call if its trusted foreign contract gives that guarantee. If the foreign function retains the pointer, the wrapper must retain the grant for the longer lifetime. Giving the raw function a new lexical name, packing it into a dictionary, or importing it through another unit cannot shorten that lifetime. An ordinary address integer or a public record with matching fields supplies no grant. [Foreign bindings](ffi.md#logical-binding-description)

## Scope-exit cleanup

When a safe scope acquires ownership of an OS handle, its normal exit arranges to close the handle through the function's explicit effect handler. The function's effect interface must support that cleanup. Evaluating the Sigmal expression constructs a computation. The handler observes a close only when it executes the computation and control leaves the owning scope.

The ownership checker tracks which scope is responsible for each live handle. A successful acquisition gives the scope one cleanup obligation. A failed acquisition creates none. Moving a handle transfers the obligation with it, including when the function returns the handle or embeds it in a returned owner. An explicit close that consumes the handle discharges the obligation according to its contract. Moving a handle between bindings in one scope cannot arrange two closes.

Suppose `acquire` returns an owned handle or an error, and `close` consumes the handle and completes with `Unit`. For this interface the normal-exit expansion runs the body, takes its result, sequences the close for any handle still owned by the scope, and then returns that result through the same effect interface. A returned `Err` is an ordinary value, so this sequencing also applies on the recoverable-error path.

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
