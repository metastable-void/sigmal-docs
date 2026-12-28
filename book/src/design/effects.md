# Effects and handlers

A pure core term can describe an operation. A handler determines what happens when the description is interpreted. The core supplies neither an ambient world nor a built-in console. Libraries may use capability records, explicit state threading, or an inductive description of requests. The Free construction below is one library design.

A [working example](running-compiler.md#calling-foreign-functions-in-sequence) passes a record of device operations to a program. For one choice of result type, the record threads a saved word through a pure computation. At a foreign entry point, the adapter emits a sequence of calls. A conditional in the program determines whether the device receives a write.

## Requests and continuations

An operation signature indexes requests by the type of answer they expect. A console signature, for example, can distinguish a write that returns the unit value from a read that returns a byte.

```sigmal
ConsoleOp =
  \ (X : $ { 0 }) -> $ { 0 }
  = #{
      PutByte : U8 -> ConsoleOp Unit;
      GetByte : ConsoleOp U8;
    };
```

For a signature `Op : $ { 0 } -> $ { 0 }` and a continuation result type `R`, one operation frame has the following dependent record type.

```sigmal
&{
  X  : $ { 0 };
  op : Op X;
  k  : X -> R;
}
```

In a frame `f`, the request `f.op` has type `Op f.X` and its continuation accepts an argument of type `f.X`. The constructor indices determine which answer the continuation receives when the operation completes. For `GetByte` it receives a byte, and for `PutByte` it receives the unit value.

## The Free construction

A program is either a finished result or a request whose continuation describes the rest of the program. This example fixes the answer types of operations and the final result type `A` in `$ { 0 }`.

```sigmal
{{#include ../examples/free.sigmal:1:10}}
```

The frame stores a type `X : $ { 0 }`. That field places the frame, and this definition of `Free Op A`, in `$ { 1 }`. The level matters when choosing a dictionary. The [Monad example](typeclasses.md) expects a constructor from `$ { 0 }` to `$ { 0 }`. A sequencing dictionary for this particular encoding must use its actual input and output universes.

The `pure` operation constructs a finished result. To bind a program to a function `g`, apply `g` to the value in a `Pure` node. At a `Step`, keep the answer type and request, and replace the continuation with one that binds `f.k x` to `g`. Constructing this description performs no I/O.

### Sequencing across two universes

For fixed `Op`, this dictionary sequences the displayed `Free`. All names in it are ordinary bindings. The carrier maps types in `$ { 0 }` to types in `$ { 1 }`.

```sigmal
&{
    pure : \ (A : $ { 0 }) -> A -> Free Op A;
    bind : \ (A : $ { 0 }) (B : $ { 0 })
           -> Free Op A -> (A -> Free Op B) -> Free Op B;
}
```

The dictionary type lives in `$ { 1 }`. Each operation quantifies over small types, and its largest computation type is `Free Op B : $ { 1 }`. For `p : Free Op A` and `g : A -> Free Op B`, the two equations are `bind A B (Pure a) g = g a` and `bind A B (Step f) g = Step f′`. The new frame keeps `f.X` and `f.op` and uses `λ x. bind A B (f.k x) g` as its continuation. The [recursor for continuation children](core/kernel-inductives.md#a-continuation-as-a-family-of-children) justifies that recursive occurrence by taking the motive at `p` to be `(A -> Free Op B) -> Free Op B` and applying the result to `g`.

In the [executable example](../examples/free.sigmal), `bind` matches on its last parameter `p`. Each arm returns a function of `g`. The recursive call in the new continuation selects the child `f.k x` and passes `g` to its result.

```sigmal
{{#include ../examples/free.sigmal:12:21}}
```

The interpreter below can return a computation in a smaller carrier `M : $ { 0 } -> $ { 0 }`. Its `m.bind` sequences that carrier. Supplying the small-carrier dictionary where the displayed `Free` dictionary is required fails the carrier-type check.

### Using a reply as a universe level

Suppose `request : Free Op Nat`. Passing `request` as the level in `$ { request }` fails because the expression has type `Free Op Nat`. The checker cannot issue a device request to obtain the numeral. If a [pure interpreter](#when-a-handler-can-return-a-pure-value) is available, `run Nat request` has type `Nat` and can reduce by the ordinary rules.

Inside the continuation, the reply `n` has type `Nat`. Suppose a library supplies a type `A n : $ { n }`, a value `sample n : A n` and a function `measure n : A n -> Nat` for every `n`. With the sequencing dictionary `m` above and the [imported identity](compile-units.md#using-one-import-at-two-universe-levels), the following expression checks.

```sigmal
m.bind Nat Nat request \ (n : Nat) -> Free Op Nat =
    m.pure Nat (measure n (.api.id n (A n) (sample n)))
```

The checker can [forward the same level](core/kernel-records.md#forwarding-a-stored-level) throughout the continuation. A call `.api.id n Nat 3` would require `n` to convert to zero, which the binder alone cannot establish. The result type `Free Op Nat` is fixed before the continuation binds `n`. Only the continuation can refer to that binder.

In the [counter example](../examples/FreeSequencing.agda), a single request returning `n` records one event. The handler finishes with `measure n (sample n)`. The proof works for every reply.

### Sequencing under a stateful handler

Consider a sequential handler that receives the request and its current state. Each request records one event and leaves an updated state. The handler either supplies an answer at the declared type or halts with a reason. A run records the events in order and ends with the final state and either the returned value or the halt reason.

Running `bind p k` preserves the events of `p`. If `p` returns `a`, execution continues with `k a` in the state left by `p`. If `p` halts, the run ends with the same event sequence, state, and reason. For this handler model, binding `p` to `pure` therefore preserves the entire run. The two groupings of successive binds with `k` and `l` also have identical runs. Binding `Pure a` to `k` already reduces to `k a`.

To check the step case, take an arbitrary frame `f`. Binding rebuilds the frame. Its answer type and request project to `f.X` and `f.op`, so the handler receives the same request in the same state on both sides. A halt settles that branch. A returned answer `x` selects the child `f.k x`, where induction applies at the updated state. The proof compares the runs pointwise, even when the frame’s fields remain unknown. [Checked sequencing laws](../examples/FreeSequencing.agda) · [Rebuilding an opaque record](core/kernel-records.md#rebuilding-a-record-from-its-projections)

A different dictionary can have the same type and fail these laws. Suppose its `bind` issues each request in `p` twice, discards the first answer, and uses the second. Let the handler record its counter on each request and increment it before supplying the answer. From counter zero, one request for `Unit` followed by `pure` returns the unit value in both dictionaries. The specified bind records `[0]` and finishes at one. The other records `[0, 1]` and finishes at two. A compiler applying these laws to a target must also preserve any observable allocation, borrow, and cleanup obligations. Handlers that can wait or invoke a continuation more than once need a proof covering those behaviors. [Laws and optimization](typeclasses.md#laws-and-optimization)

## Interpretation

A handler translates a request for an answer of type `X` into a computation of type `M X`. The caller chooses `M` and supplies its sequencing operations. For `Op` and `M` of type `$ { 0 } -> $ { 0 }`, the handler is an ordinary record.

```sigmal
&{
  handle : \ (X : $ { 0 }) -> Op X -> M X;
}
```

Fix a handler `h` and a [dictionary](typeclasses.md) `m : Monad M`. The interpreter `interpret` maps `Free Op A` to `M A`. For `Pure x` it returns `m.pure A x`. In the `Step f` branch, the [recursor](core/type-system.md#structural-recursion-and-induction) supplies `resume : f.X -> M A`. For each answer `x`, `resume x` gives the result of `interpret (f.k x)`. The branch passes that function to the sequencing operation.

```sigmal
m.bind f.X A (h.handle f.X f.op) resume
```

For `GetByte`, an answer of `65` selects the child `f.k 65`. The checker can validate the recursive step before the device supplies a byte. A handler that can compute answers directly in the pure core is the special case `M X = X`. A stateful model can instead make `M X` a pure function of explicit model state.

For a machine operation, the target implementation defines how to execute the resulting computation. Constructing or normalizing a description performs no device access. A request or continuation that captures a borrowed region carries that borrow through each use. If it captures a mutable borrow, the safe layer transfers the [action handle](region-borrows.md#moving-and-running-a-borrowed-action) by move. A handler can run that action again after the previous run finishes. Handlers and continuations written in Sigmal obey the same [termination requirement](core/index.md) as other functions. A target may wait indefinitely for one device request to complete. The [machine and memory example](machine-and-memory.md) shows how a program sequences two reads of the same address.

### When a handler can return a pure value

Fix `Op : $ { 0 } -> $ { 0 }`. Given a pure answer function `answer : \ (X : $ { 0 }) -> Op X -> X`, the interpreter can return an ordinary `A` from every `Free Op A`. On `Pure a`, return `a`. On `Step f`, obtain `answer f.X f.op` and apply the branch’s recursive hypothesis to that answer.

The [same compile unit](../examples/free.sigmal) defines this interpreter as `run`.

```sigmal
{{#include ../examples/free.sigmal:23:27}}
```

The [two offers example](running-compiler.md#interpreting-two-requests) supplies a handler and compiles a pair of requests to ordinary word arithmetic. Both `bind` and `run` follow the continuation in `f.k`. Replacing `f.k (answer f.X f.op)` with `p` asks for the result on the parent and fails the termination check.

The converse uses a program that asks just one question. To answer a request `op : Op X` using an extractor `run : \ (A : $ { 0 }) -> Free Op A -> A`, construct a step with answer type `X`, request `op`, and continuation `Free.Pure Op X`. Apply `run X` to that step. If `run` was built from `answer` as above, the result reduces to `answer X op`. An [abort request expecting an empty answer](errors.md#an-abort-request-with-an-empty-answer-type) therefore rules out both pure functions for its signature.

Agreement on one request leaves room for different behavior on two. Suppose each request offers a pair of answers. One extractor chooses the first answer at the root and the second at every later request. Its one-request answer function always chooses the first. Give the extractor a request offering two unit values, followed in either case by the choices `False` and `True`. It returns `True`. Rebuilding an interpreter from its one-request answers gives `False`. The [Agda fixture](../examples/EmptyAnswer.agda) checks the two constructions and this difference. A library that needs an interpreter to preserve sequencing must specify that law.

### Executing a computation at an entry point

A target entry that runs a computation identifies the checked operation interface, its handler and sequencing dictionary, the memory or OS grants it supplies, and the outcomes the caller can observe. Interpret the description under that handler. A completed request supplies an answer at the operation's declared type. A pending request keeps its grants until the executor can resume it or establish that it has stopped. A declared abort follows the target's terminal-outcome contract. The caller receives an ordinary ABI result only on a path that produces one. Each handler documents how it uses its continuations and where cleanup occurs.

For the [checksum entry](ffi.md#exporting-a-checksum), the handler reads the lent bytes in increasing order and returns the accumulated `U32`. It needs neither an OS handle nor a scheduler. For the server below, the handler can have a pending accept for which no answer is available. A backend may lower either handler directly to target operations if it preserves the grants, results, and observations of that handler. Evaluating either description in the checker cannot issue a read or an accept.

### Replaying externally supplied replies

The [replay example](../examples/program-free-external-replay.sigmal) runs a checked `Free Op (List U8)` description through the existing pure program export. Each `Op X` carries request bytes and a checked decoder `U8 -> Option X`. The host supplies a list of earlier reply bytes. The interpreter follows those replies in order, then returns the next request or the final value. An invalid reply or a reply after completion is rejected. The decoder keeps each continuation's answer at its declared `X`; no runtime type tag is accepted from the host.

In this example, a successful export returns a nonempty byte list headed by `1` for a pending request or `0` for a finished result. The remaining bytes are the request or result. Each request receives exactly one reply byte. Status `4` with an empty list rejects an undecodable reply or a reply after completion. With no replies, the program asks for byte `10`. A first reply of `7` makes it ask for byte `7`. A second reply of `1` selects a `U8` request for byte `12`; a second reply of `0` selects a `Bool` request for byte `11`. The third reply finishes the selected path. The same request bytes may occur at different log positions: a first reply of `10` asks for byte `10` again.

The host issues a returned request once per reply-log position, appends its reply to the log, and calls the same pure export again. Calling with the same log returns the same request and does not issue it. The scratch buffer is temporary and may be replaced between calls. This protocol stores the reply log instead of a continuation, so replaying a long history repeats pure work. It carries request bytes by value and retains no borrowed resource grant between calls. After a rejected reply, the host must stop or apply an operation-specific recovery policy; it cannot safely discard the reply and reissue an effect that may already have happened. If the host crashes after an effect but before recording its reply, the log alone cannot establish whether the effect occurred. The [retained program export](running-compiler.md#retaining-pure-state-across-calls) keeps a pure continuation in caller scratch. Preserving a borrow across calls still needs a separate execution interface.

### Sending the remaining bytes after a short write

Suppose a writer accepts the first two bytes of `[17, 0, 42]`. Its next request should offer `[42]`. A finite write description can make that choice even if the handler decides how many bytes to accept at each step.

The [Sigmal example](../examples/short-writes.sigmal) takes `List` from `.std.core` and the byte and error types from `.io`. On empty input the plan issues no request. For a nonempty offer `xs`, a sequential handler resumes the description once it has a terminal reply.

| Reply | What the handler reports | What the continuation does |
| --- | --- | --- |
| `Wrote ys cut` | The sink accepted exactly the nonempty prefix ending where suffix `ys` begins. The witness `cut : Tail ys xs` identifies that split. | Offer `ys`, or finish if it is empty. |
| `NoProgress e` | The request ended and the sink accepted zero bytes from this offer. | Return `e` and the whole current offer to the caller. |

Each `Wrote` shortens the list. The [decrease clause](core/well-founded-recursion.md#surface-shorthand) uses that fact to construct the description. For the three-byte example, if the second request reports no progress, the caller receives the error and `[42]`. The caller can offer that one byte again. Offering the original input can send 17 and 0 twice.

The example constructs the accessibility proof `access xs` by structural recursion on the list. A `First` witness selects its immediate tail. A `More` witness gives a further cut of that tail, so the proof for the tail supplies the proof for the smaller suffix.

The [test handler](../examples/write-suffix.sigmal) accepts two bytes at a time and reports no progress if only one remains. The [sample input types](../examples/write-types.sigmal) distinguish just the three byte values used here. The handler runs in the pure core without a device. Check its claim that the remaining suffix is exactly `[42]`.

```sh
target/release/sigmalc check --unit io=book/src/examples/write-types.sigmal \
    --unit writes=book/src/examples/short-writes.sigmal < book/src/examples/write-suffix.sigmal
```

Change `Plan.Stopped e offered` to `Plan.Stopped e bs` in the protocol. The new plan still checks, but it loses the first byte of the outstanding offer. The client’s equality witness then fails.

The [Agda fixture](../examples/ShortWrites.agda) proves two properties for every sequential model handler that answers each request once. Concatenating the prefixes reported as accepted with the returned suffix recovers the input in order. The number of answered requests is at most the original byte count, including the final attempt if it stops with an error. That last attempt requires at least one byte still on offer.

A target adapter must establish what its sink accepted. A suffix witness proves a fact about the list alone. If a failure leaves the accepted count unknown, this protocol cannot promise a safe retry from the whole offer. If the write is still pending, the executor retains any borrow of the source bytes. A single request may wait indefinitely. Retrying a fixed number of times can use ordinary recursion on that count. Retrying indefinitely without progress needs an [explicit execution contract](#unbounded-repetition).

## Unbounded repetition

A Sigmal program can run an infinite loop only through an explicit effect system that supports unbounded repetition. For example, an HTTP server can supply a listener and a connection-handling function to a server effect. Constructing this description terminates. At execution time, the target accepts a connection, runs the computation described by the function for that connection, and returns to the accept operation. It can do this indefinitely, even when each individual request completes.

For one connection, the server can use a network capability to obtain request bytes and pass them to a pure parser of type `Bytes -> Result Request ParseError`. The parser needs only the bytes. The server inspects its result and chooses the next effect, such as writing a response or closing the connection.

An ordinary `Free` request can ask for a `Nat` and then issue exactly that many further requests. Every completed path in this example is finite, even though no natural number bounds their lengths for every possible answer. The [tree recursor](core/kernel-inductives.md#a-tree-with-no-finite-bound-on-branch-length) shows how this works. A server that keeps accepting connections needs a different execution contract. Its handler can return to the accept state after each connection, and the connection-handling function terminates each time it constructs a computation.

### Repeating a scalar step

A [server step](running-compiler.md#repeating-a-server-step) takes a counter and describes one accept, one call to a handler and one close. It ends with one of two results. `done status` stops the server. `again next` asks the handler to run the same step with a new counter. A [pure interpreter](../examples/serve-proof.sigmal) records either result as the last event in a finite trace. Only the execution handler can start another step.

The compiler’s synchronous handler binds one operation field to repetition. For scalar inputs `A` and `B` and answer type `R`, this field has type `A -> B -> R`. It takes every scalar input in order and has no continuation. With no inputs the field has type `R`. The next step receives all the new values together. For example, `again y x` exchanges two inputs of the same type. The caller supplies the same callbacks and memory grants throughout the run.

The contents of ordinary RAM can change between requests. In the [buffer example](../examples/refill.sigmal), a callback writes a byte, the step copies it to a second position, and a fold reads both. The [caller](../examples/check-refill.c) gives all three operations and the callback access to the same two bytes. They must stay unchanged during each fold. The next callback can refill the buffer as soon as that fold completes.

Each finite prefix follows the order of the requests in its steps. A callback can block, and a server can complete any number of steps without ever choosing `done`. This contract promises neither progress nor automatic cleanup. The example explicitly closes each connection before it stops or repeats.

### A reference execution for a repeating handler

Here is a sequential server protocol that an environment can supply. Its connection function has interface `Connection -> M (Result Unit E)`. The server owns the accepted connection. The callback borrows it for one execution of its returned description, including any pending accesses. Once those accesses have finished and the callback returns, the server releases the description. The final `Result Unit E` retains no borrow. In this example, accept and close can wait, and both succeed if they complete.

| Current state and event | Next state and observation |
| --- | --- |
| Ready to accept | Issue one accept request and record it as pending. |
| A pending operation has no answer | Keep its current state. A poll issues no second request and invokes no continuation. |
| Accept delivers connection `c` | Keep `c` in the server’s active scope, lend it to the callback, construct its description once, and run it. |
| The callback finishes with `Ok unit` or `Err e` | End the borrow, issue one close for `c` through the scope-exit handler, and keep the callback result while close is pending. |
| That close completes after `Ok unit` | Become ready to accept again. |
| That close completes after `Err e` | Finish with `Err e`. |
| The target executes an abort | End this execution. External reclamation follows the target’s abort contract. |

A trace records when the server issues an accept, invokes a callback, or submits a close. With successful callbacks on connections `a` and `b`, two acknowledged closes, and no third answer, the trace is `accept, handle(a), close(a), accept, handle(b), close(b), accept`. Further polls leave that accept pending. If the second callback returns `Err e`, the trace ends at `close(b)`. The error reaches the caller only when that close completes. If the target aborts during the callback, there is no ordinary close for `b`. If it aborts while close is pending, the trace already contains `close(b)` and the server submits no second close. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) · [Abort at a boundary](errors.md#executing-an-abort-at-a-boundary)

The [checked server model](../examples/ServerExecution.agda) numbers successive accepts within a single run so that two deliveries of the same connection value remain distinguishable. An acknowledgement belongs to the pending operation for its ticket. The model proves that every finite run issues each ticket’s actions in order and at most once. Any finite number of unanswered polls preserves the trace. For every finite list of connections the model also constructs a successful run that issues one more accept and leaves it pending. These statements impose no deadline on an accept or close. Each transition and finite trace is total. The explicit effect handler can keep executing.

A generic sequencing dictionary need not implement this protocol. A library that requires exactly one response to each completed request must specify that behavior in its handler contract. A continuation that holds an exclusive borrow can be retained only while its grant remains live. Running it twice in succession needs a reusable handle and completion of the first run. Starting both runs with overlapping exclusive access fails the ownership requirement. Skipping a continuation does not by itself cancel work already using its captures. [Borrowed actions](region-borrows.md#moving-and-running-a-borrowed-action)
