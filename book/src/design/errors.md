# Errors and abort

## Recoverable errors

A function that can report a recoverable failure returns `Result A E`. This is an ordinary inductive type with two constructors. `Ok` carries a value of type `A` and `Err` carries an error of type `E`. Both are values that pure code can construct and inspect.

Propagation uses exhaustive matching. Suppose `result` has type `Result A E` and `next` has type `A -> Result B E`. The pattern keys come from `Result A E`. The error branch constructs a value at the new success type `B`.

```sigmal
^ result {
  Ok(x)  => next x;
  Err(e) => Result.Err B E e;
}
```

The error branch returns the error to the caller without invoking `next`. A caller can instead recover by computing a value in that branch. If its interface uses a different error type, it must convert the error explicitly. Any future shorthand for propagation must desugar to this match.

An effectful operation can return `M (Result A E)`. Its continuation receives the `Result` when the operation completes and can use the same match. When an offset lies outside a checked region, the [bounded-region read](machine-and-memory.md#bounded-region-reads) returns `Err OutOfBounds` before it issues a load. The caller can match on that result on every target. A trap during a raw load follows the [target contract](machine-and-memory.md#raw-memory-access) and supplies no `Err` value to that match.

Returning an `Err` from a safe scope follows the same [scope-exit cleanup rule](ownership.md#scope-exit-cleanup) as returning an `Ok`. For example, if the scope still owns an OS handle and its close is infallible, the effect handler closes the handle before delivering either result to the caller. With fallible cleanup, the [resource API's reporting policy](ownership.md#cleanup-order-and-failure) receives both the body and cleanup outcomes. An error payload can itself own a resource. Returning that payload transfers its obligation to the caller. [A firmware load error carrying a handle](operating-systems.md#when-a-failed-load-supplies-an-image-handle)

### Where propagation stops

Suppose a read returns a byte or a `ReadError`. A successful read sends the byte to storage. Either outcome must reach an audit operation, which accepts the application’s result type. The caller supplies a conversion `fromRead : ReadError -> AppError` and a sequential dictionary `m` that runs each completed operation’s continuation once. Here `read` has type `M Input`, `store` has type `U8 -> M Output`, and `audit` has type `Output -> M Unit`.

```sigmal
Input = Result U8 ReadError;
Output = Result Unit AppError;
continue = \ (input : Input) -> M Output = ^ input {
    Ok(b) => store b;
    Err(e) => m.pure Output (Result.Err Unit AppError (fromRead e));
};
finish = \ (out : Output) -> M Output =
    m.bind Unit Output (audit out) (\ (_ignored : Unit) -> M Output = m.pure Output out);
m.bind Output Output (m.bind Input Output read continue) finish
```

If the read fails, `continue` returns the converted error without requesting a store. The outer `bind` still passes that result to `finish`, so the audit sees the error. If the read succeeds, the audit sees whatever the store returned, including a storage error. An abort that prevents the read from returning reaches neither continuation. Omitting `fromRead` fails type checking when the two error types differ.

The [Agda trace fixture](../examples/ErrorContinuation.agda) checks both returning paths for every read error, byte, and store result. Its sequencing operation appends the second run’s events to the first run’s events. A dictionary with a different implementation needs its own argument for the same observations. [Laws and optimization](typeclasses.md#laws-and-optimization)

## Abort

A target may supply an explicit abort capability for unrecoverable failures. A panic operation using that capability constructs a computation of type `M A`. Executing the abort stops that computation before its continuation receives an `A`. Constructing the description obeys the ordinary [totality rule](core/index.md#evaluation), so panic cannot supply a missing value or proof in the pure core.

Returning `Err e` gives the caller a value to inspect. Executing an abort offers no such recovery through `Result`. Whether a target also supports stack unwinding is an [open design question](open-questions.md).

### An abort request with an empty answer type

Suppose an operation signature provides `stop : Op Empty`, where `Empty` has no constructors, and its handler contract says that executing `stop` aborts. With the book’s [Free construction](effects.md#the-free-construction), a library can describe that request at any small result type.

```sigmal
stopAt = \ (Op : $ { 0 } -> $ { 0 }) (stop : Op Empty) (A : $ { 0 }) -> Free Op A =
    Free.Step Op A &{
        X = Empty;
        op = stop;
        k = \ (x : Empty) -> Free Op A = ^ x {};
    };
```

The continuation checks by empty elimination. Its result type is `Free Op A : $ { 1 }`, so its constant motive returns a type at level one. Applying `stopAt Op stop Empty` constructs a request description. A pure function promising to extract an `A` from *every* `Free Op A` could be applied to this description to produce an inhabitant of `Empty`. Thus such an extractor and the supplied request together imply a contradiction. [Empty elimination](core/indexed-elimination.md#equality-and-empty-elimination) · [When a handler can return a pure value](effects.md#when-a-handler-can-return-a-pure-value)

A synchronous model can interpret a computation with one of two outcomes, `Returned a` or `Halted reason`. On a returned answer the interpreter runs the request’s continuation. On a halt it returns the reason immediately. For example, if a request expects `Unit` and halts with reason `first`, a continuation that would halt with reason `later` never runs. If a read instead returns `Returned (Err e)`, the continuation receives that error value and can audit it. The [checked fixture](../examples/EmptyAnswer.agda) verifies both cases and the effect of binding a further continuation after `stopAt`. If the reason type is itself empty, the model can extract a pure result by empty elimination in the halt branch. A target’s contract still determines when an operation aborts, waits, or releases a resource.

### Executing an abort at a boundary

A build binding for a function that can abort must account for that outcome. A normal ABI return is possible only when the computation produced a value of the declared result type. For an abort-only binding, execution passes control to the supplied abort handler and never runs the ordinary continuation. In particular, a caller borrowing a buffer until normal return cannot assume that a pending device access has completed just because abort was requested.

For example, suppose `read` has type `M (Result U8 E)` and a continuation starts a second read on `Ok`. If the first operation completes with `Err e`, a matching error branch can return `Err e` and skip the second request. If the target aborts during the first operation, neither match branch receives a value. A binding that promises an ordinary C result must specify how it handles the terminal outcome, for example by transferring control to a nonreturning target handler. Cross-language unwinding requires a separately declared ABI and cleanup contract on both sides. [Borrow release](region-borrows.md#when-a-pending-operation-releases-a-borrow) · [Foreign binding descriptions](ffi.md#logical-binding-description)
