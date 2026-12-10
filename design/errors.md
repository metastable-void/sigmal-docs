# Errors and abort

## Recoverable errors

A function that can report a recoverable failure returns `Result A E`. This is an ordinary inductive type with two constructors. `Ok` carries a value of type `A` and `Err` carries an error of type `E`. Both are values that pure code can construct and inspect.

Propagation uses exhaustive matching. Suppose `result` has type `Result A E` and `next` has type `A -> Result B E`. With the constructors in scope, the following expression has type `Result B E`.

```sigmal
^ result {
  Ok(x)  => next x;
  Err(e) => Err e;
}
```

The error branch returns the error to the caller without invoking `next`. A caller can instead recover by computing a value in that branch. If its interface uses a different error type, it must convert the error explicitly. Any future shorthand for propagation must desugar to this match.

An effectful operation can return `M (Result A E)`. Its continuation receives the `Result` when the operation completes and can use the same match. When an offset lies outside a checked region, the [bounded-region read](machine-and-memory.md#bounded-region-reads) returns `Err OutOfBounds` before it issues a load. The caller can match on that result on every target. A trap during a raw load follows the [target contract](machine-and-memory.md#raw-memory-access) and supplies no `Err` value to that match.

## Abort

A target may supply an explicit abort capability for unrecoverable failures. A panic operation using that capability constructs a computation of type `M A`. Executing the abort stops that computation before its continuation receives an `A`. Constructing the description obeys the ordinary [totality rule](core/index.md#evaluation), so panic cannot supply a missing value or proof in the pure core.

Returning `Err e` gives the caller a value to inspect. Executing an abort offers no such recovery through `Result`. Whether a target also supports stack unwinding is an [open design question](open-questions.md).
