# Pure core

Sigmal's core is a minimal Calculus of Inductive Constructions (CIC). Terms include types, functions, proofs, and data. The same calculus defines their types and how they evaluate. The core can serve as a foundation for a future proof assistant. Tactics and proof automation are outside the current specification.

## Evaluation

Every well-typed pure term terminates. Evaluating a term has no side effects, and the same inputs give the same value. Recursion in the core must justify termination. A core term can describe a computation that waits for input. An [effect handler](../effects.md) can translate that description into a target computation. Executing the computation on a machine may wait indefinitely.

The type checker uses definitional equality to compare terms by reduction and structure. A claim that needs reasoning beyond this comparison requires an explicit witness. For example, a program can use a proof of equality to transport a value from one type to another.

## Compile-time normalization

A projection key can be any const-normalizable expression of type `Sym`. A universe level can be any const-normalizable expression of type `Nat`. A generic definition may use parameters in either expression. At each concrete use, after substituting the arguments, the projection key must normalize to a symbol naming a field of the record, and the universe level must normalize to a natural number. For example, a definition may use `$ { n }` with a parameter `n : Nat`. An argument that normalizes to `2` gives `$ { 2 }`. A value available only at runtime cannot supply that level.

```sigmal
settings = &{ level = 1; };
key = .std.core.TextSym "level";
$ { settings.@{ key } }
```

The projection uses the symbol bound to `key`, so it selects `settings.level`. That field contains `1`, making the final expression definitionally equal to `$ { 1 }`. Compile-time normalization can evaluate pure descriptions of operations without invoking their device or OS handlers.

The [type system](type-system.md) defines conversion and the types of levels and keys. [Surface syntax](syntax.md) gives their spelling.
