# Pure core

Sigmal's core is a minimal Calculus of Inductive Constructions (CIC). Terms include types, functions, proofs, and data. The same calculus defines their types and how they evaluate. The core can serve as a foundation for a future proof assistant. Tactics and proof automation are outside the current specification.

## Evaluation

Sigmal is total. Evaluation of every well-typed Sigmal term terminates. Pure evaluation admits no infinite loops or unrestricted recursion. A general fixed-point combinator such as the Y combinator is neither provided nor definable. Recursive definitions must justify termination, for example by recurring on the tail of a finite list.

Evaluation is pure and gives the same value for the same inputs. An infinite loop requires an [explicit effect system](../effects.md#unbounded-repetition). A term can construct a description of repeated work in finitely many steps. Executing that description on the target can repeat the work indefinitely.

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
