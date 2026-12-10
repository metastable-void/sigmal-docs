# Pure core

Sigmal's core is a minimal Calculus of Inductive Constructions (CIC). Terms include types, functions, proofs, and data. The same calculus defines their types and how they evaluate. The core can serve as a foundation for a future proof assistant. Tactics and proof automation are outside the current specification.

## Evaluation

Sigmal is total. Evaluation of every well-typed Sigmal term terminates. Pure evaluation admits no infinite loops or unrestricted recursion. A general fixed-point combinator such as the Y combinator is neither provided nor definable. Structural recursion follows the [recursor generated for the inductive type](type-system.md#structural-recursion-and-induction). For example, a list constructor exposes its tail as a child, so a function processing the list can recurse on that tail.

Evaluation is pure and gives the same value for the same inputs. An infinite loop requires an [explicit effect system](../effects.md#unbounded-repetition). A term can construct a description of repeated work in finitely many steps. Executing that description on the target can repeat the work indefinitely.

The type checker uses definitional equality to compare terms by reduction and structure. A claim that needs reasoning beyond this comparison requires an explicit witness. For example, a program can use a proof of equality to transport a value from one type to another.

The [kernel rules for functions and local definitions](kernel.md) show how the checker types an elaborated term and substitutes an argument into a dependent result type.

## Compile-time normalization

A projection key can be any const-normalizable expression of type `Sym`. The level expression in `$ { e }` can be any const-normalizable `Nat`. The checker can also [infer level ω](type-system.md#functions-over-finite-universe-levels) for a function type that ranges over all finite levels. A generic definition may use parameters in either expression. At each concrete use, after substituting the arguments, the projection key must normalize to a symbol naming a field of the record, and the universe level must normalize to a natural number. For example, a definition may use `$ { n }` with a parameter `n : Nat`. An argument that normalizes to `2` gives `$ { 2 }`. A value available only at runtime cannot supply that level.

```sigmal
settings = &{ level = 1; };
key = .std.core.TextSym "level";
$ { settings.@{ key } }
```

The projection uses the symbol bound to `key`, so it selects `settings.level`. That field contains `1`, making the final expression definitionally equal to `$ { 1 }`. Compile-time normalization can evaluate pure descriptions of operations without invoking their device or OS handlers.

The [type system](type-system.md) defines conversion and the types of levels and keys. [Surface syntax](syntax.md) gives their spelling.

## Host implementations and definitional equality

A function supplied only by the host is opaque to the type checker by default. The checker can use the function’s declared type to check a call. Using the result as [evidence for a theorem](type-system.md#host-supplied-evidence) requires a separate justification. To reduce that call during normalization, it needs a Sigmal definition or a pure, total reduction rule specified by the interface and explicitly trusted by the checker. Providing executable host code does not add a reduction rule.

For example, suppose a Sigmal library defines `inc : Nat -> Nat` as the successor function. The checker uses that definition to reduce `$ { inc 1 }` to `$ { 2 }`. Compiled code may use a host implementation that agrees with the definition. If `inc` has only a host implementation and no trusted reduction rule, `inc 1` still has type `Nat`, but `$ { inc 1 }` fails to typecheck because its level cannot normalize to a concrete number.

Allocation and device access remain explicit effects. The checker can normalize a description of a read without executing the read or using its runtime result in a proof.
