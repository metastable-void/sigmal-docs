# Termination of the finite function fragment

For the [kernel terms for functions and local definitions](kernel.md), every sequence of β contractions, let contractions, and definition unfoldings starting from a well-typed term is finite. This includes reducing inside a domain, a lambda’s result annotation, or an unused initializer. The argument assumes concrete finite universe levels, a finite, well-formed context, and declarations whose types and transparent bodies all belong to the same fragment. A finite level is a natural number, and every such level has a successor. A nonrecursive definition can use earlier declarations. Rigid declarations have no computation rule.

## Translation into a normalizing calculus

Translate raw source terms into the pure type system λC<sup>∞</sup> as the target. Its sorts include a predicative hierarchy with successors and products at the maximum of the two levels. Every well-typed target term is strongly normalizing for β-reduction, including under binders. The translation of local definitions follows Severi and Poll. Sigmal’s explicit lambda result annotation needs one further application of the identity function. [Severi and Poll, Theorem 7 and Definition 27](https://www.cs.ru.nl/E.Poll/papers/dpts.pdf) · [Luo, *ECC, an Extended Calculus of Constructions*](https://www.cs.rhul.ac.uk/~zhaohui/LICS89.pdf)

Write `A*` for the translation in the current environment. A source assumption becomes a target assumption of its translated type. A definition also gets a fresh target assumption, which keeps later binder references at the same de Bruijn indices. Each use of the definition translates to its initializer, shifted past the new binder. A rigid declaration is an assumption of its translated type.

| Source form | Target term |
| --- | --- |
| `(U i)` | Sort `i + 1`. All source universes map into the predicative part of the target. |
| `(Pi x A B)` | `Π x : A*. B*`, translating the codomain under the assumption `x`. |
| `(app f a)` | `f* a*`. |
| `(lam x A B t)` | `λ x : A*. (λ y : B*. y) t*`, translating both `B` and `t` under `x`. |
| `(let x A v t)` | `(λ z : A*. b) v*`, where `b` is the translation of `t` with `x` mapped to `v*`. The binder `z` is unused. |

Translation commutes with capture-avoiding substitution. Translating `t[a/x]` gives the same term, up to binder names, as translating `t` with `x` mapped to the translation of `a`. This follows by induction on the syntax. Under a fresh binder, weaken the translation of the argument. In a nested let, apply the induction first to its initializer, then to its body with that translated initializer in the environment.

### Typing the translation

The typing proof takes a valid source context and a derivation of `t : A`. It constructs a valid target context and a derivation of `t* : A*`. A source product at level `max(i, j)` translates to a target product at `max(i + 1, j + 1)`, exactly one level higher. In a lambda the body has type `B*`, so applying the identity at `B*` preserves its type. Application translates the substitution into the codomain. At a source conversion, the two translated types have a common target β-reduct. [Checked typing translation](../../examples/TranslatedTyping.agda)

A local definition can appear in the result type as well as in the body. For a source let whose body has type `B`, the proof checks the translated body under the fresh target assumption and establishes that its translated type has a sort. This types the target lambda. Applying it to `v*` gives the translation of `B[v/x]`. For example, under `A : U 0`, take `let T : U 0 = A in (lam x T A x)`. The source body has type `T` and its result annotation is `A`. Both translate to the same variable, and the target application has type `Π x : A. A`. [Worked alias derivation](../../examples/TranslatedTyping.agda)

### Why the target terminates

The [Agda proof](../../examples/TargetNormalization.agda) establishes strong normalization for the target’s own typing and β rules. It reuses the [reducibility candidates](record-normalization.md#interpreting-a-type) from the proof for dependent records. A candidate describes a class of strongly normalizing terms and specifies what happens when we use them, for example by applying a function.

The two fixtures have separate raw syntaxes. The [embedding](../../examples/TargetEmbedding.agda) copies each target term into the syntax used by the candidates. It commutes with substitution and maps every target β-step to one ordinary contraction. The target lambda has no result annotation. Its representation puts an inert `U 0` in that slot. Only the target typing derivation tells us the actual result type.

For example, take a lambda whose parameter has type `U 1` and whose body returns that parameter. The result type can be `(λ Z : U 2. Z) (U 1)`. It reduces to `U 1`. The [test](../../examples/TargetNormalization.agda) uses this conversion while leaving the inert slot untouched.

The proof proceeds by induction on target typing. Substitute a member of the appropriate candidate for each variable. At a lambda, check the body at its declared result type for every such argument. At a conversion, the two types reduce to a common term, so [agreement](record-normalization.md#a-record-with-two-declaration-orders) transfers membership. The resulting term belongs to its type’s candidate and hence strongly normalizes.

Every valid context admits such a substitution. Each assumption’s type has a universe, so the induction gives it an interpretation after substituting for earlier assumptions. Every candidate contains the raw variable at index zero. We can use that same variable as a witness each time, since this argument needs only membership. Every original contraction survives substitution. An infinite reduction of the original term would therefore give an infinite reduction of the instance.

This supplies `TargetNormalization` to the [typing translation](../../examples/TranslatedTyping.agda). For the corresponding result in ECC, see [Luo, rules in §2 and Theorem 3.3](https://www.cs.rhul.ac.uk/~zhaohui/LICS89.pdf).

## Accounting for each reduction

Applying a translated lambda takes two target β-steps. The first supplies the argument to the translated body and its annotation. The second removes the identity at that annotation. Contracting a translated let takes one β-step, leaving its body with the initializer already supplied. A reduction inside an annotation or initializer also has a place to run. In particular, if a let initializer changes, reduce its translated argument and replay the change in each copy used in the translated body. The argument is present even when there are no such copies.

The [checked simulation](../../examples/FiniteTranslation.agda) proves that translation commutes with renaming and substitution and sends every single β or let contraction to a nonempty sequence, wherever it occurs. The fixture reuses the raw term syntax. In a target lambda it fills the result-annotation slot with a fixed universe. Dropping that inert slot gives an ordinary lambda. A second proof checks that every translation belongs to this target grammar and that every raw step from such a term is a β-step whose result stays in the grammar. This connects the reduction relation used in the simulation to the one in the target normalization theorem. [Target grammar and reduction](../../examples/FunctionTarget.agda)

Unfolding a defined variable can take zero target steps. To bound a sequence of these unfoldings, give an assumption weight 1. Give a definition whose initializer weighs *w* in the preceding context weight *w* + 1. Each compound term weighs one plus the sum of its children’s weights. Measure each child in the context where it occurs. Crossing a binder shifts the references to earlier variables and preserves their weights.

For example, in the context `A : U 0, T : U 0 = A`, consider `let X : U 0 = T in (Pi x X X)`. Unfolding the initializer `T` to `A` takes its weight from 2 to 1. Both uses of `X` in the product now weigh 2 instead of 3. The whole let drops from 11 to 8. For an arbitrary body, lowering a variable’s weight can only lower or preserve the body’s weight. The initializer itself strictly decreases even if the body never uses it. The Agda proof checks this decrease for a lookup in every reduction position and derives termination of lookup-only reduction on raw terms. [Local unfolding proof](../../examples/LocalUnfolding.agda)

The [contextual simulation](../../examples/ContextNormalization.agda) translates a term after expanding the definitions in its context. It checks every source reduction against two possibilities. A β or let contraction, even inside an unused initializer, takes at least one target step. Unfolding a variable leaves the translation equal and strictly decreases the source weight. A let body is the delicate case. The proof shows that the term translated under the new definition is exactly the body inside the target lambda. This lets it follow a reduction beneath that binder, including an unfolding of the newly defined variable.

To obtain termination in the form the checker needs, start with accessibility of the translated term. This means that every target step leads to another accessible term. The proof first extends this induction principle to nonempty paths. For a source contraction it descends along the corresponding target path and starts afresh at the new source weight. For a lookup it keeps the same target and descends on the weight. Together these two inductions give `Terminates` for the source term. The [target proof](#why-the-target-terminates) supplies the initial accessibility evidence for the translated term.

Source conversion also survives translation. The proof expands the local context, takes a common source reduct of the two terms, and follows each reduction path to its translation. Both translated terms thus reach the same term by target β-reduction. [Conversion proof](../../examples/ContextNormalization.agda)

The reverse implication fails on raw input. Compare `(lam x (U 0) (U 0) x)` with `(lam x (U 0) (U 1) x)`. The source checker accepts the first and rejects the second because `x` has type `U 0`. Both raw terms are in source normal form and their result annotations differ. In the target, one β-step under each lambda removes the identity at its result annotation. Both give `λ x : (U 1). x`. A checker must validate the source annotations and use [source conversion](kernel.md#what-conversion-of-two-products-tells-the-checker) when comparing them.

For simple types with a nondependent natural-number recursor, a separate [strong normalization proof](kernel-inductives.md#termination-under-every-reduction-order) bounds every reduction sequence. Extending the dependent function argument to inductive recursors, symbols with computation rules, and inferred infinite levels remains open.

The [type inference procedure](kernel.md#checking-raw-input) normalizes types for which it already has typing evidence. A [whole-check proof](kernel.md#when-a-finite-allowance-settles-the-whole-check) follows its successive queries to show that inference and replay each finish at a finite allowance. The same argument covers [computing a checked body’s value](kernel.md#computing-the-result-after-checking-local-bindings), even when checking its type takes fewer steps. When a consumer [checks a dependency assignment](../checked-interfaces.md#interpreting-a-producers-dependency-references), it can also compare two definition bodies already checked at a common type. The same termination argument applies to both bodies. A bounded check can report exhaustion before their comparison finishes.

## Why no closed function can return an inhabitant of every small type

Suppose a closed function `choose` in the finite function fragment had type `(Pi A (U 0) A)`. Introduce a fresh type `X : U 0` and apply the function to `X`. This gives a term of type `X` in a context containing only the type variable `X`. By the [typing translation](#typing-the-translation) and [target normalization](#why-the-target-terminates), it reduces to a normal form. Each reduction preserves its type. Using a fresh type variable makes the argument work in this fragment before any inductive family such as `Empty` has been added.

What could that normal form be? The context variable `X` itself has type `U 0`. Universes and products also have universe types. A lambda has a product type. The variable `X` is a normal form distinct from every universe and cannot convert to a product. A let would still reduce. For a normal application, inspect its operator, which must itself be normal and have a product type. Induction on its typing derivation leaves only a lambda, so the application would contain a β-redex. These cases leave no normal term of type `X`. [Conversion at a product](kernel.md#what-conversion-of-two-products-tells-the-checker)

The [Agda proof](../../examples/ProfileAssumptions.agda) therefore rules out every closed candidate for `choose` in this fragment. It also applies after adding any finite sequence of opaque parameters with [checked witnesses](index.md#justifying-an-opaque-declaration) in the original empty context. Given a particular raw candidate, sufficiently increasing the replay allowance eventually produces a rejection. The allowance can depend on the candidate. Extending this result to the full language requires the corresponding arguments for its other formation and computation rules.

The ordinary identity function illustrates what a caller can supply. It takes both `A : $ { 0 }` and `x : A`, and its body returns `x`. The finite checker accepts the identity. It rejects an attempted `choose` whose body returns `A`, since that body has type `$ { 0 }`.

The same argument rules out a [general fixed-point operator](index.md#why-pure-code-has-no-general-fixed-point-operator) at every fixed finite level. Giving it the identity on `X` would supply the impossible inhabitant. The result still holds after adding opaque declarations with checked witnesses.

The [proof with dependent records](kernel-records.md#why-records-cannot-supply-a-value-of-every-type) reaches the same conclusion, including with [joint witnesses for opaque parameters](kernel-records.md#what-opaque-parameters-change). It proves [strong normalization](record-normalization.md) directly for the finite calculus with resolved record keys. That calculus expands local definitions before comparison. The translation in this chapter also accounts for individual lookup steps.

## What can a closed polymorphic function return?

Fix a finite level *u*. Suppose a compile unit supplies a closed function `f` of type `(A : $ { u }) -> A -> A`, with its definition and dependencies checked in the finite function fragment. Then `f A x` converts to `x` for every checked caller. At the type with **two** value arguments, `(A : $ { u }) -> A -> A -> A`, each closed implementation selects a fixed argument position. Different implementations can select different positions.

```sigmal
left = \ (A : $ { 0 }) (x : A) (_y : A) -> A = x;
right = \ (A : $ { 0 }) (_x : A) (y : A) -> A = y;
&{ left = left; right = right; }
```

To see why the position stays fixed, check the application with a fresh `X : $ { u }` and fresh variables `x : X` and `y : X`. Normalize it in that context. The preceding argument for terms of type `X` now has two additional normal forms, `x` and `y`. Neither variable can serve as the operator of a normal application because its type `X` is rigid. Whichever variable the function returns, substituting the caller’s type and values preserves the conversion. The choice therefore applies even to callers that pass two equal values, where the result alone cannot reveal the selected position. With one value variable only that variable can be returned. [Checked proof and replay cases](../../examples/FunctionSelectors.agda)

The [record proof](kernel-records.md#can-a-record-change-which-argument-a-function-returns) gives the same result for functions that use dependent records internally. [Strong normalization](record-normalization.md) supplies a normal form for the call on fresh arguments.

With any number of value arguments, we can stop as soon as the head stops reducing. A stuck application would need a variable of function type at its head. The context has none. In the [local symbol example](symbols.md#where-a-returned-local-key-comes-from) at level zero, the [head evaluator](../../examples/SiteSelection.agda) therefore returns one of the inputs. Every step it takes is a source reduction, so the run on a checked body is finite. A large enough allowance covers both the initial check and the head evaluation. Any two successful runs select the same position because distinct variables are distinct normal forms.

The closed-definition requirement matters when checking a separate unit. Suppose its context contains `E : $ { 0 }`, `e : E`, and a function parameter `f : (A : $ { 1 }) -> A -> A`. The application `f ($ { 0 }) E` is a small type. With the ordinary identity supplied as a transparent definition, that type reduces to `E`, so `e` checks there. With only the parameter, the application has a variable at its head and the same check fails. A caller with a checked proof that the two types are equal can transport `e` along the proof. [Opaque declarations](index.md#justifying-an-opaque-declaration) · [Conversion and proofs](type-system.md#conversion-and-proofs)

The equation concerns the applied function. At each fixed finite level, β-reduction, let reduction, and unfolding give the result with the arguments still bound. Substitution gives the result at the call. Comparing two unapplied functions still uses the [ordinary conversion rules](type-system.md#conversion-and-proofs). A profile extending the fragment with operations that inspect types or supply values at an abstract type needs a new argument for its normal forms.

## Which call needs the definition?

In the [three-unit identity example](../compile-units.md#using-one-import-at-two-universe-levels), one call computes a **type** and the others compute **values**. The difference matters at `answer : Selected = number;`.

Take any finite level *u*, a type `A : $ { u }` and a value `x : A`. Write `f` and `g` for functions with the identity signature at *u* and its successor respectively. Even with both bodies hidden, the signatures suffice for three judgments.

| Binding | Expression | Type |
| --- | --- | --- |
| `number` | `f A x` | `A` |
| `Selected` | `g ($ { u }) A` | `$ { u }` |
| `again` | `f Selected` | `Selected -> Selected` |

The initializer of `answer` checks **if and only if** `Selected` converts to `A`. Necessity follows from uniqueness of the type of `number` up to conversion. For sufficiency, convert its known type `A` to `Selected`. The same equation lets the caller use `again answer` at `A`.

With the identity body for `g`, two β-steps give that equation. If `f` is still a parameter, the result stays at `f A (f A x)`. Giving `f` the identity body reduces it to `x`. The [proof for these particular bodies](../../examples/FunctionSelectors.agda) uses direct reductions at every finite *u*. It needs no termination premise for arbitrary closed functions.
