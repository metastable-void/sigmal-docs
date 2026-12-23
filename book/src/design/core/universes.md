# Universes

Write a finite universe as `$ { e }`, where `e` is a const-normalizable term of type `Nat`. The hierarchy is predicative. A universe belongs to the next universe, as in `$ { 0 } : $ { 1 }`. Under a static parameter, the checker can compare two checked level expressions while they still depend on that parameter. When a use requires level 2, the expression must convert to the numeral `2`. For example, with natural-number addition bound to `+`, `$ { + 1 1 }` and `$ { 2 }` specify the same universe. [Forwarding a stored level](kernel-records.md#forwarding-a-stored-level)

## Maximum of two levels

Suppose `A : $ { u }` and `B : $ { v }`. The checker assigns `A -> B` level `u ⊔ v`, the larger of the two levels. The book also writes this maximum as `max(u, v)` in level calculations. Neither spelling requires a binding in the program. For an unknown finite level `u`, the checker still has `0 ⊔ u = u`, `u ⊔ u = u` and `u ⊔ S u = S u`, in either operand order.

In a source annotation `$ { e }`, the checker compares the value of `e` with the inferred level by conversion. Suppose the local function `max` computes the maximum of two natural numbers by matching on its first argument, returning the second at zero.

```sigmal
Product : $ { max 0 1 } = Nat -> $ { 0 };
Product
```

The call `max 0 1` reduces to 1. The type on the right has level `0 ⊔ 1 = 1`, so the annotation checks. If the local `max` returns its first argument instead, the annotation asks for level zero and fails.

Now take `u : Nat` and `A : $ { u }`. The type `A -> $ { u }` has level `u ⊔ S u`, so `$ { S u }` works as its annotation. The recursive call `max u (S u)` waits for a constructor of `u`. A proof that the call always returns `S u` adds no conversion equation. With independent parameters `u` and `v`, the checker can infer `u ⊔ v` for `A -> B` even though `$ { max u v }` fails for the same reason.

The [Agda fixture](../../examples/UniverseBounds.agda) checks these products using Agda’s level maximum. In `ProductMaximum.higher`, replacing `suc u` in the result level with `max u (suc u)` fails even with the [proof of their equality](../../examples/LevelModel.agda) in scope.

## Computing a level from another type

A local type can have a zero and a successor of its own. To use one of its values as a universe level, compute a standard `Nat`. Here `Nat` is the standard type and `S` is its successor.

```sigmal
Ticks = #{ Start; Step : Ticks -> Ticks; };
count = \ (t : Ticks) -> Nat = ^ t {
    Start => 0;
    Step p => S (count p);
};
at = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
two = Ticks.Step (Ticks.Step Ticks.Start);
at (count two) ($ { 1 }) ($ { 0 })
```

The last line returns `$ { 0 }`. The checker unfolds `count`, reduces `count two` to 2, and checks `$ { 1 } : $ { 2 }` and `$ { 0 } : $ { 1 }`. If an interface exposes only the opaque signature `count : Ticks -> Nat`, the checker cannot establish level 2 for this call. Writing `$ { two }` fails earlier, when the checker compares `Ticks` with `Nat`. The [Agda fixture](../../examples/UniverseBounds.agda) checks the converted call with cumulativity disabled. Its `asLevel` function expresses Sigmal’s finite levels in Agda. [Kernel bootstrap](kernel.md#checking-nat-before-elaborating-source-numerals)

## Crossing finite universe levels

Finite universes are exact. A term whose type is `$ { i }` checks at an expected universe `$ { j }` when the checked level expressions convert. Two expressions that normalize to the same numeral meet that requirement. A generic caller can also [forward the same static expression](kernel-records.md#forwarding-a-stored-level) on both sides. Knowing only that `i < j` leaves the required conversion unproved. This rule applies to arguments, result annotations, fields, and lexical default lookup.

For closed level expressions built from functions, local definitions, and nondependent recursion over standard naturals, comparing the two computed numerals decides conversion in that fragment. The same check works when the recursion builds a function and the level expression applies it. [Closed natural-number conversion](kernel-inductives.md#deciding-conversion-for-closed-natural-numbers)

To use a small type at a higher finite level, explicitly construct its **lift**. For finite levels `i < j` and `A : $ { i }`, the lifted type lives in `$ { j }`. It has an introduction map from `A` and an elimination map back to `A`. Unwrapping a just-wrapped value computes to the original value. A one-constructor family declared in the destination universe can provide these operations in a library. The following names stand for a lift from level zero to level one and its operations.

| Expression | Judgment |
| --- | --- |
| `identity 1 Nat 3` | Rejected. The type argument must live in `$ { 1 }`. |
| `identity 1 ($ { 0 }) Nat` | Accepted. The type argument `$ { 0 }` itself lives in `$ { 1 }`. |
| `identity 1 (Lift01 Nat) (up01 Nat 3)` | Accepted with result type `Lift01 Nat`. |
| `down01 Nat (up01 Nat 3)` | Reduces to `3 : Nat`. |

Here `identity` is the [universe-generic function](syntax.md#bindings-and-functions). The lift makes a higher-level carrier available explicitly. Its name and the names of its maps are ordinary library bindings.

### A lift as an ordinary library type

The following unit defines the lift, both maps, and the equality family used to state a round trip. It returns the proof function. The constructor stores one value of type `A`. Its type lives at level zero, which satisfies the field bound for a family declared at level one. Level zero and level one keep their usual exact meanings throughout the declaration. [Compile unit](../../examples/finite-lift.sigmal) · [Constructor field bounds](kernel-inductives.md#checking-a-directly-recursive-declaration)

```sigmal
{{#include ../../examples/finite-lift.sigmal}}
```

The [constructor tests](kernel-inductives.md#checking-constructor-types-from-source) read the declarations of `Lift01` and `Eq1` from this unit. They compare the types of `Up` and `Refl` that Rust and Agda derive before checking any calls.

For any `x : A`, the match in `down01 A (up01 A x)` reduces and returns `x`, even when `x` is a variable. Starting with an unknown `y : Lift01 A` gives a different computation. The match inside `up01 A (down01 A y)` waits for a constructor, so reflexivity alone cannot prove the round trip at `y`. The motive `Law A` makes the claim depend on the scrutinee. In the `Up(x)` branch both endpoints reduce to `up01 A x` and reflexivity checks. The equality family takes its carrier at level one because that carrier is `Lift01 A`.

A type can itself be the value being wrapped. Suppose `Lift12` is the same construction from level one to two. Since `Nat : $ { 0 }` and `$ { 0 } : $ { 1 }`, the expression `box = up12 ($ { 0 }) Nat;` binds an element of `Lift12 ($ { 0 })`. An annotation `n : box = 7;` fails because `box` has a wrapper type where the checker needs a universe. In `n : down12 ($ { 0 }) box = 7;` the annotation reduces to `Nat`. The [Agda fixture](../../examples/UniverseBounds.agda) checks both round trips and this recovered carrier with cumulativity disabled.

## Functions over finite universe levels

Suppose the universe level of a result type depends on a parameter `u : Nat`. If that level is finite for every `u`, then ω, the least infinite ordinal, bounds it for every `u`. For a product ranging over all finite levels as in `identity` below, the checker assigns level ω and checks the result type once with `u` bound. An application at a specified numeral supplies a `Nat` that converts to that numeral. An ordinary function type such as `Nat -> Nat` still lies in `$ { 0 }`.

For example, consider the type of [`identity`](syntax.md#bindings-and-functions). At a fixed level `u`, the type `\ (A : $ { u }) -> A -> A` lives one level above `u` because it quantifies over types in `$ { u }`. Binding `u` gives the full type `\ (u : Nat) (A : $ { u }) -> A -> A`. Its level is ω. A compile unit may return the function itself, store it in a record, or pass it as an argument before choosing any finite level.

The first profile has no source spelling for ω or its successors. The checker infers them when it [classifies a type](index.md#levels-in-a-judgment). Source expressions of the form `$ { e }` still require a finite natural number, so ω cannot serve as the `u` argument to `identity`. Predicativity also applies at ω. Classifying the universe at ω itself requires the higher level ω + 1. A [recursive family such as `Tele u k`](kernel-inductives.md#a-result-level-computed-from-uniform-parameters) can have a finite level `S u` at every instance while its header quantifies over all `u : Nat`.

## Storing a universe-generic function

Let `G` stand for the full type of the universe-generic identity above. The checker assigns `G` level ω. In a product whose domain and codomain levels are already determined independently of its binder, take their maximum. The same maximum rule applies to a record with a fixed finite list of independently determined field levels. For comparison, every finite level is below ω, and ω is below its successor.

| Type being classified | Level | Reason |
| --- | --- | --- |
| `&{ id : G; count : Nat; }` | ω | Its field types live at ω and zero. |
| `R -> Nat`, where `R` is that record type | ω | The domain type lives at ω and the result type at zero. |
| The universe classifying `G` | ω + 1 | The universe at ω itself has the successor level. |
| `Nat -> $ { 0 }` | 1 | The result type is a fixed universe, independent of the argument. |

Given `api : R`, the field `api.id` still has type `G`. Applying it at finite levels zero and one does not change the type of the stored field between calls. No entry in the table requires a source spelling for the universe at ω.

For an [imported function used at one argument](../checked-interfaces.md#the-level-of-a-consumer-that-returns-a-call), the domain can contribute ω even when the call returns a function whose type lives at level 4.

### A function with an empty domain

Suppose `Empty : $ { 0 }` has no constructors. The type `Empty -> $ { 1 }` lives in `$ { 2 }`. The ordinary product rule takes the maximum of zero for the domain type and two for the constant codomain type. Checking that rule requires no value of `Empty`. A program can define a function of this type by eliminating its argument.

```sigmal
T : $ { 2 } = Empty -> $ { 1 };
choose : T = \ (e : Empty) -> $ { 1 } = ^ e {};
choose
```

The empty match has expected type `$ { 1 }`. Its constant motive returns that universe, so the motive takes values in `$ { 2 }`. The empty branch map checks. Changing the annotation on `T` to `$ { 1 }` fails when the checker compares the product’s inferred universe with that annotation. The checker does not lower a type’s universe by proving that a function can never be called. The [finite checker](../../examples/FunctionNormalization.agda) accepts the level-two claim and rejects the level-one claim for any supplied small domain type. The [empty-domain fixture](../../examples/UniverseBounds.agda) also constructs the function. [Empty elimination](indexed-elimination.md#equality-and-empty-elimination)

The same reasoning gives `&{ witness : Empty; carrier : $ { 1 }; }` level two. The levels of its field types are fixed independently of the first field’s value. A genuinely varying level over a binder is a separate case. In particular, the rule below for retaining a bound over a [finite enumeration](#a-symbolic-bound-over-a-finite-enumeration) requires at least one constructor.

## Checking a symbolic product level

The level of a product over `Nat` can depend on a function supplied by the caller. For example, if `f : Nat -> Nat`, the product `\ (n : Nat) -> $ { f n }` has codomain level `S (f n)` at each `n`. Here `S` is the successor of the level, since the codomain is a universe itself. Knowing that each result is finite gives the bound ω. It does not establish that the product lives at ω.

Write `supNat(n. L)` in checker notation for the least upper bound of the finite levels `L` over `n : Nat`. For one binder, form it after checking the body level as finite with `n` bound. The [joint rule](#two-successive-natural-number-arguments) also admits nested bounds over `Nat` binders when their innermost body level is finite. The domain type `Nat` lives at zero, so its level adds nothing to this supremum. The product in the example has level `supNat(n. S (f n))`. The binder scopes over the body level. An interface may carry the checked expression and its free parameters, including `f`.

| Body level after ordinary normalization under the binder | Result for `supNat(n. L)` |
| --- | --- |
| A finite level `k` independent of `n` | `k`. The domain `Nat` is inhabited. The result can still mention outer parameters. |
| `n`, or a fixed finite number of successors of `n` | ω. These levels exceed every fixed finite bound for some `n`. |
| Any other finite level, such as `S (f n)` with `f` still a variable | Keep the symbolic supremum. A finite sample of inputs cannot decide whether its range is bounded. |

Substitute into a symbolic level as into a dependent type, avoiding capture. Reduce again after substitution. To compare two remaining `supNat` forms, use corresponding fresh binders and compare the finite body levels by conversion. Pointwise agreement asserted by a program dictionary adds no equation. An unresolved level may travel through an import or an ordinary type judgment. At a use requiring a particular level, its expression must reduce to or convert to the required one. A [consumer of an imported product](../checked-interfaces.md#replaying-a-product-whose-universe-depends-on-an-import) can check an application at zero while the product’s level remains symbolic.

For fixed product or record levels, use the [maximum of the component levels](#maximum-of-two-levels). Thus the body level for universe-generic identity is `S n` and its outer product has level ω. The universe **at** ω has level ω + 1. Successor on the outside of a supremum cannot in general move inside it. The successor of `supNat(n. n)` is ω + 1, while `supNat(n. S n)` is ω. Neither internal level is a `Nat` that can be passed to `$ { … }`. The unary `supNat` rule has a pointwise finite body. The joint rule closes several `Nat` binders around one finite body. Neither rule assumes inhabitants of another binder type.

A product with domain level ω and a pointwise finite codomain level has level ω, even when that finite level depends on the argument. The domain already supplies the maximum. For example, this rule types the [projection function on a record carrying its own level](kernel-records.md#a-universe-level-stored-in-a-record).

### Bounds over other domains

The first profile also keeps a symbolic bound over any checked binder domain when the body level depends on that binder and is structurally at most ω. Finite `Nat` levels, maxima of them, and bounds whose bodies meet the same test qualify. A successor outside a bound that may reach ω does not qualify. Take the maximum with the domain type's level as for every product. If the body level does not use the binder, keep that level without making a bound; this includes the constant codomain over `Empty` above.

For example, [the grid function](../examples/grid-level.sigmal) accepts `level : Nat -> Nat -> Nat` and then a record whose `Cell` field lives in `$ { level row column }`. The record's level has a bound over `row` and `column`. The enclosing product keeps a bound over the function-valued `level`, whose body is at most ω. A dependent record selector of another checked type follows the same rule. Two retained bounds compare by conversion of their domains and bodies under corresponding binders. A use demanding one finite level or exactly ω must establish that conversion; knowing only that the bound is at most ω does not suffice.

Over a general domain, the retained bound is a formal upper bound for the body level at each well-typed argument. It need not be the least numerical bound, and an empty domain does not make it zero. The checker keeps an independent body level unchanged, including over `Empty`. This preserves that result when substitution later makes a dependent body independent. The first profile rejects a dependent bound when its body is not structurally bounded by ω. This can reject a mathematically finite level when proving that fact would require inspecting an enumeration. It does not form a generic type constructor that would require a dependent bound at ω + 1. [Type constructors at inferred levels](../implementation-gaps.md#k3-universe-formation)

Any model of this rule must interpret the product over all finite levels as a type in the universe at ω. Taking only the union of types already assigned finite levels would omit that product. This is a closure requirement on a model of Sigmal. The finite-level checking rule still requires an explicit lift when the levels differ.

### When a closed bound stays symbolic

A product can have no free parameters and still have a symbolic level. Consider two definitions by natural-number recursion.

| Function | At zero | At `S k` | Least upper bound of `S (f n)` |
| --- | --- | --- | --- |
| `slowZero` | `0` | `slowZero k` | 1 |
| `pred` | `0` | `k` | ω |

[Induction](../../examples/UniverseBounds.agda) proves that `slowZero` returns zero at every numeral. For `pred`, the input `S k` gives body level `S k`, exceeding any proposed finite bound `k`. Yet neither recursor can take a step on the bound variable `n`. In both cases the checker retains `supNat(n. S (f n))` with the corresponding recursor in place of `f n`. Neither mathematical proof adds a conversion rule. A use requiring level 1 for the first product or ω for the second fails.

The [recursor fixture](../../examples/RecursiveLevels.agda) checks both results with the [open normalizer](../../examples/OpenNaturalConversion.agda). Convertible inputs give the same result. For each finite or ω result, the proof shows that it is the least upper bound of the levels obtained by substituting numerals. The fixture also checks [repeated predecessor](../checked-interfaces.md#replaying-a-product-whose-universe-depends-on-an-import) for any fixed cutoff.

The proof also allows [outer parameters](#does-the-level-use-the-bound-variable). For each assignment of closed terms to those parameters, the finite and ω results still give the least upper bound. A symbolic result preserves the open body for another check.

### What a level denotes

A concrete level denotes an ordinal below ω + ω: a finite level, ω, or ω followed by finitely many successors. `supNat(n. L)` denotes the least upper bound of the finite levels `L`. A retained bound over another domain is a [formal upper bound](#bounds-over-other-domains); its conversion follows the checker rules without first assigning it a numerical least bound.

A [model](../../examples/LevelModel.agda) defines the order and proves the first two rows of the table. A level that ignores the binder is its own least upper bound, and the binder plus a fixed number of successors has least upper bound ω. It also proves that a least upper bound is unique, that successor does not move inside a supremum, and that `max(k, S k) = S k`. The third row keeps a level symbolic whenever the normalized body fits neither of the first two rows. The model covers levels only. It has no terms, so it proves neither that typing is preserved nor that the universes exist. It does not yet prove formation or preservation for [bounds over other domains](#bounds-over-other-domains).

### Specializing a checked product level

Consider `\ (n : Nat) -> $ { F n }`. A producer checks `S (F n)` with a fresh `n` in scope. A consumer can replace an outer parameter such as `F` using a [checked assignment](../checked-interfaces.md#interpreting-a-producers-dependency-references). Keep `n` bound while substituting. References to the standard `Nat`, zero and successor must still denote those declarations.

| Producer’s result | What the consumer can reuse |
| --- | --- |
| Finite `k` | The body no longer uses `n`. Substitute into `k` in the outer scope and normalize again. The result remains finite. |
| ω | The normalized body is `n` or a chain of successors of `n`. Substitution leaves this shape intact. |
| `supNat(n. L)` | Substitute under the binder, normalize and apply the table again. The result can be finite, ω or another symbolic bound. |

The [product-level proof](../../examples/ProductLevels.agda) checks each row for the finite function fragment. A successful binder removal reconstructs the original body by shifting the remaining references back. Substituting any argument for `n` gives the same outer term. For a successor chain, substituting the numeral `m` produces a numeral at least as large as `m`. Taking `m` one above any proposed finite bound rules it out.

For a symbolic bound, the consumer can start with the original body or the producer’s normal form. The [substitution proof](../checked-interfaces.md#reusing-a-computed-result-after-import) gives convertible terms. If both runs finish successfully, uniqueness of normal forms makes their classifications agree. Running out of steps leaves the check unfinished. Only a completed normalization can justify retaining a symbolic bound.

### Does the level use the bound variable?

Suppose `H : Nat -> Nat` and `k : Nat` are in scope outside the product. The body level `S (H k)` is independent of `n`, even if the checker cannot compute a numeral for `H k`. In contrast, `S (H n)` needs the binder.

The [recursor proof](../../examples/RecursiveLevels.agda) uses the following test. First normalize with `n` bound. Set aside the leading successors. A remaining `n` gives ω. For any other remainder `r`, substitute zero for `n` to obtain a candidate in the outer scope. Shift the candidate back under the binder and compare it structurally with the entire normalized remainder. If they agree, the candidate is independent of `n`. Otherwise keep the binder. Restore the successors inside the bound.

| Remainder | Candidate | Result of the comparison |
| --- | --- | --- |
| `H k` | `H k` | Equal. Both references point outside the binder. |
| `H n` | `H 0` | Different. The bound variable is still visible on the left. |
| `recN n step k` | `recN 0 step k` | Different. The zero branch refers to `n`, even though the scrutinee `k` does not. |

Here `recN` is checker notation for natural-number recursion and `step` returns the successor of the previous result. Setting `k = 1` reduces the last row’s body to `S n`, giving ω. Substituting a single input only suggests a candidate. The comparison under the binder is what justifies removing it.

The proof checks both directions. A finite result comes with a conversion to the outer term shifted under the binder. Whenever such a conversion exists, the test returns the normalized outer term. Normalizing first matters. For example, `(λ x. H k) n` reduces to `H k` before the comparison.

For a [constructor that stores a function](kernel-inductives.md#storing-a-function-over-all-natural-numbers), its family level gives an upper bound. A field of type `Nat -> Nat` fits in a family at level one because the field type lives at zero. The type itself still needs a [lift](#crossing-finite-universe-levels) to serve as an argument in `$ { 1 }`.

### Two successive natural-number arguments

For a record with `i : Nat`, `j : Nat`, and `A : $ { f i j }`, the checker takes a [joint bound](kernel-records.md#a-level-depending-on-two-stored-fields) over both selectors. The first profile also closes successive `Nat` product binders over a joint bound when their final body is a universe at a finite `Nat` expression. Consider the corresponding product in a context with `f : Nat -> Nat -> Nat`.

```sigmal
\ (i : Nat) (j : Nat) -> $ { f i j }
```

Fix `i`. The inner product has level `supNat(j. S (f i j))`. Close the outer product over `i` as well, retaining both binders when the result stays symbolic. A bound over a `Nat` binder can therefore enclose another bound over a `Nat` binder whose body is pointwise finite. The inner product remains available for classification after partial application.

| Normal form of `f i j` | Inner level | Outcome for the outer product |
| --- | --- | --- |
| `7` | 8 | Level 8 |
| `i` | `S i` | Level ω |
| `j` | ω | Level ω, independent of `i` |
| `h j` for an outer `h` | `supNat(j. S (h j))` | Keep that same level. It is independent of `i`. |
| `f i j` for an unknown `f` | `supNat(j. S (f i j))` | Keep the joint bound `supNat(i. supNat(j. S (f i j)))`. |

For example, take `f 0 j = 0` and `f (S k) j = j`. At `i = 0`, every universe in the row has level 1. At `i = 1`, the levels are 1, 2, 3, …, with least upper bound ω. Looking down any fixed column `j` gives a finite maximum of `j + 1`. No single finite number bounds all the columns.

The [level model](../../examples/LevelModel.agda) proves these bounds. It also shows that for any table of finite levels, given a least upper bound for each row, a level bounds all the entries exactly when it bounds all the row bounds. The two calculations therefore have the same least upper bound whenever one exists. [Decision 155](../open-questions.md#joint-bounds-for-successive-arguments) adopts the joint bound for successive natural-number product binders.

#### The level after the first argument

A bound on the whole product does not determine the level of a particular row. Consider the two functions `f i j = i` and `g i j = j`. The corresponding products in the table both have level ω. After applying the first argument `3`, their result types have different levels.

| Result type | Level |
| --- | --- |
| `\ (j : Nat) -> $ { 3 }` | 4 |
| `\ (j : Nat) -> $ { j }` | ω |

Keep the inner product in the scope of `i`. To find the level at an argument, substitute it for `i` while keeping `j` bound. The [two-variable proof](../../examples/JointNaturalLevels.agda) checks that specializing the inner bound agrees with checking that row afresh. For the mixed example above, the calculation gives 1 at zero and ω at one. The whole product forms at its joint bound, while each partial application retains the level of its row.

#### Specializing the first argument across an import

In the level model, let the first argument be `f 3 0`. A provider leaves `f` abstract and a consumer supplies one of the two projections. Substitution must reach both occurrences of `f`, in the argument and in the type of the remaining function.

| Definition supplied for `f i j` | First argument `f 3 0` | Remaining product | Level |
| --- | --- | --- | --- |
| `i` | 3 | `\ (j : Nat) -> $ { 3 }` | 4 |
| `j` | 0 | `\ (j : Nat) -> $ { j }` | ω |

The [Agda proof](../../examples/JointNaturalLevels.agda) checks this calculation for an arbitrary substitution in the simply typed language of natural-number expressions with recursion. Write `row a t` for the bound over `j` after supplying `a` for `i` in a table of levels `t`. In this example `t i j` is `S (f i j)`. The proof of `importRow` shows that specializing `row a t` gives exactly the level computed by first specializing `a` and `t` and then selecting the row. Replacing either expression by a convertible one preserves the level.

When the table reduces to an expression independent of `i`, every row has the same bound as the whole table. For example, `S (h j)` keeps its symbolic bound over `j` at any first argument. In general, knowing the whole bound leaves the row undetermined, as the two projections show.

After closing the outer parameters, a level bounds the table exactly when it bounds the computed row at every natural number. The proof of `allRows` compares upper bounds directly, even when a row stays symbolic.

#### Inferring the outer level from the inner one

Suppose an abbreviation hides the inner product. The calculation uses the level the checker inferred for it with `i` still in scope. The checker uses the same calculation when the author writes the product out in full.

| Inner level at `i` | Level over `i : Nat` |
| --- | --- |
| A finite expression `k i` | Apply the ordinary unary rule to `supNat(i. k i)`. |
| ω | Keep ω. |
| `supNat(j. t i j)` with finite body `t i j` | Use the [joint bound](kernel-records.md#a-level-depending-on-two-stored-fields) over `i` and `j`. |

For `t i j = S (f i j)` with unknown `f`, both variables remain in the bound. If a client supplies `f i j = 7`, both disappear and the level becomes 8. Guessing ω before the import would lose that result. For the mixed example with a finite first row and unbounded second row, the joint expression stays symbolic even though its least upper bound is ω.

The [Agda experiment](../../examples/JointNaturalLevels.agda) checks the calculation for simply typed natural expressions with recursion. `Products.sameBound` agrees with closing both variables together. `Products.independent` shows that adding an unused argument preserves the level. `Products.specialize` gives the same result whether the caller substitutes outer parameters before or after computing the bound. For every closing assignment, `Meaning.allArguments` proves that a level bounds the result exactly when it bounds every specialization of the inner level.

A successor outside a supremum must stay outside. For instance, `S (supNat(j. j))` is ω + 1.

#### Checking a dependent call at a joint level

The [typing experiment](../../examples/ProductTyping.agda) applies this proposal to a function that returns a universe. Here `U k` stands for `$ { k }`.

```text
P i j = U (f i j)
P : (i : Nat) -> (j : Nat) -> U (S (f i j))
```

Since `U k` has type `U (S k)`, the type of `P` needs one more successor than the [earlier product](#specializing-the-first-argument-across-an-import). Its level bounds all the entries `S (S (f i j))`. A client can check `P (f 3 0)` while both `P` and `f` are abstract.

| Definition supplied for `f i j` | Type of `P (f 3 0)` | Level of that type |
| --- | --- | --- |
| `i` | `(j : Nat) -> U 4` | 5 |
| `j` | `(j : Nat) -> U (S j)` | ω |

Both versions of the full function type have level ω. A provider that returns `U i` still fails a request for a function returning `U j`. The [call examples](../../examples/ProductExamples.agda) check this failure, supply a matching implementation and reduce both applications. For the mixed function above, `P 0 3` has type `U 1` and `P 1 3` has type `U 4`.

The [formation proof](../../examples/ProductFormation.agda) infers a unique level for each accepted type. Convertible types give the same level in the same context. Substituting for an outer parameter preserves formation at the recalculated level. A client can replace an opaque function by a checked implementation and reduce a lambda application without changing its requested type. In the first row the client can also pass `3` directly, even when the expected type still mentions `f 3 0`.

#### An unused argument outside a joint bound

Adding an unused argument `m : Nat` before `i` or between `i` and `j` leaves the joint level unchanged. To see whether a level can leave the scope of `m`, the [checker](../../examples/ProductClosure.agda) substitutes zero for `m` to get a candidate level, then brings that level back under a fresh binder. It must recover the original normalized level. The proof shows that if this test succeeds, every argument gives the same level. When the ordinary calculation also applies, both answers agree.

#### When three or more arguments matter

Consider a family of tables. The first argument selects a table, the second selects a row and the third selects an entry. Use the mixed function `f` above for every table except the first.

```text
g 0     i j = 0
g (S m) i j = f i j

(m : Nat) -> (i : Nat) -> (j : Nat) -> U (g m i j)
```

At `m = 0` the remaining product has level 1. At `m = 1` it has the joint bound over `i` and `j`. In particular, entry `(1, 1, n)` needs level `n + 1`, so no finite level bounds the whole product. Bringing level 1 back under the binder fails the test for an unused argument.

The experiment keeps a symbolic supremum over `m` around the joint bound. It repeats the same calculation for each earlier argument, working from the innermost product out. Each partial application specializes the body of the corresponding product. The arguments stay in their original order.

The [import examples](../../examples/ProductExamples.agda) start with the index `f m (f i j)` for an unknown `f`. The open bound needs all three arguments. Supplying the mixed function gives the example above. Supplying the first projection reduces the index to `m` and the level to ω. Supplying the constant function returning 7 gives level 8.

The [formation proof](../../examples/ProductFormation.agda) compares two ways to test an upper bound. Supply values for every free parameter. For a product ending in `U k`, test the bound against the inferred expression, or ask whether it covers `S k` at every tuple of arguments. `Semantics.allEntries` proves that the two tests agree for any finite number of natural arguments.

In the table example every entry has a finite level, so ω covers them all. The entries `(1, 1, n)` rule out every smaller bound. The [proof of leastness](../../examples/ProductExamples.agda) thus gives ω even though the inferred expression stays symbolic.

#### Checking a finite storage bound

Suppose a constructor stores a function of type `(m : Nat) -> (i : Nat) -> (j : Nat) -> U (f m (f i j))`. If `f` always returns 7, the field has level 8. It fits in a family at level 9. Passing the function’s **type** to a caller that expects a type in `U 9` would still fail.

The [storage check](../../examples/ProductTyping.agda) handles any finite sequence of natural arguments ending in `U k`. Bring each argument into scope, keeping the declared family level `e` tied to its original parameters. Then check whether `S k` fits under `e` by the [finite comparison rule](kernel-inductives.md#storing-a-function-over-all-natural-numbers). The successor accounts for the level of `U k` itself.

Why does one comparison suffice? If it succeeds, the normalized level cannot mention any of the new arguments. The checker can remove them one at a time. Conversely, if the product has a finite level, its [body has the same level](../../examples/ProductClosure.agda) under a fresh binder. Repeating this step brings the comparison back to `S k`. A successful comparison survives substitution for outer parameters and covers every tuple of arguments.

For two arguments the [proof](../../examples/JointNaturalLevels.agda) uses the diagonal only after proving that the level ignores at least one argument. Consider `h 0 j = j` and `h (S i) j = 0`. Every `U (h n n)` has level 1, yet the first row alone needs ω.

#### Using the product as a value

The [value check](../../examples/ProductTyping.agda) takes the requested index under the same binders. At the last step it compares `S k` with that index by conversion. The table shows how the two checks differ for the product above.

| Definition of `f i j` at the call | Product level | Requested level | Field fits? | Type accepted at that level? |
| --- | --- | --- | --- | --- |
| Only the signature is available | Symbolic supremum | 8 | No | No |
| `i` | ω | 8 | No | No |
| `7` | 8 | 8 | Yes | Yes |
| `7` | 8 | 9 | Yes | No |
| Static parameter `n` | `S n` | `S n` | Yes | Yes |

All five products form in the experiment. The [examples](../../examples/ProductExamples.agda) check each request in its own context. A generic body must justify its use of the product while `f` is abstract. A client that supplies the constant 7 can make a new request at `U 8`. In the last row the two indices convert while `n` is still unknown.

#### Limits of the experiment

Both checks can decide a finite request without constructing the full symbolic bound. The [ten-argument example](../../examples/ProductExamples.agda) calls an unknown function at each step. The request at `U 8` fails while the function is opaque and succeeds when the client supplies the constant 7. Full inference can still revisit the same inner bound under three substitutions at each retained binder. Its cost for deeply nested products remains open.

Even a mathematically finite bound may stay symbolic. The [recursive constant](#when-a-closed-bound-stays-symbolic) that returns zero at every numeral still waits for its argument under a binder. The resulting product has least upper bound 1, but the model requires a finite expression before it can use a type as a value.

The experiment binds only natural numbers. Its indices include simply typed recursion, which lets the mixed function above inspect its first argument. Its proof does not cover arbitrary Sigmal definitions, dependent domains, or universes at ω. The first profile admits the joint bound for successive `Nat` product binders; a general preservation proof remains open.

### A symbolic bound over a finite enumeration

Let `D` be a checked inductive type with a finite, nonempty set of constructors, no indices, and no stored constructor fields. Its uniform parameters, if any, are fixed. For a product over `x : D` whose codomain has pointwise finite level `L`, retain the bound `sup(D; x. L)` in the checker. This is the same binding operation written `supNat` for a natural-number domain. The product's level is the maximum of the domain level and this bound. The bound over a finite enumeration is itself finite, but it may have no numeral normal form in the checker. A finite-enumeration bound can therefore serve as the finite body of another such bound, as in [a family with two flags](kernel-inductives.md#a-level-chosen-by-two-flags). An unresolved `supNat` need not be finite and cannot qualify as a pointwise finite body on that basis alone.

If `L` reduces to a level independent of `x`, the bound reduces to that level because `D` is inhabited. Otherwise keep the binder. Compare two such bounds by conversion of their domains and of their bodies under corresponding fresh binders. Substitution for an outer parameter can enable further reduction. The checker does not supply constructor values to a neutral variable to calculate every branch. A source program can still perform an explicit exhaustive match.

For example, take `choose Bool.True = 0` and `choose Bool.False = 3`. Let `T` stand for `\ (b : Bool) -> $ { choose b }`. These judgments answer different questions about a value `g : T`.

| Expression | Judgment |
| --- | --- |
| `T` | Its level is `sup(Bool; b. S (choose b))`. Checking `T` against `$ { 4 }` by conversion fails while the bound is neutral. |
| `g Bool.True` | Its type reduces to `$ { 0 }`. |
| `g Bool.False` | Its type reduces to `$ { 3 }`. Using it where a type in `$ { 0 }` is required fails. |

Application substitutes the supplied constructor into the **codomain**. The type of the original function still covers both inputs. The [fixture](../../examples/UniverseBounds.agda) proves by cases that 4 is the least numerical upper bound and checks the two application types. That proof contributes no extra kernel conversion rule. This example assumes `g` at its checked type. Constructing a value by an indexed match still requires a motive at an admitted universe.

### A bound over the sole constructor of `Unit`

The finite-enumeration rule also applies when there is exactly one constructor. For a bound function `f : Unit -> Nat`, the type `\ (u : Unit) -> $ { f u }` has level `sup(Unit; u. S (f u))`. Its least mathematical bound is `S (f {})`. To establish the upper bound for every `u`, match on `u`. The only branch needs reflexivity of the natural-number order at `S (f {})`. Conversely, any proposed upper bound must hold at `{}`. These are ordinary proofs about natural numbers. The checker retains the symbolic bound while its body depends on the bound variable. [Dependent elimination at `Unit`](kernel-inductives.md#checking-a-result-indexed-by-unit) · [Checked bound and leastness proof](../../examples/UnitElimination.agda)

These two level functions agree on every input.

```sigmal
ignore = \ (_ : Unit) -> Nat = 0;
inspect = \ (u : Unit) -> Nat = ^ u { unit => 0; };
```

With `ignore`, the body level reduces to 1 under the binder, so `T : $ { 1 } = \ (u : Unit) -> $ { ignore u };` checks. Substituting `inspect` in the same annotation leaves a match on the variable `u`. The exact-level check fails, although 1 is still the least bound. A caller given `g : \ (u : Unit) -> $ { inspect u }` can use `g {}` at `$ { 0 }`. Here application supplies the constructor and the match computes.

### A level that changes after specialization

A Boolean can determine whether a product has a finite level or level ω. The result type below needs no arithmetic dictionary.

```sigmal
level = \ (b : Bool) (u : Nat) -> Nat = ^ b {
    True => 0;
    False => u;
};
```

Write `T(b)` here for the type `\ (u : Nat) -> $ { level b u }`. Its true specialization is `Nat -> $ { 0 }`. The false specialization ranges over all finite universes.

With `b` bound, record the level of `T(b)` as `supNat(u. S (level b u))`. Substituting `Bool.True` gives the constant body level 1 and therefore level 1. Substituting `Bool.False` gives the body level `S u` and therefore ω. Replaying the open judgment and checking either specialization from source give the same result. A consumer that requires level 1 can accept the true specialization. The open form and the false specialization do not satisfy that requirement by conversion.

For a capture check, return to `supNat(n. S (f n))`. With `k : Nat` in the caller’s context, substitute `f = λ ignored. k`. The result is `S k`, even if the bound variable of the supremum was also printed as `k`. Taking the outer `k` to be 7 gives level 8. Substituting the identity function for `f` gives ω. An executable-only host implementation of `f` supplies no kernel reduction. Determining a universe cannot invoke a device handler.

The [Agda fixture](../../examples/UniverseBounds.agda) proves that 1 is the least finite bound in the true branch and that every proposed finite bound fails in the false branch. It also checks the fixed product at level 1, a polymorphic identity type at `Setω`, and the universe above `Setω` in Agda’s own level system. Sigmal’s `supNat` conversion rule is specified by the table above.
