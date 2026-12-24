# Kernel rules for records

A record type binds a variable for each field. Looking up a field on a record substitutes projections of that record for the earlier field variables. For example, if `d` has fields `A : $ { 0 }` and `default : A`, the type of `d.default` is `d.A`. This rule also works when `d` is a variable and its contents are unknown. [Dependent fields](type-system.md#records-and-dependent-fields)

## Terms and scope

These three forms of the [core grammar](index.md#abstract-grammar) extend the [function fragment](kernel.md). The closed fragment below uses keys normalized to concrete `Sym` values; `A` and `default` stand for those symbols. The first profile also admits one field keyed by a rigid `Sym` binder, with a projection at that same key. Substitution must rewrite the key alongside field types and values. A [generic key justified by equality evidence](index.md#generic-projection-keys) can instead reach a concrete key after branch refinement.

```text
(RecT [(k₁, x₁, A₁), …, (kₙ, xₙ, Aₙ)])
(rec R [(k₁, v₁), …, (kₙ, vₙ)])
(get r k)
```

In `RecT`, field binder `xᵢ` scopes over the types of subsequent fields. The public key `kᵢ` survives renaming its binder. In `rec`, the annotation `R` names the whole record type. Each initializer is a term in the surrounding context. The [surface initializer scope](syntax.md#scope-of-record-initializers) elaborates earlier fields to fresh local definitions. A later initializer can use one of those bindings even though the core `rec` entries introduce no binders of their own. Storage offsets and foreign field order are specified at the [ABI boundary](../ffi.md#foreign-record-layout).

## Formation, introduction, and projection

1. **Record type.** Start in the enclosing context. For each field, check that its key is distinct from all preceding keys and that its type belongs to a universe. Extend the context with the fresh field variable at that type. For concrete finite field levels, the record type belongs to their maximum, taking zero for an empty list. A reference to a later field binder is out of scope.
2. **Record value.** Reduce `R` to a record type. Require one initializer per declared key, with no duplicate or extra key in the core literal. Visit fields in the type's declaration order, looking up each initializer by key. Check `vᵢ` against `Aᵢ[v₁/x₁, …, vᵢ₋₁/xᵢ₋₁]`. The literal has type `R`. The order in which the elaborator supplied the key-value pairs does not affect this judgment.
3. **Projection.** Infer the type of `r` and reduce it to a record type. Look up `kᵢ`. Start from `Aᵢ` and substitute `(get r kⱼ)` for each earlier field variable `xⱼ`. The resulting term is the type of `(get r kᵢ)`. An absent key fails checking. Projecting a literal reduces to the initializer for the matching key. Projecting a variable can remain stuck at a known type.

All substitutions preserve binding. A checker can keep a substitution environment instead of repeatedly copying terms.

### A universe level stored in a record

A record can carry both a natural number and a type at the level it denotes. This unit packages `7` with its type `Nat`. The stored level is zero. The type `Packet` itself lives at ω.

```sigmal
Packet = &{
    n : Nat;
    Carrier : $ { n };
    item : Carrier;
};
small : Packet = &{ n = 0; Carrier = Nat; item = 7; };
small
```

Compute the universe of the record **type** when checking its declaration. First infer each field type’s level in its field context. Express its contribution to the record’s level in the enclosing context as follows.

- If the normalized level is well formed in the enclosing context alone, use it directly. The field type itself may still mention earlier fields.
- If the level is pointwise finite and well formed with just one additional earlier field `n : Nat`, close that binder with [`supNat(n. L)`](universes.md#checking-a-symbolic-product-level). Keep outer parameters free. Use the checked identity of the binder even if another field or parameter has the same spelling.
- For a pointwise finite level depending on one earlier field of a nonempty enumeration, close the binder over that checked domain as described below.
- If a pointwise finite level depends on several independent earlier selectors, close them together using the [joint bound](#a-level-depending-on-two-stored-fields).
- When a selector’s type needs other fields, include those fields in the [telescope](#declaring-the-length-and-position-directly).
- A selector of another checked type can remain in a symbolic bound when the dependent level is [structurally at most ω](universes.md#bounds-over-other-domains). The first profile rejects a dependent bound whose body fails that check.
- Take the maximum of the contributions, with zero for an empty record. The maximum is associative, commutative, and idempotent, with zero as its identity. Reordering independent fields preserves the level as well as the [record type](#structural-comparison).

Here the three levels before closing field binders are `0`, `S n`, and `n`. The last two each give ω, so their maximum with zero is ω. Constructing `small` specializes the field checks to `Nat : $ { 0 }` and `7 : Nat`. Another value of the very same record type can store `n = 1`, `Carrier = $ { 0 }`, and `item = Nat`. At that level, substituting `Carrier = Nat` would fail the exact-universe check. Supplying only small values never lowers the universe of the declared record type.

The same declaration can store a type from any finite universe. With natural-number successor bound as `S`, this producer accepts the type itself as data.

```sigmal
packType = \ (k : Nat) (A : $ { k }) -> Packet =
    &{ n = S k; Carrier = $ { k }; item = A; };
recover = \ (k : Nat) (A : $ { k }) -> $ { k } = (packType k A).item;
```

The `Carrier` field stores `$ { k }`, whose type is `$ { S k }`. Writing `n = k` would fail that field check, even for `k = 0`. The last field stores `A`, and projecting it from `packType k A` reduces to `A` with both parameters still bound. For any proposed finite bound `k`, the call `packType (S k) ($ { k })` constructs a packet whose stored level is `S (S k)`. Its construction uses only finite universe expressions. [Checked package examples](../../examples/UniverseBounds.agda)

For an outer parameter `f : Nat -> Nat`, the type `&{ n : Nat; Carrier : $ { f n }; }` has level `supNat(n. S (f n))`. It can travel through a checked interface before `f` is known. Substituting a function that always returns zero gives level 1. Substituting the identity gives ω.

Closing each field’s level separately matters on replay. Add a second field `B : $ { g n }` and specialize `g` to a function that always returns 7. Its contribution reduces to 8, leaving `max(supNat(n. S (f n)), 8)`. Rechecking the specialized source yields the same level, including when the independent fields `B` and `Carrier` are exchanged. Different fields can depend on different natural fields by the same rule.

The same closing rule applies to a single earlier field of a [nonempty finite enumeration](universes.md#a-symbolic-bound-over-a-finite-enumeration) when the field’s domain is well formed in the enclosing context. For `&{ flag : Bool; A : $ { choose flag }; }`, the bound remains `sup(Bool; flag. S (choose flag))`. With `choose Bool.True = 0` and `choose Bool.False = 3`, a literal storing `Bool.False` must supply a carrier in `$ { 3 }`. Storing that literal leaves the level of the record type symbolic.

If a producer exports `p : Packet`, its consumer has `p.Carrier : $ { p.n }` and `p.item : p.Carrier`. It can return the item at that dependent type even while both projections are neutral. Returning it as a `Nat` would require the carrier to convert to `Nat`, or an explicit transport along suitable evidence. An unknown carrier at level zero can still be `Bool`.

The function `\ (p : Packet) -> p.Carrier = p.item` also has a well-formed function type. Its domain type lives at ω, and its result type lives at the finite level `p.n` for every `p`. The domain level already bounds every result level, so their maximum is ω. This product calculation supplies no lift on the projected value. The [Agda fixture](../../examples/UniverseBounds.agda) checks both package literals and the dependent projection, using a conversion from natural numbers to Agda levels.

### A type stored at the caller’s level

A library that stores just a type can leave the level with the caller or put it in the record. Here the resolver supplies the standard natural-number successor as `.successor`.

```sigmal
&{ Nat; } = .std.core.prelude;
S = .successor;
At = \ (n : Nat) -> $ { S n } = &{ A : $ { n }; };
Packed = &{ n : Nat; A : $ { n }; };
pack = \ (n : Nat) (x : At n) -> Packed = &{ n = n; A = x.A; };
openAt = \ (p : Packed) -> At p.n = &{ A = p.A; };
&{ pack = pack; openAt = openAt; }
```

In `At n`, the caller has bound `n` before the checker forms the record. The sole field type lives at `S n`, so the record type lives there too. In `Packed`, the record binds its own `n`. Closing the field level over that binder gives ω. An unknown `p : Packed` already has `p.A : $ { p.n }`, exactly the type the initializer in `openAt` requires. Packing a value and opening it again reduces `(openAt (pack n x)).A` to `x.A` while both arguments are still variables. These two representations also work when the stored type has no inhabitants. [Checked projections](../../examples/IndexedLevelProposal.agda)

### A level depending on two stored fields

Let `f : Nat -> Nat -> Nat` be an outer parameter. A record can have the following fields.

```sigmal
&{ row : Nat; column : Nat; Cell : $ { f row column }; cell : Cell; }
```

For `Cell`, close the pointwise finite level `S (f row column)` over both selectors at once. Write its contribution as `sup(row : Nat, column : Nat. S (f row column))`. For `cell`, the body of the bound is `f row column`. As before, take the maximum of the contributions from all fields. No numeral or source-level tuple encoding is needed.

This rule covers any finite number of independent selectors whose types are well formed in the enclosing context and convert there to `Nat` or a [nonempty finite enumeration](universes.md#a-symbolic-bound-over-a-finite-enumeration). For positions such as `i : Fin n`, use the [telescope rule](#declaring-the-length-and-position-directly), even when `n` comes from the enclosing context. Check the normalized body level in that context extended by just the selectors it needs. An earlier field that determines another selector’s *domain* cannot be dropped by treating the two as independent.

An earlier selector can also have a function type. For `&{ h : Nat -> Nat; A : $ { h 0 }; }`, the level of `A` is finite at each `h`, but the record level retains a bound over `h`. The checker can prove that bound is at most ω without choosing a particular function or claiming it equals ω. A client that supplies `h` checks the field at the resulting finite level.

A joint bound ranges over every combination of selector values. Discard unused binders after normalization. For natural numbers and nonempty enumerations, every domain has an inhabitant, so this preserves the least numerical bound. With no binders left, return the body level. With one, use the existing unary rules. Otherwise retain a symbolic bound. It is finite if all remaining domains are finite enumerations, and is at most ω if a natural-number domain remains. Specializing `f` to the constant 7 gives the record level 8. Specializing `f` to `λ i j. i` drops the column binder and gives level ω. Neither simplification requires visiting the possible values of a selector.

#### Specializing a bound over two natural numbers

An imported definition can reveal which selectors a field needs. Suppose `h : Nat -> Nat` and `n : Nat` are outer parameters. Let `f i j` return `h j` when `n` is zero and `i` when `n` is a successor. Both selectors occur in the result of normalizing `S (f i j)` while `n` is unknown.

| What the client supplies | Level of the field type `$ { f i j }` | Bound over the selectors |
| --- | --- | --- |
| `n = 0` | `S (h j)` | `supNat(j. S (h j))` |
| `n = 1` | `S i` | ω |
| `n = 0` and `h` constantly 7 | 8 | 8 |

A selector that has dropped out stays absent when an outer parameter is replaced. The replacement comes from outside both binders. If both selectors remain, substitute under both, normalize again and repeat the dependency check. The [Agda proof](../../examples/JointNaturalLevels.agda) shows that reusing the checked bound this way agrees with checking the substituted expression from scratch. It covers two independent natural numbers and [simply typed recursion](universes.md#does-the-level-use-the-bound-variable).

The proof uses the [one-variable test](universes.md#does-the-level-use-the-bound-variable) in each position. Once conversion shows that one selector is unused, feeding the same variable to both positions leaves every possible input to the surviving selector. Doing this before checking independence can lose an entire row. Take `f 0 j = j` and `f (S k) j = 0`. Every diagonal level `S (f i i)` equals 1, yet row zero contains `S j` for every `j`.

Let `L i j` be the field level after the caller supplies closed terms for the outer parameters. Suppose `L i j = S j`. At row 2 and column 5 the level is 6. A checker that keeps the row in place of the column would give 3. Both expressions have least upper bound ω, so checking only that bound would miss the mistake.

The [proof](../../examples/JointNaturalLevels.agda) checks which coordinate survives for every pair (`noRowAt` and `noColumnAt`). It then proves that a level `b` bounds the checker’s result exactly when `L i j ≤ b` for every `i` and `j` (`Meaning.correct`). For a symbolic result, this means the inequality holds at every input to its remaining body. The proof uses zero as a witness for a discarded natural-number selector. It requires no search for a least bound.

#### Comparing joint bounds

After dropping unused binders, compare two retained bounds by looking for a bijection between their bound variables. Paired domains must convert. Rename the bound variables simultaneously and compare the finite body levels by conversion with all outer bindings held fixed. This permutation applies inside the level bound. Products in a checked field type retain their own binder scopes.

One successful correspondence establishes conversion. If an earlier candidate ran out of steps, a later successful one still suffices. To report a conversion failure by this rule, the checker must rule out every correspondence. If it stops with candidates unresolved and no witness, the check is incomplete. A failed comparison of open levels may succeed after further specialization. The [pairing fixture](../../examples/JointLevelComparison.agda) chooses a remaining right-hand position for each left-hand binder. It proves that these choices represent every bijection and tests all three outcomes using the kernel’s judgment type. With `k` binders on each side there are `k!` candidate pairings before checking the domains. A checker can discard a pairing as soon as one paired domain fails conversion. It never needs to enumerate the inhabitants of `Nat`.

Reusing a right-hand position could change the level. Define `gap row column` as truncated natural subtraction of `row` from `column`. Over independent selectors the body level `S (gap row column)` exceeds any proposed finite bound `k` at `row = 0, column = k`. On the diagonal, `S (gap row row)` is mathematically 1 for every row. A proof of that fact by induction gives no new reduction at a neutral `row`. The [bound fixture](../../examples/UniverseBounds.agda) checks both claims and proves that permuting independent, typed selector positions preserves every numerical upper bound in both directions. Here a witness that each domain is inhabited shows that dropping an unused selector preserves the least numerical bound.

A checker can use the diagonal to rule out pairings. Suppose the selectors’ domains are independent of all the selectors. Group the selectors on both sides by conversion of their types. Each group must have the same number of selectors on both sides. Give each group one fresh variable of its type and replace every selector in that group with it. For example, with distinct outer variables `m` and `n`, the positions of type `Fin m` share one variable and those of type `Fin n` share another. Every typed bijection induces the same substitution. If the bodies fail to convert after this substitution, no pairing could have worked.

The checker can also distinguish one selector on each side of a group with a second fresh variable of that type. If the bodies now disagree, those two selectors cannot be partners. For example, `f i i j` and `f i j j` both give `f v v v` on the diagonal. Giving the first selector on the left its own name `w` produces `f w w v`. Neither `f w v v` nor `f v w w` matches it for neutral `f`. The [pairing proof](../../examples/JointLevelComparison.agda) checks the diagonal argument under conversion preserved by renaming and shows why marking a position marks exactly its partner. Acceptance still requires a bijection and conversion of the original bodies.

Compare the [record types](#structural-comparison) themselves by their keys. Exchanging the declarations of `row` and `column` preserves the record. Changing the carrier to `$ { f column row }` can preserve its universe bound while changing the field type. With `f = λ i j. i`, `row = 0`, and `column = 1`, the original declaration accepts `Cell = Nat` and `cell = 7`. The changed one requires `Cell : $ { 1 }` and rejects that initializer. The [Agda fixture](../../examples/UniverseBounds.agda) checks the original package.

The [Rust grid example](../running-compiler.md#exchanging-fields-in-a-branded-record) repeats this check with a branded record. Its wrapper carries the inferred universe of the payload, so exchanging the fields tests both the field types and the bound.

#### Comparing the same bounds after an import

Let `i` and `j` be independent natural-number selectors. Suppose the producer knows only the type of an outer function `f : Nat -> Nat -> Nat`. Consider three possible levels for the type of a field, each closed over both selectors.

| Bound | Body | Comparison with A |
| --- | --- | --- |
| A | `S (f i j)` | The written order works. |
| B | `S (f j i)` | Only exchanging the two selectors works. |
| C | `S (f i (S j))` | Neither order works in this context. |

A client that substitutes the same checked definition for `f` in A and B can rely on their agreement. For example, let `f i j = h i` with `h : Nat -> Nat` still unknown. A loses its second selector and B loses its first. Both simplify to the unary bound `supNat(n. S (h n))`.

The client must reconsider a failed comparison if it needs the result after substitution. With `f i j = h i`, C also simplifies to that same bound. With `f i j = h j`, A and C instead have bodies `S (h n)` and `S (h (S n))` under one binder. They still differ.

The [comparison proof](../../examples/JointNaturalLevels.agda) uses the pairing search on two natural-number selectors. It checks the remaining binders after normalization and keeps all references to outer parameters fixed. It proves that a successful comparison survives a common substitution, whether the client reuses the computed bounds or checks the two expressions afresh. For every closing assignment, the two results then have the same upper bounds (`Meaning.agreement`). Having the same numerical upper bounds alone does not establish conversion. Conversion in this fragment always finishes. The [general search](../../examples/JointLevelComparison.agda) also handles a checker that can run out of steps.

### Computing a level from a bounded position

Suppose the level of a stored type depends on the length of a sequence and a particular position in it. A library supplies `f : \ (n : Nat) -> Fin n -> Nat`. The existing rule for two independent natural fields can represent every valid input to `f`. Store the number of elements before and after the selected element.

```sigmal
&{
    before : Nat;
    after : Nat;
    Cell : $ { f (width before after) (place before after) };
    cell : Cell;
}
```

Define `width b a = S (plus b a)` with the ordinary natural-number equations `plus 0 a = a` and `plus (S b) a = S (plus b a)`. Reducing on the first argument gives the required length at each step of `place`. The ordinary function `place b a` returns position `b` at type `Fin (width b a)`. With zero elements before the selection it returns the first position. Each successor adds one element to the length and advances the position once. At `before = 1`, `after = 2`, the result is position 1 in a sequence of length 4. Length zero has no selected position. [Bounded naturals](../collections.md#indexing-a-vector-with-a-bounded-natural)

The contribution of `Cell` is the joint bound over `b` and `a` of `S (f (width b a) (place b a))`. For example, let `f` count the elements after the position. In the length-four example `f` gives 2, so the `Cell` initializer may be `$ { 1 }` with `cell = $ { 0 }`. Using `Cell = $ { 0 }` fails the exact-level check.

Every `i : Fin n` determines the two counts. Decoding them recovers the pair of the original length and its index. Encoding a decoded pair of counts also recovers both counts. Thus a finite number bounds the field levels on all count pairs exactly when it bounds them on all valid positions. The [Agda fixture](../../examples/BoundedPositionLevels.agda) proves both round trips by induction and uses the first to transport an upper bound back to the original position. Reflexivity alone does not recover a variable position.

Dropping an index that disappears from a level expression can change the numerical bound. Suppose `f n i` ignores `i`, returning 5 at length zero and 0 at every positive length. Every valid position gives field level 1. Ranging over all natural lengths would also admit zero and give a maximum of 6. The fixture checks both conclusions. The two-count encoding always produces a positive length. In the direct declaration below, the checker can retain the length alone after the position drops out.

This representation has public fields `before` and `after`. An interface that promises fields `n : Nat` and `i : Fin n` has a different record type. If `f n i` reduces to `n`, the field `Cell : $ { n }` contributes ω by the existing unary bound. The type `Fin n` lives at level zero. When the normalized level needs the position as well as its length, the [telescope rule](#declaring-the-length-and-position-directly) checks the direct declaration.

#### Declaring the length and position directly

A field’s level can mention a selector whose type depends on an earlier selector.

```sigmal
&{
    n : Nat;
    i : Fin n;
    Cell : $ { f n i };
    cell : Cell;
}
```

Close the level over a telescope. Start from the selectors the normalized level mentions. Add every earlier field that the type of an included selector mentions, and keep them in declaration order. Here the telescope is `(n : Nat) (i : Fin n)`. The field contributes the joint bound of `S (f n i)` over every instance of that telescope. The checker keeps the bound symbolic and never enumerates instances.

Apply the same rule after substitution. Normalize the body level and the selector types again. Keep the selectors that occur free in the body level, then close this set under dependencies in their types. A selector that disappears from this set contributes no binder, even if its type can be empty. Its field still has to check, and its own level still contributes to the record level.

For example, specialize `f` to `\ (n : Nat) (_ : Fin n) -> Nat = g n`. The level of the `Cell` field becomes `S (g n)`. Closing it over `n` gives `supNat(n. S (g n))`, just as if the author had written `g n` directly or placed `i` after `Cell`. With `g 0 = 5` and `g (S k) = 0`, this expression denotes 6. The checker keeps it symbolic. The tight bound of 1 over actual records would depend on a field the level no longer uses. [Compiler example](../running-compiler.md#when-a-level-stops-using-a-position)

This follows the [constant product rule](universes.md#a-function-with-an-empty-domain). Even over `i : Fin 0`, the constant field type `$ { 5 }` contributes 6. A level that still mentions `i` through a stuck empty match retains its binder. Emptiness by itself gives no reduction. If normalization runs out of resources, the check is incomplete.

Compare the remaining bounds by a [bijection](#comparing-joint-bounds) that keeps each binder after the binders its domain mentions. Compare the domains and bodies by conversion. Independent binders can exchange places.

At length two, let `f` return 1 at the first position and 0 at the second, as `pick` does below. The record with `i` at the first position takes `Cell = $ { 0 }` and `cell = Nat`. At the second position it takes `Cell = Nat` and `cell = 7`. Supplying `$ { 0 }` as `Cell` at the second position fails, because that position requires level zero.

This record and the two-count record carry the same payloads. The [Agda fixture](../../examples/TelescopeBounds.agda) declares the direct record at level ω and converts in both directions. From two counts it reads the length and position by reduction. From a direct record it computes the counts and moves the payload along the proved round trip. Both closed examples convert and keep their items. The fixture’s `Support.restore` shows why a bound obtained without the unused selector covers every actual instance. `Drop.exact` proves the converse for `Fin (S n)` by supplying the first position. `Missing.noConverse` uses the example at length zero to disprove that converse for `Fin n`.

#### Storing the level with the position

An interface can keep the original length and position and still type its payload using the existing record rules. Store the universe level as a natural number and require a proof that the selected position gives that level. This unit opens `Nat` and aliases the standard `Fin` family. [Compile unit](../../examples/position-level.sigmal)

```sigmal
{{#include ../../examples/position-level.sigmal}}
```

The types of `position` and `agrees` both live at level zero, even though the two sides of the equality depend on several fields. Only `stored : Nat` determines the levels of `Carrier` and `item`. Closing over that one field gives `Selection` level ω. The function `get` also has a type at ω. Its domain lives at ω and its result type `p.Carrier` has finite level `p.stored` at each `p`. [Product formation](universes.md#checking-a-symbolic-product-level)

The client function `forward` uses the proof to turn a `Fin p.stored` into a `Fin (p.levelAt p.length p.position)`. Its motive returns `Fin m` at level zero for every `m`. In the reflexivity branch the bounds coincide, so the original index `j` checks. For unknown `p`, checking `p.Carrier` directly at `$ { p.levelAt p.length p.position }` would require the two level expressions to convert. Merely projecting the witness does not perform that conversion. A format that always uses `pick` can omit `levelAt` and name `pick` in the type of `agrees`.

At length two, `pick` returns 1 at the first position and 0 at the second. The first record carries the *type* `Nat`, and the second carries the *value* `7`. The last binding gives `answer` the type `get first`, which reduces to `Nat`, and the value `get second`, which reduces to `7`. Changing only the first call’s position to the second makes its proof fail at `Eq0 Nat 1 0`. The carrier check fails in both directions. At the first position, `pack 1 Nat 7` supplies a level-zero type where level one is required. At the second, `$ { 0 }` as the carrier would be one level too high. The fixture checks the two records and proves that a claimed level of 1 at the second position is impossible. [Checked examples](../../examples/BoundedPositionLevels.agda)

### Forwarding a stored level

With the [universe-generic identity](syntax.md#bindings-and-functions) in scope, this function typechecks without inspecting the contents of its argument.

```sigmal
read = \ (p : Packet) -> p.Carrier = identity p.n p.Carrier p.item;
read small
```

The first argument instantiates `u` with the static expression `p.n`. The next argument must have type `$ { p.n }`, which is exactly the declared type of `p.Carrier`. The last argument has type `p.Carrier`. Each comparison uses the same checked projection. None needs to extract a numeral. A consumer can replay these judgments from the checked types even when it has no body for the package. At `small` the call reduces to `7`.

Changing the call to `identity 2 p.Carrier p.item` fails for an arbitrary `p`. The carrier’s declared universe does not convert to `$ { 2 }`. A transparent package whose level projects to 2 supplies that conversion. A machine request returning a number cannot discharge the obligation by executing during checking.

A [selective binding](syntax.md#destructuring-bindings) preserves the same dependency even if it selects the fields in reverse order.

```sigmal
readSelected = \ (p : Packet) -> p.Carrier = {
    &{ item = x; Carrier = T; n = k; } = p;
    identity k T x
};
```

Here `T` stands for `p.Carrier` and `k` for `p.n`, so `T : $ { k }`. With an independent argument `q : Packet`, writing `identity q.n T x` fails because the checker cannot establish that `p.n` and `q.n` agree. When both projections reduce to zero, the call checks even if `p` carries `Nat` and `q` carries `Bool`. Only the level comes from `q`. The [Agda fixture](../../examples/UniverseBounds.agda) checks both the reordered bindings and the call with two different carriers at level zero.

### Reading an item at a requested type

Given `p : Packet`, a consumer might need `p.item` at a specific type `T : $ { p.n }`. Knowing `p.n = 0` would still leave both `Nat` and `Bool` possible. The consumer can ask for evidence that `p.Carrier` equals `T`. This example uses [`small` and `packType`](#a-universe-level-stored-in-a-record) and writes `S` for natural-number successor.

```sigmal
EqAt = \ (u : Nat) (A : $ { u }) (x : A) (y : A) -> $ { u } = #{
    Refl : EqAt u A x x;
};
readAs = \ (p : Packet) (T : $ { p.n })
           (e : EqAt (S p.n) ($ { p.n }) p.Carrier T) -> T =
    ^ e : (\ (C : $ { p.n }) (_ : EqAt (S p.n) ($ { p.n }) p.Carrier C) ->
            $ { p.n } = C) {
        Refl => p.item;
    };
large = packType 0 Nat;
&{
    number = readAs small Nat (EqAt.Refl 1 ($ { 0 }) Nat);
    type = readAs large ($ { 0 }) (EqAt.Refl 2 ($ { 1 }) ($ { 0 }));
}
```

In `EqAt`, the [uniform parameters](kernel-inductives.md#inferring-the-parameter-prefix) are `u`, `A` and `x`. The index is `y`. To compare two items of type `p.Carrier`, use `EqAt p.n p.Carrier`. To compare the carriers themselves, use `EqAt (S p.n) ($ { p.n })`. Dropping the successor would require `$ { p.n }` to belong to itself.

The [motive](indexed-elimination.md#equality-and-empty-elimination) returns the right endpoint `C`. In the `Refl` arm, that endpoint is `p.Carrier`, so `p.item` checks. With an unknown witness the match waits. Returning `p.item` directly would require `p.Carrier` to convert to `T`.

The first call returns `7 : Nat`. The second returns `Nat : $ { 0 }`. In that call the two endpoints are `$ { 0 }`. Each belongs to `$ { 1 }`, so their equality lives in `$ { 2 }`. The [Agda fixture](../../examples/UniverseBounds.agda) checks both calls and the reduction on reflexivity for any packet. [Transport between abstract carriers](../checked-interfaces.md#passing-a-value-between-two-abstract-carriers)

### Collisions between computed keys

Check key distinctness after normalizing the key expressions. For example, with `n = .std.core.NatSym 16;`, the type `&{ @{ n } : Nat; @{ .std.core.NatSym 0x10 } : Bool; }` repeats one natural-number key and fails formation. Replacing the second key with `.std.core.TextSym "16"` gives distinct keys because the constructors differ. A second alias for `n` from another compile unit would give the same collision.

A literal must also have distinct keys. A label can use [earlier field values](syntax.md#scope-of-record-initializers), so resolving it may require checking those initializers first. Each resolved key must match exactly one field of the expected record. A caller cannot supply two initializers for one key by choosing different spellings. For a proposed function of two unrestricted keys `k, j : Sym`, distinct binder names do not establish that a record containing both labels is well formed. The caller could pass the same symbol twice. Generic [projection justified by equality evidence](index.md#generic-projection-keys) illustrates how a branch can refine a key before checking a concrete record operation.

### Keeping an unknown key in a type

Suppose a packet stores both its size and its item count as `Nat`. A function that expects the size could just as easily receive the count. To catch that mistake, give each number a type that identifies its field.

In this [source example](../../examples/one-key.sigmal), the family `At` takes a symbol and a payload type. Its one constructor has the fixed name `Put`. A generic caller can pass `k` without knowing which symbol it denotes.

```sigmal
{{#include ../../examples/one-key.sigmal}}
```

Both `k` and `A` are [uniform parameters](kernel-inductives.md#inferring-the-parameter-prefix). The only stored field has type `A`. Calling `get size Nat v` returns 17. Passing `At.Put (TextSym "count") Nat 17` to `get size Nat` fails because the [applied families](kernel-inductives.md#comparing-separately-declared-families) differ in their first argument. A transparent alias that simply returned `A` would lose this distinction.

The type catches a direct mix-up, but it cannot prove where the number came from. The constructor is public, so a caller with `x : At j Nat` can write `At.Put k Nat (get j Nat x)` for any `k`.

With `v : At j (P j)`, a caller can read the value at `P k` given `e : Eq Sym j k`. The motive of `readAt` returns `P z` at endpoint `z`. In the `Refl` arm, `get` supplies a value of `P j`. The final call returns 17. Merely having `e` in scope does not make `At j Nat` convert to `At k Nat`.

The [Agda example](../../examples/PacketLookup.agda) proves by cases that applying `Put` to the result of `get` rebuilds the original value. Reflexivity alone fails for an unknown `v`. For a constant `P`, `readAt` and `get` return equal values for any witness `e`. Proving this requires a match on `e`. Conversion alone leaves `readAt` stuck at an unknown witness.

Use an [entry with a stored key](../collections.md#searching-a-list-by-a-symbol-value) when the reader needs to discover the key. Neither representation projects a field named by an unresolved symbol. A pair of values of types `At j A` and `At k B` still makes sense when `j` and `k` coincide. A record with both keys would have a duplicate field.

### When a computed label reduces under a binder

To use a computed expression as a concrete field key, first check it at `Sym`, then reduce it in its declaration context. Its normal form must identify the whole key, including the payload. For example, `NatSym n` identifies the constructor but still needs the value of `n` to select a particular numeric field. A generic expression can also reduce to a concrete key while its argument remains unknown. A rigid `k : Sym` may instead name the sole field of a record. Its key stays symbolic until substitution, and the same `k` can project that field. A second field requires evidence that its key differs from `k`; the first profile does not infer that evidence. [Closed symbol values](symbols.md#other-symbol-constructors)

The following unit assumes the standard symbol constructors, `Nat`, `Bool`, and the ordinary equality family `Eq`. Both result fields contain 11. [Source unit](../../examples/computed-record-key.sigmal)

```sigmal
{{#include ../../examples/computed-record-key.sigmal}}
```

In `Row` and `read`, the application `f k` has type `Sym`. Reducing `fixed (f k)` gives `sizeKey` without inspecting `f` or `k`. Thus `Row f k` has the same field keys and types as `Packet` at every call. Changing the ignored argument to `f ($ { 0 })` is a type error even though raw beta reduction would erase it. Changing the body of `fixed` to return the text key `tag` instead makes the two fields collide.

`byCase` returns the same key for both Booleans, but a match on an unknown `b` stays neutral. A direct projection `r.@{ byCase b }` from `r : Packet` would need that expression to identify one of the known fields. More reduction steps cannot select an arm. The function `same` proves the key equation by cases. Then `readAt` matches on the proof, bringing the requested key into the form needed for the projection. At `Bool.False` both matches reduce. The [Agda fixture](../../examples/RecordKeyReplay.agda) checks both reads and rejects an ill-typed argument discarded by a constant function. Replacing the two clauses of its proof with `same b = refl` fails at the unknown Boolean. [Boolean elimination](kernel-inductives.md#standard-bool) · [Equality-based projection](index.md#generic-projection-keys)

### Forming a record type after refining its key

A function can return different structural record types for different symbols. In this unit, both types have a Boolean field named `tag`. A witness `s : Slot k` identifies the other field. Its key is the text symbol `size` in the `Named` arm and the natural symbol 0 in the `Numbered` arm. The selected field has type `Nat` in both cases. [Source unit](../../examples/selected-record.sigmal)

```sigmal
{{#include ../../examples/selected-record.sigmal}}
```

To check `Row`, eliminate `s` with the constant motive that returns `$ { 0 }`. That universe lives in `$ { 1 }`. Check each arm under the index supplied by its constructor. In source, both arms refer to `k`. In checked core, each `RecT` contains the corresponding concrete key. Changing `sizeKey` to `TextSym "tag"` creates two fields with the same key in the `Named` arm. Formation fails there even if the caller requests only the numbered row.

The other two matches have small motives. In `pack`, the motive `Row` gives each arm its expected record type. In `read`, the motive `Reader` puts the record argument inside the arm, where its type has reduced to the corresponding record. With an unknown witness, `Row k s` remains a match on `s`. Even the common field `tag` needs the checker to expose a record type before it can project it. A generic caller can pass a value of `Row k s` directly to `read k s` because the argument types already agree.

The unit returns 7 and 11. Passing `named` to `read zeroKey Slot.Numbered` fails because the field keys differ. For an arbitrary `n`, matching on `s` proves that `read k s (pack n k s)` equals `n`. Each constructor branch reduces to the selected initializer. Knowing only `s : Slot sizeKey` leaves the match on `s` stuck, so reflexivity alone cannot prove that equation at the unknown witness. The [Agda fixture](../../examples/RecordKeyReplay.agda) checks record formation, initializer types, and the selected value under both witnesses, rejects the duplicate key, and proves the round trip by cases. [Generic projections](index.md#generic-projection-keys) · [Indexed match motives](type-system.md#checking-a-match-result)

## Structural comparison

First check that each record type is well formed in its own declaration order. Require equal key sets. Compare the types at matching keys by conversion, identifying the field binders by key and preserving the identities of outer variables. One way to perform the comparison is to normalize each field type in its own context, representing earlier field variables by neutral references to their keys in *this* record. Compare those terms with corresponding field references identified. A nested record introduces its own binders, even if it reuses a key from the enclosing record. Two literals at the same record type compare at corresponding keys by conversion of their initializers.

For example, `A : $ { 0 }`, `item : A`, and `count : Nat` permit `count` to move before `A`. With no enclosing binding for `A`, moving `item` before `A` leaves the reference unbound and fails formation. Replacing the type of `item` with `Nat` changes the record type. In the original, `item` refers to a bound type that can vary with the record.

Consider two nested records that use the same field names. Both declarations below are well formed.

```sigmal
FromOuter = &{ A : $ { 0 }; cell : &{ item : A; A : $ { 0 }; }; };
FromInner = &{ A : $ { 0 }; cell : &{ A : $ { 0 }; item : A; }; };
p : FromOuter = &{ A = Nat; cell = &{ A = Bool; item = 7; }; };
p.cell.item
```

In `FromOuter`, the inner `A` has yet to come into scope when the checker reaches `item : A`. The item has the outer field’s type, so the projection returns `7 : Nat`. In `FromInner`, the same occurrence refers to the inner field. Checking the literal at that type would require `7 : Bool` and fails. Sorting the field names before resolving their binders would lose this distinction.

The [finite checker fixture](../../examples/FunctionNormalization.agda) tests the comparison after name resolution. With two type variables and an item declared at the outer type, it accepts the item at that type and rejects it at the inner type. Both checks need zero reduction steps.

### When a field dependency reduces away

Assume an outer type `A : $ { 0 }`. Each of these declarations mentions its first field in the type of its second field.

```sigmal
keepA = \ (_unused : A) -> $ { 0 } = A;
Left = &{ x : A; y : keepA x; };
Right = &{ y : A; x : keepA y; };
asRight = \ (r : Left) -> Right = r;
```

The function checks. In `Left`, the type of `y` reduces to `A` even with `x` unknown. In `Right`, the type of `x` reduces to the same outer `A` with `y` unknown. Both types therefore have `x : A` and `y : A`. Building one dependency graph from both source texts would give a cycle and reject this function. Each declaration is already in scope order when the checker reduces its field types.

Replace both uses of `keepA` with a parameter `F : A -> $ { 0 }`. Both records still form. At key `x`, the checker now compares `A` with the neutral application `F y`, so the function fails. Comparing two copies of `Left` with that same parameter succeeds. A shared field dependency can remain in the normal form.

The [comparison fixture](../../examples/RecordFieldComparison.agda) accepts raw telescopes with resolved natural-number keys and field types from the finite function fragment. It validates the enclosing context and each declaration, checks the key sets, then normalizes each field type under its original binders. For comparison it gives earlier record fields names derived from their keys and keeps outer variables in a separate range. Renaming lifts under binders inside the field type. For example, exchanging two type fields preserves a later function field of type `x -> y` if the domain and result still refer to those same keys. Reversing the references changes the type. The fixture also rejects an unbound field type and a duplicate key. With one reduction step per request the fixture leaves the comparison of `Left` and `Right` incomplete. Two steps unfold `keepA` and apply its lambda, and the comparison succeeds. A missing key in an otherwise formed record already settles a different comparison at one step.

### Comparing keys from two checked interfaces

Suppose each producer stores the keys of a record in a private table. In the left table, slots 0 and 1 refer to local sites A and B respectively. In the right table, slot 0 refers to site B, and slots 1 and 2 both refer to A. The same slot number can therefore designate different keys. Two slot numbers can also designate the same key.

An independent checker can resolve the keys against their own producers and put the results in a single list for this comparison. Assign each field the position of the first matching key in that list. Repeated occurrences receive the same number. Looking up an assigned position recovers its key, so distinct keys always receive different numbers. The checker keeps the declarations in their original order while it checks the field types. The list can be discarded after this comparison. [Replaying closed symbol keys](symbols.md#replaying-a-closed-symbol-key)

| Inputs to the record comparison | Verdict |
| --- | --- |
| One type field at left slot 0 and one at right slot 1 | Equal when the field types agree. Both fields have key A. |
| One type field at slot 0 on each side | Distinct. The keys are A and B. |
| Two fields at slots 0 and 1 on each side, all of type `$ { 0 }` | Equal. Both records have one field at A and one at B. |
| One right-hand declaration with fields at both slots 1 and 2 | Invalid. Resolving both references gives duplicate key A. |
| A needed producer reference has yet to finish replay | Incomplete. A later successful replay can supply a matching key. |

Comparing the two-field records cannot [recover the private numbering](symbols.md#recovering-the-meaning-of-a-private-slot). The records compare equal even though slot 0 selects a different key in each. Now add a function field `m` with its argument type at slot 0 and its result type at slot 1. Write `X` and `Y` for the types at keys A and B. The left record requires `X -> Y` and the right requires `Y -> X`. Reversing the two slot references on the right restores equality.

The [comparison fixture](../../examples/RecordKeyReplay.agda) also pairs A with `NatSym 7`. It accepts an exchange of the two fields when `m` still takes its argument type from A and its result type from the numeric key. Keeping the original binder positions in the type of `m` reverses the dependency and fails the comparison.

The fixture proves the slot laws for any finite table, given exact equality of resolved site identities. It starts with elaborated field types and keys in one of the four closed symbol forms. For any two producers that encode the same ordered declarations on each side, it proves that replay gives the same verdict at the same reduction allowance. The field checker can then compare the two sides even when they declare fields in different orders. In one example all keys resolve, but comparing the field types takes two reduction steps. With an allowance of one step the comparison stays incomplete.

#### From field labels to kernel conversion

Take the resolved keys `(A, B)` on the left and `(B, A)` on the right. The field checker uses the positions of the first occurrences in `(A, B, B, A)`, so its labels are `(0, 1, 1, 0)`. How do these labels relate to the terms a kernel would compare?

The [Agda proof](../../examples/FieldKeyContext.agda) builds a context for this comparison alone. It scans the resolved keys from right to left. A local key gets a fresh variable of the abstract site type only if its origin has no variable yet. Text, numbers and bytes need none. Thus the context has exactly one site variable for A and one for B, even when several paths lead to A.

Every key in the list gives a [well-typed term](symbols.md#comparing-all-four-kinds-of-keys). Replacing its site variable, if any, with the corresponding origin recovers the resolved key. For any two occurrences in the list, **the field labels agree exactly when the terms convert**. This covers two occurrences on the same side too, so a duplicate stays a duplicate.

The same equivalence holds after [supplying witnesses for all the site variables](symbols.md#witnesses-for-the-site-parameters). The checker can compare the resolved keys directly. The proof needs no persistent table. A fresh comparison can assign a different label or variable number to the same origin.

#### Renumbering resolved fields

Suppose one checker labels the fields `X`, `Y` and `map` with 0, 1 and 2. A second checker uses 1, 0 and 2. Both should accept a call whose result is `r.X -> r.Y` and reject the claim `r.Y -> r.X` when the two types are distinct.

The [replay proof](../../examples/LabelReplay.agda) covers any bijection of natural-number labels in the finite record fragment. First resolve each producer’s private slots in its own table. Apply one renumbering throughout the resulting context, claimed type and term. The [renaming](../../examples/FieldLabels.agda) changes declaration keys, literal keys and projections together. Variable indices and universe levels stay put.

The [conversion proof](../../examples/LabelConversion.agda) follows reduction and exchange through that change. In the [comparison representation](#comparing-nested-declarations-by-key), a declaration’s wrapper carries an internal zero. That zero stays fixed even when a field numbered zero moves to one. The actual keys occur in the enclosed table and in projections from its receiver. The proof checks this distinction recursively, including in annotations.

Any injective renumbering [preserves a typing derivation](../../examples/LabelTyping.agda). For a bijection, the inverse recovers the original derivation’s judgment. Thus unrestricted replay gives the same verdict in both numberings, including for rejected claims. Sorting by the new numbers can change the order of entries. Compare sorted representations only after bringing both sides into one numbering.

The [finite table proof](../../examples/FiniteLabels.agda) constructs this bijection for two temporary tables. List the resolved keys used anywhere in the judgment. Each must occur in both tables. The proof maps its first position in one table to its first position in the other. Repeated keys already match, and a swap for a new key leaves the earlier matches intact.

The proof pairs two copies of the same judgment, keeping binders and fields in the same order. At each declaration, literal entry or projection, the two labels must come from the same occurrence in the list. Induction on these pairs shows that the bijection carries the entire first judgment to the second. Only the temporary tables can change order in this argument.

For example, take the tables `(X, X, item)` and `(item, X)`. In `r : &{ X : $ { 0 }; item : X; }`, the judgment `r.item : r.X` uses labels 2 and 0 in the first table and 0 and 1 in the second. The proof checks that renumbering the whole first judgment gives the second. Leaving 0 in the claimed type would give `r.item : r.item`, which fails.

**Equal verdicts cannot establish key identity.** Change the declaration to `&{ X : $ { 0 }; item : $ { 0 }; }`. Now projection 0 has type `$ { 0 }` under either numbering. It selects `X` with the first table and `item` with the second. A consumer must still [check the private slots against their origins](symbols.md#recovering-the-meaning-of-a-private-slot). Merging both keys into label 0 would instead make the checker reject the duplicate declaration.

#### What a comparison proves about local keys

Suppose the left record has one type field at key A. The right record uses slots 0 and 1 for two type fields. A reader has [checked the slots against an ordered pair of known origins](symbols.md#when-two-declarations-share-a-numbering).

| Origins at slots 0 and 1 | Verdict |
| --- | --- |
| `(A, B)` | The records differ. The right record has an extra field at B. |
| `(A, A)` | The right declaration is invalid. Either slot alone gives a record equal to the left one. Using both repeats key A. |

The [Agda proof](../../examples/SiteBindings.agda) covers any ordered tree of these references. Suppose the comparator returns **equal** or **distinct**. Pick any local field name on either side. Its slot occurs in that side’s encoding, and the supplied table accounts for the whole tree on that side. Every table that explains the tree gives that slot the origin the comparator used. A record with only a text key such as `m` needs no lookup in its local table.

The proof assumes the reader already knows the origins and has all defining occurrences for each numbering. It covers field names only. [Version 1 of the proof package](../checked-interfaces.md#importing-another-package) supplies no evidence for resolving local keys.

#### Returning a record unchanged

Let `R(a)` be the record type with one field at key `a` of type `U 0`. A client offers the identity function on `R(a)` at the type `R(a) → R(b)`. Returning the argument unchanged requires the two record types to convert. Constructing a new record with key `b` and the old field value would be a different function.

The [Agda proof](../../examples/RecordIdentity.agda) compares the two declarations for any pair of resolved keys. The field types already agree. The record checker returns equal exactly when the [generated key terms convert](#from-field-labels-to-kernel-conversion). Putting both fields in a single declaration then gives a duplicate. If the keys differ, the two-field declaration checks.

We can test the same conversion in the finite function checker. In the common key context, assume one fresh type family `D : Key → U 1`. The level matches that of a record storing a type in `U 0`. Check the following term and type.

```text
λ (r : D a). r    :    D a → D b
```

The lambda has type `D a → D a`. If the keys convert, so do the two function types. Conversely, if the lambda checks at the displayed type, uniqueness of typing and [product conversion](kernel.md#what-conversion-of-two-products-tells-the-checker) give conversion of `D a` and `D b` under the argument binder. As `D` is an [assumed function](kernel.md#comparing-applications-of-an-assumed-function), its arguments must convert. Removing the two fresh bindings recovers conversion of the keys in the original context.

In the [package example](../checked-interfaces.md#reading-a-private-slot-in-the-claim-or-evidence), the checker tests `λ (r : D c). r` against `D a → D b`. Its written key `c` can come from a third slot. The inferred type is `D c → D c`. Product conversion now gives two comparisons. The domain requires `c` to convert to `a`, and the result under the binder requires `c` to convert to `b`. The proof `Written.necessary` recovers both field comparisons in one shared key context. Conversely, `Written.accepts` derives the claimed typing when both comparisons succeed.

If a [caller requests](../checked-interfaces.md#a-caller-with-a-different-numbering) `D x → D y`, compare the advertised type `D a → D b` with that request after the original proof checks. The caller supplies `x` and `y` independently. The checker represents all five keys in one context, giving each distinct site one variable. The same product argument shows that the caller can use the proof exactly when `a` converts to `x` and `b` converts to `y`. The fixture uses the kernel’s ordinary conversion test for this comparison.

This proves agreement with the record checker for this shape. A definition that ignores its key could make `D a` and `D b` convert for any two keys. The proof keeps `D` abstract and supplies no general representation of whole records.

### Comparing records with a reduction limit

For this fragment, increasing the allowance preserves any completed comparison. Its three possible verdicts are equal field types at every key, distinct record types, and invalid input. By [strong normalization in the finite function kernel](finite-normalization.md#why-the-target-terminates), every fixed pair of raw telescopes in a fixed raw context reaches the unrestricted verdict at some finite allowance. The proof takes the maximum needed along the actual comparison. A difference in keys can end the comparison once both records have formed. [Proof for the field comparator](../../examples/RecordComparisonBudget.agda)

For example, let `S` be a transparent name for `$ { 0 }` and assume `X : S`. Checking a field of type `X` takes one step to expose its universe. Compare this declaration with a malformed telescope whose first field refers to a nonexistent binder. At allowance zero, checking the `X` field first exhausts the allowance. Checking the malformed field first reports the invalid reference immediately. At allowance one both orders reject the input. If the other telescope is empty instead, the comparison finishes at one with two well-formed records whose key sets differ.

### Exchanging independent fields

Suppose a record has `rows : Nat`, `columns : Nat`, and `cells : Vec (Vec U8 columns) rows`. Put `columns` first and the type of `cells` still describes the same matrix. The outer vector has `rows` elements in either declaration. Replacing the outer length with `columns` would ask for three rows in a two-by-three matrix.

At the point of exchange, let the two fields have types `A` and `B`, both well formed before either field is bound. Let the remaining fields have types given by a telescope `rest a b`, where `a : A` and `b : B`. Exchanging their declarations takes values `(a, b, tail)` to `(b, a, tail)`. The tail still has type `rest a b` because references in it follow the field keys. Every projection therefore returns the same type and value, including projections into a tail that depends on both fields.

The [Agda exchange proof](../../examples/RecordExchange.agda) checks this for an arbitrary tail and every field position. It takes already resolved, distinct keys and works at any fixed universe for the field types. Even when both fields have the same type, changing the tail to `rest b a` fails for an arbitrary `rest`. The fixture checks the values and their projection types. Sigmal’s conversion rule above determines when the checker accepts the two record types as equal.

### Comparing declarations through a fresh receiver

Take two record declarations `R` and `S`. Suppose both have fields `X` and `Y` for types, followed by `map : X -> Y`. Exchanging the type fields changes the positions of the two binders. To see whether `map` still has the same type, compare its type on a fresh receiver `x`. Both declarations should give `x.X -> x.Y`. Keeping the old binder positions after the exchange would give `x.Y -> x.X` on one side.

The [comparison fixture](../../examples/CompareDeclarations.agda) works on the [finite function and record fragment](#checking-a-complete-record-from-raw-terms). It checks the context and each declaration in its own field order. A malformed declaration fails here, even if reduction would discard the offending subterm. The comparison then uses a single pass over the fields of `R`.

1. Require equal key sets. Formation has already ruled out duplicates.
2. Assume `x : S`. Walk `R` in declaration order. For its next field `k : A`, earlier field references in `A` have already been replaced by projections from `x`.
3. Look up `x.k : B` in `S`. Compare `A` and `B` by conversion in this same context. A mismatch ends the comparison. Exhaustion leaves it incomplete.
4. On success, `x.k` also checks at `A`. Substitute it into the rest of `R` and continue.

This checks both types of each field without assuming `x : R`. Even if `B` mentions a field that comes later in `R`, all of `S` is available. The [example with `keepA`](#when-a-field-dependency-reduces-away) takes one step per comparison here. This checker expands transparent local definitions before it counts contractions, leaving only the function application. Replacing `keepA` with the opaque `F` makes the declarations differ.

A successful pass gives a [correspondence](../../examples/RecordCorrespondence.agda) in both directions. Every key of `S` occurs in `R`. Any other derivation of the type of `x.k` from `S` must give a convertible type. The conversion evidence uses the same fresh variable in both directions. Extending the environment with an assumption adds no unfolding equation. Substituting a receiver for that variable preserves the conversion of the two projected types.

A successful comparison also survives substitution for outer parameters, provided the substitution respects the local definitions. A failed comparison need not survive. With distinct type parameters `A` and `B`, the declarations `&{ item : A; }` and `&{ item : B; }` differ. They agree when the caller supplies the same type for both parameters. The [allowance proof](#checking-a-complete-record-from-raw-terms) applies to each comparison of checked declarations. Specialization may change how many steps it takes.

The [level proof](../../examples/RecordFieldLevels.agda) gives a second consequence. Every field of `R` has the same level as its counterpart in `S`, so the maximum for `R` is at most the maximum for `S`. Reversing the argument gives equality, including for empty records. The proof needs no closed inhabitant of either type.

This proof works at the outer declaration. It uses fixed declaration order when comparing the types of the projections.

### Comparing nested declarations by key

Suppose `package` has type `R` from the previous example and `item` has type `package.X`. Replacing `R` with `S` preserves the pair’s type, even in a function domain. The inner `map` still goes from `X` to `Y`, and `item` still refers to `package.X`.

The [nested comparison](../../examples/NestedConversion.agda) uses a fresh receiver for **each** declaration. In [the example with two fields named `A`](#structural-comparison), call the outer receiver `p` and the inner one `c`. The type of `item` becomes `p.A` in `FromOuter` and `c.A` in `FromInner`. Those projections differ even when a particular value happens to store the same type in both places.

1. Check both terms in the same valid context. Each declaration must have a complete list of distinct, resolved keys. Its field types may use earlier fields in its own order.
2. Expand local definitions and reduce each term, including its annotations and the bodies under binders. If either side runs out of steps, the comparison is incomplete.
3. Build the [comparison representation](../../examples/DeclarationCode.agda) from each normal form. Group the field types of each declaration under one receiver binder. Replace references to earlier fields with projections from that receiver. A wrapper keeps this table distinct from an ordinary literal. Only a declaration can produce this wrapper. Projection from it has no reduction rule.
4. [Compare the tables and literal entries by key](#comparing-terms-after-reduction). The comparison can sort this representation freely. Sorting a source declaration could put a field before a binder it uses.

[Every checked term](../../examples/CheckedCodes.agda) has a representation. The [`Image.correct` proof](../../examples/DeclarationCode.agda) shows that computing it from the normal form gives the same result as carrying it through every reduction step. The checker can decide the comparison without evaluating the whole preservation proof.

Step 1 matters. In the Agda fixture, `RCons on 0 (U 0) (RNil on)` declares one field. Replace its tail with `var 0` and the representation still contains that one field. The [raw checker](../../examples/RawChecking.agda) rejects the second input because the tail must itself be a declaration.

The [field proof](../../examples/NestedFields.agda) gives an exact test. Each key must occur on both sides, and its two types must convert at the fresh receiver. The [converse proof](../../examples/LiteralAgreement.agda) brings each matching entry to the front by exchanges of distinct keys. The proof needs actual key membership. In raw syntax, projecting `k` from an empty literal gets stuck. A second literal could store that very expression at `k`. Comparing projection results alone would miss the absent key.

The representation [commutes with parallel reduction in both directions](../../examples/DeclarationSteps.agda). Replacing a field variable by a [projection from a fresh variable](../../examples/RigidSubstitution.agda) cannot enable a new contraction. Once a source term has reached normal form, every forward reduction of its representation ends at that same representation. Together with [confluence up to exchange](#comparing-literals-in-different-orders), this justifies a negative answer. The proof never needs to turn a sorted table back into a declaration.

[Earlier successful comparisons](../../examples/DeclarationOrder.agda) still give conversions here. A completed answer persists at larger allowances. For two well-formed types, [strong normalization](record-normalization.md) ensures that some finite allowance suffices. The [tests](../../examples/NestedExamples.agda) cover a hidden declaration, a reversed arrow, a missing key, and two literals with identical entries whose annotations differ.

The comparison retains all annotations and has no record η rule. Its inputs need typing derivations in the same valid context. The [raw checker](#checking-a-complete-record-from-raw-terms) builds those derivations and uses the comparison at each conversion, including inside a [dependent call](#passing-a-record-without-rebuilding-it).

#### Normal forms for checked terms

Two well-typed terms in the same valid context are convertible exactly when their **sorted comparison representations** agree after expansion and reduction. The [normalizer](../../examples/RecordNormalForms.agda) returns both a well-typed normal form and the representation used to compare it. The input types can be given separately. A successful comparison also implies that those [types convert](#why-convertible-types-have-the-same-level).

For example, normalize the declarations `R` and `S` above. Each keeps its original binder order. Their sorted tables agree because both give `map` the type `r.X -> r.Y` at the same fresh receiver `r`. Reversing the arrow changes the table. In the nested example, exchanging independent fields preserves the reference to `p.A`. Replacing it with `c.A` changes the table even though the last field name is still `A`.

The proof works for any two reduction paths that reach normal forms. If the inputs convert, [confluence up to exchange](#comparing-literals-in-different-orders) forces the final representations to agree up to exchanges. [Sorting](../../examples/CanonicalEntries.agda) gives identical terms. Conversely, each representation reaches its sorted form by exchanges. If the sorted forms agree, following one sequence forward and the other backward supplies the exchanges required by conversion.

The normalizer supplies a typing derivation for the reduct at the original type. It uses the sorted representation only for comparison. A reader comparing declarations from separate units must first [resolve both sets of keys](#comparing-keys-from-two-checked-interfaces) in the same context.

### When the result type projects from the argument

Take `extract = \ (r : R) -> (r.X -> r.Y) = r.map;` and a second function with `S` in place of `R`. Supply each function with a literal at its own domain. Both literals store the same types `A` and `B` and the same function `f : A -> B`, with their entries in different orders.

The [application proof](../../examples/NestedApplications.agda) separates the two premises. The function **types** must convert, and so must the arguments. [Product injectivity](kernel.md#what-conversion-of-two-products-tells-the-checker) gives matching result types under the binder. Substituting the two arguments preserves that match. The functions themselves need not return equal values.

In this example both calls return `f`. Each result type takes two projection steps to reach `A -> B`. The [test](../../examples/NestedExamples.agda) reports an incomplete comparison at one step and rejects `B -> A` at two steps when `A` and `B` are distinct parameters. More generally, projecting the same key from two convertible receivers at matching record types gives convertible field types, even when the two lookups cross different fields.

The [fixed-order checker](../../examples/RecordChecking.agda) accepts the first function applied to a literal annotated with `R` and rejects the same entries annotated with `S`. The [checker that compares declarations by key](../../examples/NestedChecking.agda) accepts both calls. Their result types still take two projection steps to reach `A -> B`.

### Passing a record without rebuilding it

The function below accepts an `S` and passes it directly to `extract`, which expects an `R`.

```sigmal
R = &{ X : $ { 0 }; Y : $ { 0 }; map : X -> Y; };
S = &{ Y : $ { 0 }; X : $ { 0 }; map : X -> Y; };
extract = \ (r : R) -> (r.X -> r.Y) = r.map;
\ (p : S) -> (p.X -> p.Y) = extract p
```

The call `extract p` has type `p.X -> p.Y`. This matters when the result type refers to the argument itself. If the caller rebuilt `p` as a literal `q`, a result of type `F q` could fail to check at `F p` for an opaque `F`. Sigmal has no rule identifying an unknown record with a copy of its fields.

The [typing rules](../../examples/RawTyping.agda) take conversion as a parameter. With [comparison by key](../../examples/NestedTyping.agda), the conversion rule gives `p` type `R` once we establish that `R` is well formed and that `S` converts to `R`. The application rule then substitutes `p` itself into the result type. The [checked example](../../examples/NestedPreservation.agda) derives the complete function and contracts `extract p` to `p.map` under the lambda. Reversing the arrow in just one declaration fails the comparison.

Two derivations for the same term in a valid context still give convertible types. In particular, two derivations of `p.map` can use different declarations. Comparing the field types at the same receiver accounts for the changed binder positions. At a universe, conversion requires the same finite level.

The [raw replay](../../examples/NestedReplay.agda) checks the forwarding function above without a supplied typing derivation. It needs no reductions to compare the two domains. A second test puts the argument inside another record. The outer declaration expects `package : R` and `item : package.X`. The literal supplies `package` at `S` and lists `item` first. The checker verifies `package` first, then checks `item` at the type stored in `package.X`.

#### Why convertible types have the same level

Compare the two versions of `extract`, one with domain `R` and one with domain `S`. They convert even though their annotations differ. Must their **types** also convert?

Yes. In the finite function and record fragment, suppose `t : A` and `u : B` in the same valid context. If `t` and `u` convert, [so do `A` and `B`](../../examples/ConvertibleLevels.agda). In particular, if `A : U i` and `B : U j` and the two types convert, then **`i = j`**. This follows because distinct finite universes never convert.

A conversion witness already supplies two finite reduction paths after expansion of local definitions. [Preservation](#reduction-inside-a-term) gives each endpoint its original expanded type. The endpoints can still contain redexes. The proof uses the agreement of their [representations](#comparing-nested-declarations-by-key) up to entry order, so it needs no assumption that reduction always finishes.

The proof follows the [parts of the first representation](../../examples/CodeParts.agda). Under a binder, [each side keeps its own context](../../examples/RelatedContexts.agda). Corresponding variables have convertible types and expand to convertible terms. For example, two local definitions can give the same variable the values `R` and `S`. The bodies can refer to that variable even if neither local definition has reduced.

For a record, first check each complete declaration in its own dependency order. Only then introduce a fresh receiver of that declaration’s type on each side. This gives both receivers all three keys even though their first fields differ. At `map`, both field types now read `r.X -> r.Y`. Each is already a smaller part of its declaration’s representation, so the proof applies recursively. Since every key occurs on both sides, [the maxima of the field levels agree](../../examples/TableLevels.agda).

The [examples](../../examples/LevelAgreement.agda) check the two functions, two unreduced local definitions and a pair of records with just one key. In the last pair, one field holds an empty record and the other holds a type in `U 0`. Their record types live in `U 0` and `U 1` respectively, which alone rules out conversion.

#### Reduction at the head of a term

The [substitution proof](../../examples/NestedTransport.agda) covers supplying an argument and discharging a local definition. In both cases, expanding after substitution gives the same term as expanding first and then substituting the expanded argument. When an initializer changes, the two results may differ by reductions or exchanges of literal entries. The proof checks this condition at each variable and shows that it survives crossing an assumption or a local definition. The terms substituted into an expanded expression must have [checked representations](../../examples/CheckedCodes.agda).

For a literal projection, keep the **whole literal** as the receiver. Suppose its entries checked in order `X, Y, map` and the projection uses order `Y, X, map`. The [selection proof](../../examples/NestedProjection.agda) locates `map` by key in the declaration used to check the entries. At each earlier field, the projection of the literal reduces to the initializer the checker substituted into the remaining fields. The selected initializer thus has a type convertible to the one the projection promises.

Conversion also requires the promised type to be well formed. The [reduction proof](../../examples/NestedReduction.agda) derives this from the typing judgment by substituting the checked earlier projections into the remaining declaration. It proves that contracting a lambda application, a local definition or a literal projection at the root preserves the assigned type.

#### Reduction inside a term

Assume types `A` and `B` and a function `f : A -> B`. Define `X` locally as the identity function on types applied to `A`. The body can use `f` at type `X -> B` because `X` unfolds and reduces to `A`.

Now reduce the initializer of `X`, leaving the body alone. Every reference to `X` now unfolds directly to `A`. One [parallel step](kernel.md#what-conversion-of-two-products-tells-the-checker) can reduce all the old copies of the initializer in the expanded body. The previous comparison still holds. Confluence joins this step with the reductions that justified the comparison.

The [preservation proof](../../examples/NestedPreservation.agda) also tests the same change in the first field of a literal. Reducing the initializer for `X` changes the type at which the checker must accept the later initializer for `map`. Both remaining declarations come from the same tail, so a parallel step relates corresponding field types in order. Each checked value can keep its place under the new type.

In the finite function and record fragment, every parallel reduction preserves the original assigned type. This covers single contractions anywhere in the term, including under binders and in annotations, and finite sequences of those steps.

### Closed normal forms

Suppose a checked term in the empty context reduces to a normal form. In this fragment, the [shape of the result](../../examples/ClosedRecords.agda) follows from its type.

| Type up to conversion | Possible closed normal forms |
| --- | --- |
| Universe | A universe, a product or a record declaration |
| Product | A lambda |
| Record declaration | A record literal |

A normal application would need a normal operator at a product type. That operator would be a lambda, so the application could still reduce. A normal projection would need a literal receiver. The [selection proof](../../examples/NestedProjection.agda) supplies a unique position for the key, even if the projection and the literal used different declarations. The projection could therefore still reduce. [Strong normalization](record-normalization.md) ensures that every well-typed term in this fragment reaches a normal form.

### Why records cannot supply a value of every type

Fix a finite level `i`. A closed normal inhabitant of `(A : U i) -> A` would have to be a lambda. [Product injectivity](kernel.md#what-conversion-of-two-products-tells-the-checker) makes its domain annotation convertible to `U i` and its body’s type convertible to the bound variable `A`.

Inside the body, the only assumption is a type variable. It can serve as a type, but it cannot supply a function or a record that would leave an application or projection stuck. The table above therefore gains just one possibility, the variable itself at a universe. None of the possible result types converts to the rigid variable `A`.

The [normal-form proof](../../examples/RecordConsistency.agda) rules out every possible normal reduct of a closed candidate. [Strong normalization](record-normalization.md#from-typing-to-termination) ensures that every checked candidate would have such a reduct. This excludes a closed inhabitant and hence a [general fixed-point operator](index.md#why-pure-code-has-no-general-fixed-point-operator). For each proposed operator, the [raw checker](#checking-a-complete-record-from-raw-terms) rejects the claim at every sufficiently large allowance. Exhaustion alone leaves the claim undecided.

### What opaque parameters change

Suppose a client sees `T : U 0` and `x : T`. An implementation can supply the empty record type for `T` and the empty record value for `x`. The [replay example](../../examples/RecordWitnesses.agda) accepts `x` at `T` and rejects it at the empty record type. The client has no equation identifying the two types.

To rule out a proposed fixed-point operator in this context, substitute the [checked witnesses](index.md#justifying-an-opaque-declaration) into its typing derivation. The operator’s type mentions neither parameter, so the result would be a closed operator of the same type. This argument works for any finite sequence of opaque parameters with joint witnesses in the empty context. It also applies to `(A : U i) -> A`. An explicit assumption of either type would let a client use it directly, but that assumption would itself need a witness.

Substituting the witnesses preserves typing. The [rejection proof](../../examples/RecordDecisions.agda) uses termination in the client’s context as well as the empty context. Running the checker only after substituting the witnesses could give a different verdict, as the example with `x` shows.

### Can a record change which argument a function returns?

Here the record lists its entries in the reverse of the declaration order. Projecting `first` returns `x`.

```sigmal
pick = \ (A : $ { 0 }) (x : A) (y : A) -> A = {
    pair : &{ first : A; second : A; } = &{ second = y; first = x; };
    pair.first
};
pick
```

**Every closed function** of type `(A : U i) -> A -> A -> A` in this fragment selects one fixed argument position at all calls. The function may build, pass and project dependent records internally. With just one argument of type `A`, it must return that argument.

The [proof](../../examples/RecordSelectors.agda) reduces the call once with fresh variables `X : U i`, `x : X` and `y : X`. A normal result of type `X` must be `x` or `y`. Neither can hide a stuck projection or application because `X` cannot convert to a record or product type. Two reductions of the same call cannot reach different variables, since the variables have no common reduct.

Substitute the caller’s type and arguments into the entire reduction. Every step remains valid, so the call reduces to the same argument position. The evaluator may take other steps first, for example if the supplied type itself reduces. The proof needs the function’s definition. If the client sees only an opaque parameter `f`, the call `f X x y` is already a normal form.

## A projection with a dependent result

Assume checked declarations `Nat : (U 0)` and `zero : Nat`. Let `R` abbreviate this core type. The variable `a` binds the type of the second field.

```text
(RecT [(A, a, (U 0)), (default, v, a)])
```

The first field type belongs to `(U 1)` and the second to `(U 0)`, so `R : (U 1)`. In a context containing `d : R`, the following term checks with type `(get d A)`.

```text
(get d default)
```

Take `d` to be `(rec R [(default, zero), (A, Nat)])`. Substituting into the second field's type gives `Nat`, so the initializer `zero` checks. The projection reduces to `zero`, and its type reduces to `Nat`. Replacing `zero` with `(U 0)` fails the initializer check. Replacing the key `default` with a second `A` fails the key check before projection.

### Checking projections before the caller supplies a record

Suppose a client returns `d.default` at type `d.A`. The [finite checker](../../examples/RecordLiteralChecking.agda) can check this body while both projections are unknown. It checks the full field declaration, then represents the projections by fresh variables in declaration order. For `d` it adds `a : U 0` followed by `v : a`. Looking up `default` yields `v`, and looking up `A` yields the type `a` that the client promised.

The same key on another record can have another type. Take two [tables](kernel-inductives.md#applying-a-family-from-a-record) `r` and `s`. Opening both gives four variables.

```text
r.Shape : U 0       r.P : r.Shape → U 0
s.Shape : U 0       s.P : s.Shape → U 0
```

After opening `s`, the reference to `r.P` must cross two more binders. Its domain remains `r.Shape`. The [replay](../../examples/RecordProjectionReplay.agda) checks both projections and finds that their types differ. Leaving the reference in its old position selects `s.P` and fails the check against the type of `r.P`.

When a caller supplies a literal, the checker matches its initializers by key. The same lookup that identifies the variable for a key proves which initializer replaces it. Substituting the initializers into the variable’s type gives the field type with every earlier dependency filled in. The proof extends this substitution to any checked client term and its type. It covers outer arguments and references under function binders.

This representation covers direct projections of a record variable at resolved keys. The [nested projection proof](kernel-inductives.md#checking-the-path-to-each-child) opens an entire path to a leaf when generating recursive calls.

### Passing an unknown record to a function

Let `f : R → R` and `d, e : R`. What type can a caller give `(f d).default`? The result depends on the record that `f` returns. Even a function of type `R → R` can ignore its argument and return `e`.

The [record checker](../../examples/ProjectionIdentity.agda) derives `(f d).A` by substituting the entire call `f d` for the receiver. Assume that `d` and `e` are distinct variables. Here is what happens when the caller supplies an expected type for `(f d).default`.

| Definition of `f` | Expected type | Result |
| --- | --- | --- |
| Opaque | `(f d).A` | Accept |
| Opaque | `d.A` | Reject |
| Opaque | `(f e).A` | Reject |
| Identity | `d.A` | Incomplete at zero steps, accept at one |

Projecting the same key from convertible receivers always gives convertible results. When can the checker infer the converse? Expand local definitions first. If **neither receiver can reduce to a literal**, two projections convert exactly when their keys agree and their receivers convert. A record variable and a call to an opaque function both meet this condition. Reducing the projections can only reduce their receivers. Comparing the [codes of the reducts](#comparing-nested-declarations-by-key) preserves the outer projection and its key, so the comparison also relates their receivers.

The condition matters on both sides. Rebuild `d` with `copy : R = &{ default = d.default; A = d.A; };`. Both projections of this literal reduce to the corresponding projections of `d`. The literal and `d` [still differ under conversion](#rebuilding-a-record-from-its-projections).

Comparing `(f d).A` and `(f e).A` involves a second step. For an opaque parameter `f`, conversion of `f d` and `f e` requires conversion of the arguments. The [application proof](../../examples/ProjectionIdentity.agda) follows the reduction inside each argument. For instance, `f (id d)` converts to `f d` when `id` unfolds to the identity. If the caller supplies `f` as a function that always returns the literal above, both projections instead reduce to `d.A` even when `d` and `e` differ.

These deductions explain the replay results. The checker need only run [bounded conversion](#comparing-nested-declarations-by-key). Running out of steps gives no evidence that a receiver can never expose a literal.

### Representing fields by selector functions

A separate [proof in the function fragment](../../examples/RecordReceivers.agda) takes one checked declaration in a fixed context. It uses the [selector construction for recursive children](kernel-inductives.md#when-a-function-returns-a-record-of-children) with no leading arguments. For this declaration the finite function checker works under three assumptions.

```text
R        : U 1
A        : (r : R) → U 0
default  : (r : R) → A r
```

For any such finite telescope, assume a carrier at the maximum field level, zero for an empty telescope. Introduce one selector per field in declaration order. Its result type replaces each earlier field with the corresponding selector applied to the same `r`. The proof checks this context and shows that substituting these applications for the [field variables](#checking-projections-before-the-caller-supplies-a-record) preserves typing. A lookup by key picks the same position on both paths. The receiver can be any checked term of the carrier type.

With the three assumptions above, `default y` checks at `A x` exactly when the two records `y` and `x` convert. If `y` and `x` convert, so do `A y` and `A x`. Conversely, if `default y` has both types, uniqueness of types gives the same conversion. Since [`A` is opaque](kernel.md#comparing-applications-of-an-assumed-function), their arguments must convert.

A definition of `A` can ignore its argument. In that case the types can agree for different receivers. To relate a particular implementation to a literal, the proof requires each selector application to convert to its matching initializer. For example, take `R = U 0`. For each `X : U 0`, let `A X` be `X → X` and `default X` the identity on `X`. Both selectors compute by β reduction. A client checked with the field variables can use the literal’s initializers at the type expressed with these projections, even when the literal lists `default` first.

The selector assumptions belong to this proof alone. They give no fresh identity to the record. The [record checker](#passing-an-unknown-record-to-a-function) uses the ordinary [literal reduction rule](#formation-introduction-and-projection).

### Checking a function that projects one field

Let `P n` stand for `Same Unary Unary.Zero n` using the [identity example’s families](kernel.md#replaying-a-closed-identity-proof). Consider a function with the following type.

```sigmal
\ (n : Unary) (r : &{ a : Unary; proof : P a; }) -> P n
```

The body `r.proof` fails. Its type is `P r.a`. A caller can pass `n = Unary.Next Unary.Zero` and a record with `a = Unary.Zero`. The record can supply a proof about zero regardless of the separate argument `n`. Changing the field type to `P n` lets the body check.

The [replay fixture](../../examples/RecordProjectionReplay.agda) tests functions that take one ordinary argument and a record, project a static key, and have a result type independent of the record. It compares the record in the lambda annotation with the declared domain by key and conversion. It then opens the **declared** fields in order as fresh parameters and checks the resulting [ordinary abstraction](kernel.md#kernel-terms-for-functions-and-local-definitions). For the failing example, the check amounts to typing the following body.

```sigmal
\ (n : Unary) (a : Unary) (proof : P a) -> P n = proof
```

The checker moves the result type under both field binders. In `P n`, the reference to `n` must now cross two binders. Moving it past only one would turn the result into `P a` and accept the wrong proof. For independent fields, the annotation may list them in another order. Looking up the projection in that order after opening the declared fields could select a different parameter.

A call still needs a record. Substitute the first argument into the declared record type, keeping the earlier field binders in scope. Compare the literal’s type with that record type and check every initializer before projecting. For instance, a function returning `r.a` must reject a record with `a` equal to one and a proof by reflexivity at zero, even when `proof` arrives first. The same literal check can [project a family and apply it to an argument](kernel-inductives.md#applying-a-family-from-a-record). This call fixture keeps the result type independent of the record. The [body check above](#checking-projections-before-the-caller-supplies-a-record) also allows the result type to mention individual projections.

## Rebuilding a record from its projections

Suppose a checked interface supplies a record `r` with a length and a vector of that length. The consumer knows the record type but cannot unfold `r`. With `Nat` and `Vec` in scope, it can copy the fields.

```sigmal
Packet = &{ n : Nat; items : Vec Nat n; };
make = \ (count : Nat) (xs : Vec Nat count) -> Packet = &{ n = count; items = xs; };
rebuild = \ (r : Packet) -> Packet = make r.n r.items;
```

Projecting `(rebuild r).n` reduces to `r.n`. Projecting `(rebuild r).items` reduces to `r.items` at type `Vec Nat r.n`. The length and vector can both be unknown. More generally, at each field the rebuilt literal projects to the original initializer `r.key`. Substituting its earlier projections in the field type gives the same type as projecting directly from `r`. The [Agda proof](../../examples/RecordRebuild.agda) checks this for every position in a finite dependent record whose field types live in one universe.

The [joint typing proof](../../examples/RecordCorrespondence.agda) also covers a copy at a different declaration `S`. Suppose every field of `S` has a matching projection from `R` at a fresh receiver. Given `r : R`, a literal that lists those projections of `r` in `S`’s order checks at `S`. This explicit copy may leave out fields. To change only the annotation on an existing literal and keep all its entries, the proof requires [correspondence in both directions](#comparing-declarations-through-a-fresh-receiver). That accounts for every initializer, including any that the caller never projects. The [ownership checker](../owned-fields.md#moving-one-field-of-a-record) still distinguishes a copy from a move of an owned field.

A client holding `v : F r.n` can return it directly at `F ((rebuild r).n)` for any `F : Nat -> $ { 0 }`. The two lengths convert. Given an arbitrary `P : Packet -> $ { 0 }` and `v : P r`, returning `v` at `P (rebuild r)` fails. Conversion sees an opaque receiver on one side and a literal on the other. A witness of `Eq0 Packet r (rebuild r)` lets the caller transport `v` across that equality. If the receiver is already `make count xs`, both records reduce to literals with the same entries and reflexivity supplies the witness, even for unknown `count` and `xs`. [Sigmal example](../../examples/record-rebuild.sigmal) · [Equality and transport](indexed-elimination.md#equality-and-empty-elimination)

For the empty record type `R : $ { 0 } = &{};`, rebuilding any `r : R` gives the empty record literal. There are no projections to compare. The [conversion test](../../examples/RecordNormalForms.agda) still distinguishes a variable `r` from that literal. A failure of reflexivity here establishes no proof of inequality. The empty block `{}` belongs to the inductive type `Unit`, which has its own eliminator. [Empty record notation](syntax.md#empty-record-notation) · [The sole constructor of Unit](kernel-inductives.md#checking-a-result-indexed-by-unit)

### How projection interacts with function reduction

Suppose a function returns a record whose `item` field contains a call. The caller can reduce the call inside the function body, or apply the function and project `item` first. In either order the caller reaches the same value.

```text
get ((λ x. {item = (λ y. y) x}) a) item
    → get ((λ x. {item = x}) a) item
    → get {item = a} item
    → a

get ((λ x. {item = (λ y. y) x}) a) item
    → get {item = (λ y. y) a} item
    → (λ y. y) a
    → a
```

The [raw term grammar](../../examples/RawTerms.agda) represents the literal by its annotation, its list of resolved keys and one initializer per key. The annotation and all the initializers use the enclosing scope. The [confluence proof](../../examples/RawConversion.agda) adds literal projection to β and `let` reduction. A projection can contract when its key occurs exactly once. The key list stays fixed throughout reduction, so either path out of the literal selects the same position. Renaming or substituting into the selected initializer gives the same term as doing so throughout the literal and then selecting it. These facts let the proof join a step inside a literal with one that projects from it.

The [rebuilding proof](../../examples/RecordReduction.agda) gives three consequences.

- Projecting a copied field reduces to the original projection, even on an unknown receiver.
- A free variable with no definition stays a variable. A literal stays a literal. They have no common reduct, even for the empty record.
- When the receiver is already a literal with distinct keys, rebuilding with the same annotation and key order reduces to that literal. Each copied projection selects its original initializer.

Conversion can use a reduction backwards, for example to introduce a discarded argument containing a record. If neither endpoint contains records, confluence gives two forward paths to a common reduct. Substitution and reduction preserve the absence of records along both paths. Thus β and `let` alone still suffice to compare the endpoints.

The [shared checker](kernel.md#checking-raw-input) has a function-only instance and an [instance with records](#checking-a-complete-record-from-raw-terms). The latter rejects any duplicate, including a duplicate of a field the caller never selects.

### Comparing literals in different orders

Let `x` and `y` be distinct variables of the same type. Consider three literals with the same annotation.

```text
a = { left = x, right = y }
b = { right = y, left = x }
c = { right = x, left = y }
```

The first two literals convert. Moving the entry for `left` changes its position and keeps its value `x`. The last literal assigns `y` to `left`. The [exchange proof](../../examples/LiteralExchange.agda) rules out conversion between `a` and `c`, even if a proposed conversion takes a detour through applications or local definitions.

An exchange swaps two adjacent entries with distinct, resolved keys. The initializer travels with its key. The [literal checker](../../examples/RecordComputation.agda) proves that any permutation of a checked list of entries gives a sequence of these exchanges. The rule applies to core literals, where initializers have no sibling binders. [Source initializer scope](syntax.md#scope-of-record-initializers), [field declarations](#exchanging-independent-fields) and [ABI layout](../ffi.md#foreign-record-layout) have their own ordering rules.

Suppose two terms differ by exchanges and one takes a parallel reduction step. The other can take a matching step, after which the results still differ only by exchanges. Two cases explain why this works.

- **Projection.** The selected key occurs exactly once. Its new position still points to the corresponding initializer.
- **Substitution.** A function can use its argument several times, even in an annotation under another binder. The proof allows the same exchange in every copy. It retains the annotation and compares its contents.

Repeat this argument along both reduction paths. Together with [confluence at fixed order](#how-projection-interacts-with-function-reduction), it gives an [exact criterion for raw conversion with exchange](../../examples/RawExchange.agda). Each term can reduce forward to a result that agrees with the other result up to exchanges. Conversely, two such paths and the exchanges between their endpoints give a conversion.

It follows that convertible literals have convertible annotations. For every key occurring exactly once on one side, that key occurs exactly once on the other side and the two initializers convert. This holds in both directions. A free variable still cannot convert to a literal. For two record-free terms the exchanges have no effect, so β and `let` still suffice. [Product injectivity](kernel.md#what-conversion-of-two-products-tells-the-checker) also survives exchanges inside the domain and codomain. The proof supplies no termination bound for finding the two paths.

### Comparing terms after reduction

How can a checker tell whether two normal forms differ only in literal entry order? Consider a literal `b` with the entries `[(right, y), (left, x)]` and an identity function. The [executable comparison](../../examples/RecordConversion.agda) can compare the following raw terms with a finite step allowance per side.

| Left | Right | Allowance | Result |
| --- | --- | ---: | --- |
| `b` | The same literal with `left` first | 0 | Convert |
| `(λ z. z) b.left` | `x` | 1 | Incomplete |
| `(λ z. z) b.left` | `x` | 2 | Convert |
| `(λ z. z) b.left` | `y` | 2 | Differ |

The fixture expands local definitions before counting steps. It searches the children of a term from left to right before trying the outer redex. In the example it projects `x`, then contracts the application. A finished comparison stays finished with the same evidence at every larger allowance.

Once both sides have stopped reducing, the checker [sorts literal entries](../../examples/EntrySort.agda) by resolved key throughout each term. It includes entries inside annotations and under binders. This checker keeps declarations in order. The [nested comparison](#comparing-nested-declarations-by-key) first gives each declaration its own receiver so that the same sorting test can compare field types by key. The final [structural comparison](../../examples/RawEquality.agda) includes every annotation and binder reference.

Two facts justify the [sorting test](../../examples/CanonicalEntries.agda).

1. Each term reaches its sorted form by exchanges. Inserting an entry moves it past smaller keys only. A checked term therefore keeps its type.
2. Exchanging two distinct keys gives the same sorted form. Inserting those entries in either order gives identical results, even if the remaining list contains duplicates.

Equal sorted forms therefore witness exchange. Conversely, if the original terms convert, their normal forms can differ only by exchanges. Different sorted forms rule this out. A term that still has a redex at the limit gives an incomplete check.

These statements about exchange hold even on malformed input. For example, sorting `[(1, x), (0, z), (1, y)]` puts `0` first and keeps `x` before `y`. No exchange can reverse those two entries with key `1`. Projection at that key has no raw step. [Typing](#typing-the-projection-and-its-reduct) rejects the duplicate before a program can use the literal.

### Can records change a comparison of function terms?

Suppose two terms in the [finite function fragment](kernel.md) fail to convert. Could a checker that also understands records equate them? A conversion can run a projection step backwards, turning `t` into `(&{ item = t; }).item`. So even a comparison of two function terms can pass through a record.

The [embedding proof](../../examples/FunctionEmbedding.agda) shows that both checkers give the same conversion judgment for the original terms in the original context. It keeps the annotations, parameters and [local definitions](kernel.md#comparing-terms-under-local-definitions). Looking up a variable, expanding a definition and substituting an argument all commute with this translation. Each typing derivation therefore carries over to the record checker.

For the reverse direction of conversion, [reduce both terms forward](../../examples/RawExchange.agda) until they agree up to exchanges of literal entries. Every step from a translated function term comes from a step in the function fragment. Neither path can introduce a record, so there are no entries to exchange. The two paths already meet in the smaller fragment.

### Finding the record type behind an alias

A checker about to project `r.item` needs a record declaration. Suppose the context binds `A : U 0`, defines `T = { item : A }` and then assumes `r : T`. The [type inspection fixture](../../examples/RecordHeads.agda) answers three questions about this context.

| Question | Answer |
| --- | --- |
| Does `T` expose a record type? | Yes. The field `item` has type `A`. |
| Does `T` expose a function type? | No. Its outer record constructor cannot become a product. |
| Does `A` expose a record type? | No. The assumption has no definition in this context. |

Expanding a local definition keeps the binder positions. Count from the innermost binder, starting at zero. In the original definition of `T`, index zero names `A`. In the context of the projection, zero names `r`, one names `T` and two names `A`. Expansion substitutes the definition with its references shifted. The [typed substitution rule](kernel.md#substitution-in-a-dependent-context) shows that the expanded type still lives in the original universe. In particular, the type of `r.item` refers to index two.

After expansion, a visible universe, product or record type answers the question immediately. Even if a field type contains a `let`, recognizing the record or ruling out a product costs zero contractions. For other terms the fixture tries [bounded reduction](#comparing-terms-after-reduction). A `let` that returns `T` needs one contraction in this example. An allowance of zero leaves that check incomplete.

A positive answer supplies the level, the checked product or the checked record declaration, together with conversion from the original type. A negative answer rules out every convertible type of the requested form. Reduction and entry exchange preserve each of these outer forms, so the [conversion criterion](#comparing-literals-in-different-orders) precludes a different one. Both answers persist at larger allowances.

### Comparing computed record types

To compare two computed record types, expose a declaration from each and [match their fields](#comparing-declarations-through-a-fresh-receiver). Take `R = { X : U 0, Y : U 1 }` and `S = { Y : U 1, X : U 0 }`. The [alias fixture](../../examples/CompareAliases.agda) compares `let Z : U 2 = R in Z` with `(λ Z : U 2. Z) S`. At zero steps the check is incomplete. One step per request exposes both declarations, and the comparison succeeds. Exchanging the levels assigned to `X` and `Y` in `S` makes it fail even though the two records still inhabit `U 2`.

The choice of declarations can affect the number of steps. It cannot change a completed verdict. Any two declarations exposed from the same type convert by the existing fixed-order rules. Their projections therefore correspond. If another choice of declarations gave a match, composing these correspondences would also give a match for the declarations the checker found.

On success the original types inhabit the same exact universe. For a literal, the proof constructs a new literal with the other annotation and the same entries. For an arbitrary receiver, it [rebuilds the record](#rebuilding-a-record-from-its-projections) at the other type. The original receiver keeps its type in the fixed-order checker.

A completed negative answer rules out a matching pair of exposed records in the current context. For example, an opaque type parameter `A` converts to itself, but comparing `A` with itself by this test fails because neither occurrence exposes a record.

## Why literal projection preserves types

Let `r` be a literal checked at a record type with field types `Aᵢ`, binders `xᵢ`, and keys `kᵢ`. For field *i*, introduction checks the initializer `vᵢ` at `Aᵢ[vⱼ/xⱼ]` for all earlier fields *j*. Projection assigns `get r kᵢ` the type `Aᵢ[(get r kⱼ)/xⱼ]` over those same fields. Each earlier projection reduces to its initializer. By conversion under the field type, the two types agree. The reduct `vᵢ` therefore checks at the projection’s type. The argument proceeds in the declared dependency order, even if the literal lists its entries by key in a different order.

Here the last field depends on both an earlier function and its argument.

```sigmal
Package : $ { 1 } = &{
    Carrier : $ { 0 };
    item : Carrier;
    Family : Carrier -> $ { 0 };
    payload : Family item;
};
readBack = \ (A : $ { 0 }) (x : A) (P : A -> $ { 0 }) (y : P x) -> P x = {
    d : Package = &{ payload = y; Family = P; item = x; Carrier = A; };
    d.payload
};
readBack
```

With `d` in scope, `d.payload` has type `d.Family d.item`. Unfolding `d` and selecting those fields gives `P x`, the type of `y`. Replacing the stored item with another variable `other : A` would require `P other` for the payload. Having `y : P x` alone would no longer suffice.

A [standalone Agda fixture](../../examples/DependentReductions.agda) checks this reduction and the [capture-avoidance example](kernel.md#worked-judgments) by reflexivity with open arguments. It disables cumulativity and record eta. In a scratch directory containing the fixture, run `agda --no-libraries DependentReductions.agda`. This checks the examples shared by the two calculi. The general Sigmal preservation obligation still applies to every reduction its kernel profile admits.

### Checking a literal before projecting from it

A checked interface may list `payload` first. To check `readBack`, look up the entries by key and check `A`, `x`, `P`, and `y` in the order declared by `Package`. Substituting the first three values into the field type of `payload` gives `P x`. The initializer `y` already refers to the enclosing function parameter. Substituting into `y` would read its variable index in the wrong scope.

When replaying a literal from untrusted input, check every initializer before accepting a projection. With `item = other`, even projecting `Carrier` fails because the payload has the wrong type. Keys also matter when two fields have the same type. If the entries of an `A`-valued pair arrive as `right = other` followed by `left = x`, selecting `left` must return `x`. Returning `other` would pass a check of the result type alone.

The fixture checks the raw context and record declaration, then removes one initializer for each declared key. A missing entry or a nonempty remainder makes the literal invalid. This catches duplicates and extra keys before spending any allowance on initializer conversion. For example, a one-field literal takes one step to unfold a type alias. At allowance zero the check is unfinished. Adding an extra key gives an invalid literal at that same allowance. [Executable literal checker](../../examples/RecordLiteralChecking.agda)

For each field, the proof identifies its initializer in the supplied list and derives its type with the earlier values substituted. Field types and initializers may use any term in the finite function fragment.

The proof transports a typing derivation through any permutation of the resolved entries. [Removing the same entry](../../examples/EntryOrder.agda) from both lists leaves a permutation of the remaining entries. The [branch checker](kernel-inductives.md#checking-an-elimination-by-key) uses this fact too. Each field keeps its initializer and instantiated type. The declaration stays fixed throughout. Exchanging source initializers before name resolution can change which binding they use. [Scope of record initializers](syntax.md#scope-of-record-initializers)

Substitution must also respect a field type’s own binders. With `Carrier = A`, a field declared as `method : \ (T : $ { 0 }) -> Carrier` accepts the initializer `\ (_ : $ { 0 }) -> A = x`. The caller’s `A` stays in scope under `T`. Changing the field’s result type to `T` asks the same initializer to return a value of every small type and fails.

### Relating a projection step to a checked initializer

In `readBack`, the literal lists `payload` first. The type of that field still depends on `Family` and `item`. The [Agda proof](../../examples/RecordComputation.agda) connects three facts about this lookup.

| Judgment | Result for `payload` |
| --- | --- |
| One raw projection step | `d.payload` reduces to `y` once `d` stands for the literal. |
| Typing in the caller’s context | The initializer `y` checks at `P x`. |
| Reduction in the projected type | `d.Family d.item` reduces to `P x` in one [parallel step](#how-projection-interacts-with-function-reduction). |

The raw step requires exactly one occurrence of the requested key. The declaration checker rejects a key it has seen before. The layout check removes one initializer per declared field and requires an empty remainder. Together these checks imply that the supplied entries have distinct keys. Permuting the entries changes where the step finds `y`, but it still selects `y`.

To see why the projected type reduces, substitute projections of the literal for the field variables in any expression. One parallel step replaces every such projection with its initializer, including occurrences under binders. In the field type `Family item`, this replaces the two projections with `P` and `x`. The same argument applies to a checked client and its type, giving the [substitution of checked initializers](#checking-projections-before-the-caller-supplies-a-record) in both.

Here the raw step works for any literal annotation. The [joint typing proof](#typing-the-projection-and-its-reduct) below checks the annotation too.

### Typing the projection and its reduct

Suppose `A : U 0` and `x : A`. Let `R` declare three fields in this order. The binder for `Carrier` scopes over both later types.

```text
R = { Carrier : U 0, transform : Carrier → Carrier, item : Carrier }
T = (let S (U 1) R S)
r = (rec T [(item, x), (transform, λ a : A. a), (Carrier, A)])
```

The annotation `T` reduces to `R`. The literal lists its entries in reverse order. A function taking `d : R` can return `d.item` at type `d.Carrier`. Applying it to `r` substitutes the whole literal into both the body and the result type.

```text
(λ d : R. d.item) r  : r.Carrier
             r.item  : r.Carrier
                  x  : r.Carrier
                  x  : A
```

The first step uses β reduction. The second projects the literal. The last line changes the type by conversion because `r.Carrier` reduces to `A`.

The [shared typing rules](../../examples/RawTyping.agda) cover functions, local definitions, finite record types, literals and projections in one judgment. A record type is either empty or a field followed by the rest of the declaration under that field’s binder. The empty record type has level zero. Each extension takes the maximum of the two levels and checks that its key does not occur again. A literal must supply exactly one initializer per declared key and no other entries. Its annotation must live at the declared level and convert to the record type.

The [ordinary projection rules](../../examples/RawProjection.agda) and the [arithmetic proof](kernel-literals.md#when-a-record-field-changes) share a [projection proof](../../examples/RawRecordTransport.agda). It derives the unique position of the requested key from a typing derivation of the projection. It proves that selecting the initializer at that position preserves the projection’s type, even when conversion changed the type of the receiver or the result.

The difficult case is a field that depends on an earlier one. After checking `Carrier`, the literal rules substitute `A` into the rest of the declaration. The projection rules substitute `r.Carrier` instead. The proof keeps the two remaining declarations **convertible** as it descends. At each field, conversion gives the same key, convertible field types and convertible tails under the binder. Substitution preserves conversion of the tails because the earlier projection reduces to its initializer. This works through any number of fields, including `transform` between `Carrier` and `item`.

The same typing rules give a [unique type up to conversion](kernel.md#preservation-under-every-reduction). For a projection, compare two derivations of the receiver’s type. They give convertible record types. If one lookup stops at the first field and the other continues, both must be looking for the first key. The [freshness check](../../examples/RawTyping.agda) rules out finding that key again in the tail. If both continue, they substitute the same projection into convertible tails. When they stop, the selected field types convert. For record types themselves, the level is unique because every field has a unique level and the empty record type always has level zero.

### Inferring the type of a projection

Given a checked receiver `r : T` and a resolved key, [projection inference](../../examples/ProjectionInference.agda) first asks whether `T` [exposes a record declaration](#finding-the-record-type-behind-an-alias). If so, it checks the list of keys before substituting into any field type.

Take the three-field declaration above. Looking for `item`, the checker passes `Carrier` and substitutes `r.Carrier` into both later types. It then passes `transform` and finds `item : r.Carrier`. Looking for `transform` instead gives `r.Carrier → r.Carrier`. The second occurrence still refers to `r` under the function’s parameter. Each lookup visits fewer keys at the next step, even when substitution makes the remaining types larger.

The [checker that compares declarations by key](../../examples/NestedInputs.agda) can also search the declaration in its written order and specialize just the selected type. Each time the search passes a binder, it shifts the receiver into the new scope. On the way back it substitutes the corresponding projection for that binder. For `map : X -> Y`, looking up `p.inner.map` gives `p.inner.X -> p.inner.Y`. The second `p.inner` still refers to the original receiver under the function parameter. The [lookup proof](../../examples/NestedReplay.agda) checks this even when `Y` precedes `X` in the declaration.

If the key is absent, the checker can reject the projection without specializing any field types. A different derivation would have to give the same receiver a [convertible type](kernel.md#preservation-under-every-reduction). The [lookup proof](../../examples/RawRecordTransport.agda) transports its field selection to the declaration just searched. This would put the missing key in that declaration.

If the checker runs out of steps before it exposes the record, even a request for a missing key stays incomplete. For an annotation that takes one `let` step to expose this declaration, zero steps leave both `r.item` and `r.missing` undecided. One step suffices to infer the first type and reject the second projection. Larger allowances preserve either completed result.

### Reducing an initializer

In the [worked example](../../examples/RecordTyping.agda), replace the last entry of `r` with `Carrier = (let C (U 0) A C)`. Call this literal `s`. Reducing the let changes the types used to check both `transform` and `item`, even though they come first in the entry list.

```text
s.item  : s.Carrier
r.item  : s.Carrier
     x  : s.Carrier
```

The [preservation proof](../../examples/RawPreservation.agda) follows the declaration in dependency order. At each key it checks whether the step changed that initializer. If so, the new initializer still has its old type. Substituting it into the remaining declaration gives a convertible sequence of field types. The proof transfers the remaining entries to that sequence, even if the changed initializer occurs several times under binders.

Reducing the receiver from `s` to `r` gives the projection type `r.Carrier`. Conversion recovers the original type `s.Carrier`. The proof also covers steps in the literal annotation and in either part of a record type. When a field type changes, the rest of the declaration checks under the new assumption because the old and new field types convert.

### Exchanging entries in a typed term

The [typing proof](../../examples/TypedExchange.agda) lets a caller exchange resolved entries anywhere in a checked term. The term keeps its original type. For example, move `Carrier` past `transform` in `r` and call the result `r′`.

```text
 r.item : r.Carrier
r′.item : r.Carrier
```

At the literal, each key still selects the same initializer. The proof uses that fact twice. The initializer checks at the same field type, and substituting it into the remaining declaration gives exactly the same tail. At the projection, the new result type `r′.Carrier` converts to `r.Carrier`. The example also exchanges entries in a local initializer and in a lambda’s result annotation, where the entry for `item` refers to the lambda’s argument.

The [shared proof](../../examples/RawPreservation.agda) distinguishes contraction from exchange. Both can occur under binders. An exchange can run in either direction, so counting exchanges as reductions would let a normalizer swap the same two entries forever. The proof decomposes each simultaneous exchange from the [raw conversion criterion](#comparing-literals-in-different-orders) into individual swaps and applies preservation at each one.

The [proof with comparison by key](../../examples/NestedExchange.agda) handles simultaneous exchanges directly. Take the [call to `extract`](#passing-a-record-without-rebuilding-it) with a literal `r` annotated by `S`. Exchange two entries to obtain `r′`. The call `extract r′` still checks at the original type `r.X -> r.Y`. The proof also checks a swap in a local initializer and a swap of `package` and `item` while two entries inside `package` change places.

The local case matters because expanding a definition can copy its initializer. Suppose the body’s type mentions the local twice. After the exchange, both copies can differ from the ones the original comparison used. The [transport proof](../../examples/NestedTransport.agda) follows the original reduction path to a common reduct and [carries the exchanges along that path](#comparing-literals-in-different-orders). The [representation of the reduct](../../examples/DeclarationOrder.agda) changes by the corresponding exchanges. Intermediate terms on a conversion path need no representation of their own.

Only **resolved entries** move. In [source order](syntax.md#scope-of-record-initializers), `&{ A = Nat; x = A; }` binds `A` for `x`. Moving `x` first could change which `A` it sees. Elaboration introduces local definitions in written order. The proof exchanges key and value pairs in the resulting literal and leaves those definitions in place.

### Checking a complete record from raw terms

The [raw checker](../../examples/NestedChecking.agda) validates the context, checks the claimed type and checks the term at that type. Here **raw** means that the caller supplies no typing derivation. Core literals already carry their annotations and resolved keys. The [shared rules](../../examples/RawChecking.agda) also run with [fixed declaration order](../../examples/RecordChecking.agda) so we can compare the two checks.

Take the [three-field record](#typing-the-projection-and-its-reduct) and the call `(λ d : R. d.item) r`. Assume `A : U 0` and `x : A`. The [replay fixture](../../examples/RecordReplay.agda) must establish the type of `r` before it can use the [projection rule](#inferring-the-type-of-a-projection).

| Claim | Steps per comparison or inspection | Result |
| --- | ---: | --- |
| The literal with annotation `R` has type `R` | 0 | Accept |
| The same entries with annotation `T = (let S (U 1) R S)` have type `R` | 1 | Accept |
| The call on the literal annotated with `T` has type `A` | 1 | Incomplete |
| The same call has type `A` | 2 | Accept |
| The same call has type `U 0` | 2 | Reject |

For the last three rows, the call’s inferred type is `r.Carrier`. The [comparison procedure](#comparing-terms-after-reduction) first reduces the `let` in the literal’s annotation and then projects `A`. The checker can now compare that type with either claim.

The checker validates a declaration under one more assumption per field. The tail must have the syntax of a declaration. A literal’s annotation can compute a declaration. For example, the fixture accepts an annotation that applies `λ X : U 0. { item : X }` to `A`. The [head search](../../examples/RecordHeads.agda) first looks for a visible universe, product or record. If the head can still change, it runs the bounded reduction procedure.

The [key checks](../../examples/LiteralInputs.agda) rule out extra entries and require **exactly one** position for each declared key. A second entry for `item` fails even when the first has the right type. Only then does the checker visit initializers in declaration order. It infers each initializer in the surrounding context and substitutes the checked value into the remaining field types. The original literal keeps its entry order. Projecting `item` still requires a well-typed `transform`.

#### From a source literal to a checked call

In the [factory example](matches.md#constructing-a-value-through-an-abstract-interface), the [Rust reader](../../examples/read-identity.rs) resolves the names of `Unary`, `Indexed` and their constructors. It assigns each distinct decoded field key a number within this reading. The [source replay test](../../examples/check-identity-source.sh) pins `F` to 0 and `make` to 1. These numbers have no meaning in another unit.

The [Agda replay](../../examples/RecordSource.agda) checks the family declarations and uses the resulting context to check `Factory`, `api` and `build`. It infers the type of each initializer in written order and emits one local definition for each. The literal carries its original annotation, shifted under those definitions. Each entry pairs its key with a reference to the corresponding local. For `&{ make = Indexed.Mark Unary; F = Indexed Unary; }`, the local for `make` comes first. The checker still uses `F` first when it checks the entries against `Factory Unary`.

The checker accepts the call with an allowance of eight steps per comparison or inspection. With zero steps, the check stays pending. Omitting `make` or projecting an unknown key fails with the larger allowance.

Two changes test the distinction between scope and dependency order.

* Bind `left` to the successor of zero outside a pair. Inside `&{ left = Unary.Zero; right = left; }`, `right` gets zero. Move `right = left` before the inner binding and it gets the outer value, one. The caller passes each pair through an identity function and uses the returned `right` field as its result index.
* Make `F` return `Unary` for every argument and keep `make = Indexed.Mark Unary`. Even if the caller ignores the entire record, the result type of `make` fails to match the new `F`. Keeping that `F` and supplying the identity function on `Unary` as `make` restores a valid record.

#### Checking a record at the call site

In the [inline factory example](matches.md#constructing-a-value-through-an-abstract-interface), the argument to `build Unary` needs the type `Factory Unary`. Inferring a standalone record type first would lose the dependency between `F` and `make`.

The [replay](../../examples/RecordSource.agda) infers the type of the function applied to all arguments on the left. It uses the [ordinary application check](../../examples/RawChecking.agda) to expose a product. Its domain supplies the record annotation. The local definitions for the fields stay **inside the argument**. The next argument, `Unary.Zero`, still refers to the caller’s bindings.

The checker keeps the entire application. An argument with extra fields fails even if the function ignores it. If the head of the function type still needs reduction when the allowance runs out, elaboration returns `unfinished`. The checker has yet to determine the argument type.

Suppose `keep` returns its record argument unchanged. In `(keep &{ x = Unary.Zero; }).x`, the parentheses put the whole call to the left of the [projection](function-expressions.md#projection-and-application). Writing `p = keep &{ x = Unary.Zero; }; p.x` gives the same result. The projection reuses the binding of `p`. If the function returns `Unary` instead, its result has no field `x`.

A call can also occur inside a later initializer. With `Unary` and `Indexed` from the factory example in scope, `mark` receives the earlier field `i`.

```sigmal
mark = \ (p : &{ x : Unary; }) -> Indexed Unary p.x = Indexed.Mark Unary p.x;
take = \ (r : &{ i : Unary; v : Indexed Unary i; }) -> Indexed Unary r.i = r.v;
take &{ i = Unary.Zero; v = mark &{ x = i; }; }
```

The result has type `Indexed Unary Unary.Zero`. Changing the inner initializer to `x = Unary.Next i;` gives `v` the wrong index. The [test](../../examples/check-identity-source.sh) checks both versions.

#### Checking a returned record

In the [factory function](matches.md#returning-a-factory), the result type `Factory A` refers to the parameter `A`. The [replay](../../examples/RecordSource.agda) enters all the parameters in order before it uses that type to check the returned literal. The fields introduce their own local definitions inside the function body. Omitting `make` or giving it the value `Unary.Zero` fails even if the caller never uses the function.

Keep `Unary`, `Indexed` and `Factory` in scope. Instead of naming the function that builds the factory, pass it directly to `use`.

```sigmal
use = \ (m : \ (A : $ { 0 }) -> Factory A) -> (m Unary).F Unary.Zero = (m Unary).make Unary.Zero;
use \ (A : $ { 0 }) -> Factory A = &{ make = Indexed.Mark A; F = Indexed A; }
```

The body of `use` must work for any `m` of the stated type. It can promise a result in `(m Unary).F Unary.Zero`. Only after applying `use` to this particular function can the caller reduce that type to `Indexed Unary Unary.Zero`. In this [test](../../examples/check-identity-source.sh), `make` comes first in the literal. Its type still depends on `F` in the declaration.

The result annotation decides what a function returns when its body is [`&{}`](syntax.md#empty-record-notation). A result type of `&{}` calls for the empty record value. A result type of `$ { 0 }` calls for the empty record type. When the annotation computes to a universe, the replay must expose it before choosing. Running out of steps leaves that choice unfinished.

#### Inferring the public field types

For an [unannotated record](syntax.md#inferring-a-record-values-type), the checker has to express every field type outside the initializer bindings. Consider the step that checks `k = v` in context `Γ`. Suppose `v` has type `A`, and the remaining initializers yield a record type `R` in the extended context `Γ, k : A = v`.

1. Substitute `v` for the local `k` throughout `R`. The result is a type in `Γ`.
2. Place the result under the new public field binder for `k`, shifting references to `Γ` past it. None of those references can now point to the public field by accident.

The [Agda fixture](../../examples/RecordSource.agda) computes `ren suc (tail [ v ])`. Substituting **any** term for the new public field recovers `tail [ v ]` by [`dropRaised`](../../examples/RawDefinitions.agda). A later field type can use the original initializer’s value without referring to the public field.

The checker keeps the initializer lets around the value. If the source supplies an annotation, that annotation determines the public type and the checker verifies all the entries against it.

In the [two-field test](../../examples/record-inference.sigmal), the function still refers to the local `A` inside the literal. Its public type mentions `Unary`. A second test inserts `B = A;` and writes the function type using `B`. Substitution first replaces `B` with `A` and then replaces `A` with `Unary`. The function parameter remains bound throughout.

The same rule applies to a term used as an index. With the [factory example’s declarations](matches.md#constructing-a-value-through-an-abstract-interface) in scope, consider the final expression `&{ i = Unary.Zero; x = Indexed.Mark Unary i; }`. The public type of `x` is `Indexed Unary Unary.Zero`. The replay rejects a claim that the record has the dependent field `x : Indexed Unary i`.

Run the [source checks](kernel.md#reading-the-proof-from-sigmal-source) to replay these cases. The reader accepts record literals in top-level bindings, as the final expression, as arguments in calls, as function bodies and as [field initializers](#checking-a-nested-record-initializer). Parentheses around a literal preserve its expected type. In this fixture, a call with a record literal argument can appear in a function body or a field initializer.

The reader still excludes such calls from type annotations and products. For example, `F (&{} -> &{})` passes a function type, while `F (&{}) -> T` requires checking a literal argument inside a product. Only the first works in this fixture.

When a unit returns or passes a record by name, the reader can rebuild the scopes once with a single binding for each record. Both passes share the [Rust limit on copying aliases](../embedded-backend-tests.md#checking-a-proof-without-a-backend). That limit does not bound substitution in Agda. Agda relies on the reader for name resolution and checks the resulting terms.

This fixture handles whole records after the last family declaration. Bindings before that declaration need explicit types or function headers. After the replay builds the calls and nested literals, the raw checker must be able to infer the type of each local definition. The [surface rules](syntax.md#when-a-later-field-determines-an-earlier-fields-type) also cover initializers that need an expected type to resolve a hole or a numeric literal.

The reader recognizes projections from record bindings, record-typed parameters and earlier record-typed fields. It also recognizes projections from calls whose declared result names a visible record type. To project from a literal in this fixture, bind it first, as in `r = &{ x = &{}; }; r.x`. For example, it can read `(factory Unary).make` through an alias of `factory`. Agda checks the type of the actual receiver. If a function takes two arguments and receives only one, the result is still a function and the projection fails.

A missing key fails during lookup on a literal expanded to locals. For a whole record, Agda checks the projections against the type at each step. If a path through bindings and literal fields [exposes a family](matches.md#following-a-family-through-nested-records), Rust looks up the constructor and supplies the arguments already bound by the receiver. Agda checks the resulting application. This path stops at a function call. If `r = keep box;`, the reader cannot use `r.tools.F.Mark` to select a constructor through the result of `keep`. Likewise, an initializer `F = choose n;` would require the reader to reduce `choose n`. The [computed receiver fixture](matches.md#computing-the-family-before-a-constructor-call) handles such calls only in units without whole records.

#### Checking a nested record initializer

The [nested initializer](../../examples/nested-initializer.sigmal) uses two different orders. The type of `inner` depends on `T`, so the declaration lists `T` first. The value supplies `inner` first.

```sigmal
{{#include ../../examples/nested-initializer.sigmal}}
```

To check `inner`, look up its key in the outer declaration and substitute the supplied `Unary` for `T`. This gives the inner literal the expected type `&{ A : $ { 0 }; f : A -> Unary; }`. The initializer of `f` sees the earlier local definition `A = Unary`, so its result type `A` converts to `Unary`. Writing `A = T` in place of `A = Unary` would fail here. No binding named `T` is in scope at that point.

Remove the annotation on `box` and the checker infers `&{ A : $ { 0 }; f : Unary -> Unary; }` for `box.inner`. The [source checks](../../examples/check-identity-source.sh) replay both versions. Each fails when asked for the other version’s type.

#### Using the type from a later literal

Both initializers below have the same spelling. Their expected types give them different meanings.

```sigmal
r : &{ X : $ { 0 }; i : X; } = &{ i = &{}; X = &{}; };
r.i
```

To check `i`, the [replay](../../examples/RecordSource.agda) needs the value of `X`. It checks the second `&{}` at the declared type of `X`, namely `$ { 0 }`. That selects the empty record type. The first `&{}` must therefore be the sole value of that type. The [source test](../../examples/check-identity-source.sh) checks the exact core term. It binds `i` once, then `X` once, and constructs the record from those two locals.

The same rule applies to projections. In [this unit](../../examples/forward-initializer.sigmal), both record literals supply their fields in reverse declaration order.

```sigmal
{{#include ../../examples/forward-initializer.sigmal}}
```

The declaration brings `info` into scope for the **type** of `x`. To check the **initializer** of `x`, the replay needs `info.T`. It checks the supplied `info` at its declared record type. Inside that literal, the type of `value` comes from the later `T`. Projecting `T` now gives the empty record type. The final expression `packet.x` has that type.

The replay walks the declaration in dependency order. It looks up a supplied value only when a field type refers to it.

- For a field already bound, use its local variable.
- For a later field, read its initializer in the current scope. A literal gets its own expected type from the declaration. For a projection such as `info.T`, the replay reads the whole initializer of `info`, including its other fields.

This lookup determines the expected type. The replay still checks every initializer at its written position. For example, writing `x = info.value` fails during name resolution because no binding named `info` is in scope there.

#### Which references survive a lookup?

Suppose the record binds `U`, then `i`, then `V = U;` and finally `T = V;`. To check `i : T`, the replay follows `T` to `V` and `V` to `U`. It can use `U` because that binding already exists before `i`. The initializer of `i` cannot refer to these later bindings of `V` and `T`.

The replay keeps a slot for each binding in source order. The current field starts out unavailable. When the replay passes a bare reference such as `V = U;`, it copies the slot for the binding that `U` denotes. This also copies any restriction from an outer lookup. Other intervening initializers stay unavailable. Inside a lambda, the parameter gets its own slot and references to outer bindings keep their meaning.

The [Agda proof](../../examples/InitializerScope.agda) distinguishes two cases. If the replay just skips slots, restoring them after a successful lookup recovers the original raw term. A term from the smaller scope also survives inserting those slots and reading it back. With aliases, `U` and `V` can refer to the same slot. Each available slot still holds a single variable. Whenever the earlier lookup of a raw term succeeds, the later lookup succeeds too, and substituting the intervening definitions gives the earlier result. This holds under binders.

A nested literal can carry the result in its type annotation. Give `U`, `V` and `T` the type `$ { 1 }` and supply `U = &{ a : $ { 0 }; };` and `i = &{ a = &{}; };` in the order above. Inside the initializer of `i`, the record annotation refers to `U`. The [test for the exact core term](../../examples/check-identity-source.sh) checks that the emitted definitions still bind `U`, `i`, `V` and `T` in order. A reference used only to compare types [moves no resource](../ownership.md#one-typing-judgment-with-usage-information).

If a needed slot is missing, the lookup gives `unavailable`. Running out of reductions while exposing an expected type gives `unfinished`. The replay tries the argument check below only after `unavailable`.

#### When a later call needs the current field

The initializer of `i` can denote a type or a value. The call in the second field tells us which.

```sigmal
kind = \ (t : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; } = &{ i = &{}; T = kind i; };
r.i
```

Looking up `T` leads back to `i`. The checker already knows the domain of `kind`, so it can check `i` at `$ { 0 }`. That makes `i` the empty record **type**. The call `kind i` reduces to `$ { 0 }`, as required by `i : T`. Remove the annotation on `r` and the initializer of `i` finishes before the call is checked. It gives the empty record **value**, which `kind` cannot take.

A call can constrain `i` even when it appears inside another call. In [this unit](../../examples/nested-argument.sigmal), `pass` plays the same role as [`chooseByte`](syntax.md#when-a-later-field-determines-an-earlier-fields-type).

```sigmal
{{#include ../../examples/nested-argument.sigmal}}
```

The argument of `pass` must have type `&{}`, so `i` is the empty record **value**. Once the replay binds `i`, it can check `pass i` and the second argument of `f`. The call to `f` returns the empty record **type**, so the supplied `i` checks at `T`. An extra field in the second argument would fail even though `f` ignores that argument.

The [source replay](../../examples/RecordSource.agda) searches later initializers in written order. Within a call it visits the function before the argument. It looks for `i` or [one of its local aliases](#when-a-call-uses-an-alias) as a whole argument and uses the first function expression it can reconstruct in the scope just before `i`.

| Later expression | What supplies the domain of `i`? |
| --- | --- |
| `choose U i x` | `choose U` if `U` is already in scope, [aliases an earlier binding](#when-an-alias-refers-back-to-an-earlier-binding) or [names a later `&{}`](#when-an-argument-names-a-later-field). |
| `choose &{} &{} i` | `choose &{} &{}`, after [checking both earlier arguments](#when-an-earlier-argument-is-an-empty-record). |
| `choose i i` | `choose` at the first argument. The second argument must also check. |
| `(pack i).A` | `pack`. The search follows the receiver of the projection. |
| `g i` after `g = pass;` | `pass` if that binding is already in scope before `i`. |
| `f (g i) (pass i)`, where a lambda bound to `g` captures `i` | `pass`. Reconstructing `g` would need `i` itself. |

The [scope proof](../../examples/InitializerScope.agda) explains why the first usable call suffices. If the later initializers check, the value bound to `i` must have the selected domain as its type, up to conversion. The proof follows the search across intervening fields and substitutes away their local definitions. It also covers lookups that have already skipped fields of an outer record.

If the selected expression cannot have a function type in the earlier scope, the replay rejects the call. Running out of reductions on a candidate the replay can reconstruct gives `unfinished` and stops the search, even if a later call could supply a domain.

The replay checks every initializer in written order and then checks the completed record. Two incompatible calls fail in either order. A function that accepts `i` but returns the wrong type for `T` also fails, even when the program ignores `r`. [Source tests](../../examples/check-identity-source.sh)

#### When an earlier argument is an empty record

The [call to `choose`](../../examples/empty-arguments.sigmal) uses `&{}` twice. The first occurrence supplies a type and the second supplies a value.

```sigmal
{{#include ../../examples/empty-arguments.sigmal}}
```

The first parameter expects a type in `$ { 0 }`, so `A` is the empty record type. Now `seed` and `x` both require the empty record value. This determines how to read both the second argument and the initializer of `i`. The replay binds `i` before `T`. The call reduces to the empty record type, so `i` checks at the supplied `T`.

Neither reading of `&{}` contains a free variable. The [scope proof](../../examples/InitializerScope.agda) takes a typing of the later call and substitutes away the skipped definitions. The argument still has the type required by the function in the earlier scope. The empty record type lives in a universe, and the empty record value has a record type. A universe and a record type cannot convert to one another. Whenever the earlier check finishes, only one reading can fit a well-typed call.

The replay still checks each argument against its parameter type. At `$ { 1 }`, the checker reads `&{}` as a type and rejects it because the empty record type lives in `$ { 0 }`. At a function type, the checker reads `&{}` as a value and rejects it because that value cannot serve as a function.

#### When a call uses an alias

An interface can use the same type for both input and output. In [this example](../../examples/field-alias.sigmal), the call to `kindOf` mentions only `Output`. It still tells the checker how to read `Input = &{}`.

```sigmal
{{#include ../../examples/field-alias.sigmal}}
```

The parameter of `kindOf` requires `Output : $ { 0 }`. Since `Output = Input`, the initializer of `Input` must supply a type. The call returns `$ { 0 }`, which is the required `kind` of both fields. Remove the annotation on `api` and `Input` finishes first as an empty record value. The call then fails.

The [replay](../../examples/RecordSource.agda) recognizes a later binding as an alias of the field it is checking only when the initializer is a bare reference to that field or another alias. With `n = i; m = n; T = f m;`, the domain of `f` therefore constrains `i`. An unrelated field between those bindings leaves the chain intact. A projection such as `n = i.value;` can have a different type from `i` and adds no alias.

The [proof](../../examples/InitializerScope.agda) substitutes the checked local definitions into the call, starting with the most recent binding. In `f m`, replacing `m` gives `f n`, then `f i`, and finally `f` applied to the initializer of `i`. The argument must have the domain of `f` up to conversion. The replay keeps each local definition and checks the corresponding field against the declared type. The separate [ownership check](../owned-fields.md#borrowing-in-a-record-initializer) accounts for each use in written order.

#### When an argument names a later field

In [this unit](../../examples/named-argument.sigmal), the call `f U n` determines how to read `i = &{}`. The record binds both `U` and `n` after `i`.

```sigmal
{{#include ../../examples/named-argument.sigmal}}
```

The second argument `n` is an alias of `i`. The first argument `U` has its own initializer, `&{}`. The parameter `A : $ { 0 }` requires `U` to supply the empty record type. Substituting that type for `A` gives `x` the empty record type, so `i` must supply the empty record value. The inferred type of `i` contains no reference to `U`. The emitted bindings stay in the order `i`, `U`, `n`, `T`.

The replay marks references that lead back to `i` or to a separate `&{}` bound after `i`. These marks help only when the name is a whole argument. An [alias of an earlier binding](#when-an-alias-refers-back-to-an-earlier-binding) can also occur inside an argument or name the function itself. It still checks the actual binding of `U` and the original call. Change the declaration to `U : &{};` and `U` supplies a value. The first argument then fails, even if the unit ignores `r`.

The [source tests](../../examples/check-identity-source.sh) check `f &{} U i` with a first parameter whose type needs reduction. With `U = &{};`, a budget of zero gives `unfinished` and a budget of ten suffices to check the unit. With `U = (\ (A : $ { 0 }) -> $ { 0 } = A) &{};`, the replay cannot yet reconstruct `U`. It skips that call at both budgets.

#### When an alias refers back to an earlier binding

In [this unit](../../examples/crossing-argument.sigmal), the call to `f` uses two aliases. The first leads back to a known type. The second identifies the field whose type we need.

```sigmal
{{#include ../../examples/crossing-argument.sigmal}}
```

The replay can read `f V` as `f U` before `i`. Its next parameter has type `U`. Since `n = i`, this tells the replay to read `i = &{}` as the empty record value. The replay then checks the original bindings, including `V = U`, and verifies that `f V n` reduces to `U`. Changing the declaration of `U` to `U : &{};` makes it a value, so the call fails.

The [source tests](../../examples/check-identity-source.sh) check all six orders that keep `U` before `V` and `i` before `n`, with `T` last. They also check `T = V;` in the order shown above. That version gets the type directly through [the ordinary lookup](#which-references-survive-a-lookup). The same lookup handles `n = v; T = f n;` when `f` and `v` are already in scope before `i`. It can use `f v` even though the call never mentions `i`.

If a function parameter `g` has a type that needs reduction, `h = g;` lets the replay use `h i` as the first call in `f (h i) (id i)`. With no reductions left, it reports `unfinished`. It cannot skip ahead to `id i`.

The replay can follow an alias inside a larger expression. If `U` has a field `A` and `V = U;`, it can read `V.A` as `U.A`. It cannot yet expand an intervening `V = U.A;` or `V = g U;`. In a record with independent `V` and `i`, writing `V` first puts the computed type in scope for `i`. This works for both examples. The replay itself never moves a binding.

The search also skips calls inside lambdas and inside the fields of a literal. It can use a lambda as a whole argument when the reader has already resolved its body to a core term. It cannot yet use `f &{ A = &{}; } i` to constrain `i`. Binding that literal to `box` before the record lets it use `f box i`. If no other call supplies a domain, the replay reports `unavailable` and leaves the program undecided. The [general rule](syntax.md#when-several-initializers-share-a-type) propagates constraints across all the affected initializers.

#### Projecting through a computed field type

In [this unit](../../examples/selector-projection.sigmal), the domain of `f` fixes the type of `i`. It also tells us that `X = &{}` supplies a type.

```sigmal
{{#include ../../examples/selector-projection.sigmal}}
```

Outside the literal, `r.i` has type `r.T`. To check `r.i.X`, first reduce `r.T` until it exposes `&{ X : $ { 0 }; }`. The checker can then look up `X`. The expression `r.i.X` has type `$ { 0 }` and evaluates to the empty record type. Replacing `X` with `other` in the final expression fails at that lookup.

The [source replay](../../examples/check-identity-source.sh) gives each inspection and comparison its own reduction allowance. With four steps, both lookups remain undecided. With five, the replay accepts `r.i.X` at `$ { 0 }` and rejects both a claim that it has the empty record type and a request for `r.i.other`. These counts describe the fixture’s reduction order.

The [Agda tests](../../examples/NestedReplay.agda) also leave the typing evidence abstract. They compute the selected type, reject a missing key and compare nested declarations without inspecting how the checker proved the inputs well formed. The evidence is still required.

#### Checking an empty record

The [example with `Small`](syntax.md#empty-record-notation) has no field keys. The reader still emits a record binding for each `&{}`. For a binding with an annotation, the [replay](../../examples/RecordSource.agda) first checks that the annotation is a type. It then [inspects the head](../../examples/NestedHeads.agda) of that type. A universe selects `RecT []`. Any other head selects `rec (RecT []) []`. The selected term must have the annotated type. In particular, `RecT []` fails at `$ { 1 }`. A literal with one field fails against the empty record type, and the empty value fails against a type that requires a field. The replay checks these bindings even when the final expression ignores them.

The [tests](../../examples/check-identity-source.sh) also compute the expected universe by applying an identity function to `$ { 0 }`. With no reduction steps left, the replay reports `unfinished`. It cannot assume the annotation denotes a record. A bare final `&{}` has no annotation and always returns the empty record value in this fixture.

To check `r = &{}; {}`, the replay installs the [profile’s `Unit` declaration](../../examples/ClosedIdentityReplay.agda). The final block returns its constructor. In the same context, `r : &{} = {}; r` fails at the binding, and a unit returning `&{}` fails a claim that its result has type `Unit`.

#### Why a failed check rules out other declarations

Suppose the checker exposes `R` from an annotation `T`, but another derivation checked the literal using `S`. At fixed declaration order, the two declarations have the same key sequence. The [earlier proof](../../examples/LiteralInputs.agda) transfers entry checks one field at a time. With comparison by key, even the *first* fields can differ.

The [inspection proof](../../examples/NestedHeads.agda) obtains `R` by reducing `T` after [expanding local definitions](../../examples/NestedExpansion.agda). Reduction preserves the universe of `T`, and uniqueness fixes the level of the resulting declaration. This step never compares the levels of two independently chosen declarations. For a projection, a derivation through `S` also establishes that the inferred receiver type can reduce to a record. A stable head of another kind rules out that derivation.

The [entry proof](../../examples/NestedInputs.agda) uses the **whole literal**. The two declarations have exactly the same keys. Give the literal type `R` by conversion, project its first field, and recover the initializer at that type by [projection preservation](#reduction-at-the-head-of-a-term). Reducing the projection to the initializer also changes the remaining field types to the ones the checker expects. Repeat in the order of `R`. Thus a missing key or a failed initializer check rules out every derivation, including one that used `S`.

#### When the checker finishes

The [fixed-order example](../../examples/RecordBudget.agda) checks the call above at every allowance of two or more. With either conversion rule, increasing the allowance preserves each completed verdict. A failed comparison rules out every pair of reduction paths by [confluence up to exchange](#comparing-literals-in-different-orders) and the [correspondence between reductions of terms and their representations](#comparing-nested-declarations-by-key). Exhaustion gives no verdict.

The [fixed-order proof](../../examples/FixedOrderNormalization.agda) translates each typing derivation into one for the checker with comparison by key. The [inclusion proof](../../examples/NestedPreservation.agda) needs a checked endpoint for each conversion in the derivation. A change of type supplies the new type’s formation judgment. A literal supplies its checked annotation. The terms and their contractions stay the same. Strong normalization therefore holds for both checkers. The converse for typing fails. The [call with a reordered domain](../../examples/NestedReplay.agda) passes with comparison by key and fails with fixed declaration order.

For each **fixed raw input**, some finite allowance suffices for [fixed declaration order](../../examples/RecordBudget.agda) and for [comparison by key](../../examples/NestedBudget.agda). The [termination proof](record-normalization.md) covers every well-formed type in a valid context, including types obtained by substituting an earlier initializer into a later field type. The checker reduces each comparison operand in its own checked form before comparing field tables. Even on a mismatch, it never needs to reduce a field type under the other declaration’s assumptions. The submitted term itself may be ill typed.

As in the [function proof](kernel.md#when-a-finite-allowance-settles-the-whole-check), each comparison operand has its own allowance. Take the maximum needed along the path the checker follows. A negative answer ends that path. A positive answer supplies the same evidence at every larger allowance, so it selects the same continuation. The [decision procedure](record-normalization.md#deciding-a-raw-claim) uses the resulting allowance to return a derivation or a refutation. The same argument applies to [an import with a dependent record argument](../checked-interfaces.md#importing-a-value-at-a-projected-type), including the final comparison with the caller’s request.

### Why termination on types covers terms too

Suppose `t : T`. Add an unused local binding in a type.

```text
let dummy : T = t in U 0
```

The whole expression has type `U 1`, whatever the finite level of `T`. The [reducer](../../examples/RecordConversion.agda) visits `T` and `t` before it can discard the binding. For example, let `t` project an empty record from a one-field literal. The reducer needs one step for the projection and a second to discard the binding. One step suffices to finish `t` on its own.

The [allowance proof](../../examples/InitializerBudget.agda) extracts a sufficient allowance for `t` from any successful run on the enclosing type. A strategy that discards the binding first could skip `t` entirely. For this reducer, [closing the context](record-normalization.md#closing-the-context) reduces the problem to closed types in `U 1`. Such a type can contain open terms at arbitrarily high finite levels.
