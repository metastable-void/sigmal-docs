# Type system

Sigmal's pure core is a dependently typed calculus with structural type identity. Types are terms. A well-typed term can appear in a later type, as in a function whose result type depends on its argument.

## Universes

Write a finite universe as `$ { e }`, where `e` is a const-normalizable term of type `Nat`. A universe belongs to the next universe. For example, `$ { 0 } : $ { 1 }`. Two level expressions that normalize to the same natural number specify the same universe. For example, when `+` is bound to natural-number addition, `$ { + 1 1 }` and `$ { 2 }` are definitionally equal. The hierarchy is predicative. Under a static parameter, the checker may retain the pure level computation until substitution. A concrete finite level requires a natural-number normal form.

### Crossing finite universe levels

Finite universes are exact. A term whose type is `$ { i }` checks at an expected universe `$ { j }` by conversion when the two levels normalize to the same natural number. A strict inequality `i < j` does not supply a conversion. This rule applies to arguments, result annotations, fields, and lexical default lookup.

To use a small type at a higher finite level, explicitly construct its **lift**. For finite levels `i < j` and `A : $ { i }`, the lifted type lives in `$ { j }`. It has an introduction map from `A` and an elimination map back to `A`. Unwrapping a just-wrapped value computes to the original value. A one-constructor family declared in the destination universe can provide these operations in a library. The following names stand for a lift from level zero to level one and its operations.

| Expression | Judgment |
| --- | --- |
| `identity 1 Nat 3` | Rejected. The type argument must live in `$ { 1 }`. |
| `identity 1 ($ { 0 }) Nat` | Accepted. The type argument `$ { 0 }` itself lives in `$ { 1 }`. |
| `identity 1 (Lift01 Nat) (up01 Nat 3)` | Accepted with result type `Lift01 Nat`. |
| `down01 Nat (up01 Nat 3)` | Reduces to `3 : Nat`. |

Here `identity` is the [universe-generic function](syntax.md#bindings-and-functions). The lift makes a higher-level carrier available explicitly. Its name and the names of its maps are ordinary library bindings.

## Natural and signed integers

`Nat` is the type of nonnegative integers. `Int` is its signed counterpart and contains every mathematical integer. Both types live in `$ { 0 }` and have unbounded range. In particular, addition and multiplication on `Int` give exact integer results at every target word size.

Their binary expansions describe which 2-adic integers belong to each type. Read the least significant bit on the right. A `Nat` has all zeros sufficiently far to the left. An `Int` has either all zeros there (zero or positive) or all ones (negative). For every positive bit count *k*, the rightmost *k* bits of an integer *x* encode the least nonnegative residue of *x* modulo 2ᵏ. For −1 that residue is 2ᵏ − 1, so every bit is one. [Keith Conrad, *The p-adic Expansion of Rational Numbers*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf#page=1)

| Integer | Binary expansion |
| --- | --- |
| 1 | `...0000000001` |
| 0 | `...0000000000` |
| −1 | `...1111111111` |
| −2 | `...1111111110` |

The ellipsis is mathematical notation for sign extension. An expansion such as `...01010101` whose high bits alternate forever lies outside both types. Every `Int` has a finite description, for example a natural number *n* or the negative integer −(*n* + 1). A checker can therefore compute with integers using finite data. The bit model leaves the storage layout to the implementation.

### Exact rational values

The exact rational type `Rat` represents ratios of an integer numerator to a positive natural denominator. A [decimal literal](source-literals.md#exact-decimals-and-floating-point-rounding) elaborated at `Rat` uses the pair in lowest terms. For example, `0.50` and `5e-1` give the same closed value with numerator 1 and denominator 2. A unit returning this value preserves the fraction across imports. Rounding to a machine format occurs when the caller explicitly requests that conversion or when the literal itself is checked at a floating-point type.

### Integer conversions

Conversions between integer types are explicit. A value-preserving conversion uses the ranges of the source and destination types to determine its result type.

| Operation | Result |
| --- | --- |
| Exact widening | If every source value fits the destination, the operation returns the same mathematical integer directly in the destination type. Examples include `Nat` to `Int` and `I8` to `Int`. |
| Checked conversion | If any source value lies outside the destination range, the operation returns `Result D E`, where `D` is the destination type and `E` describes the range error. An input that fits yields `Ok` with the exact value in `D`. Any other input yields `Err`. |

For example, `I8` ranges from −128 through 127 inclusive. Converting either endpoint from `Int` to `I8` yields `Ok`. Converting −129 or 128 yields `Err`. Converting −1 from `Int` to `Nat` or `U8` also yields `Err`. The caller handles these results by [ordinary matching](../errors.md#recoverable-errors).

### Extracting a chosen number of bits

For a positive width *k*, extracting the low *k* bits of `x : Int` returns a `Fin (2ᵏ)`. Each value of `Fin M` represents one of the *M* positions starting at zero. Here that number is the least nonnegative residue of *x* modulo 2ᵏ. If `Positive k` supplies evidence that `k` is positive and `pow2` computes the power of two, the generic operation has the following type. Both names stand for ordinary library bindings. [The `Fin` family and vector lookup](../collections.md#indexing-a-vector-with-a-bounded-natural)

```sigmal
\ (k : Nat) -> Positive k -> Int -> Fin (pow2 k)
```

A caller that passes through an unknown width gets a result at that same width. The type `Fin (pow2 k)` may still contain `k`. Converting the result to a byte with the eight-bit adapter requires the bound to convert to 256 or an explicit transport along a proof of equality.

At five bits, −1 gives the value 31 in `Fin 32`. At eight bits, −1 and 255 give the same value in `Fin 256`. With `toU8 : Fin 256 -> U8` and `eightPositive : Positive 8` in scope, this function returns `255 : U8` for either input and `0 : U8` for 256.

```sigmal
\ (x : Int) -> U8 = toU8 (lowBits 8 eightPositive x)
```

Removing `toU8` leaves a `Fin 256` where the annotation requires `U8`. Extraction can discard high bits. The adapter preserves every value it receives.

The checker can compute the residue from the finite [signed literal payload](kernel-literals.md#replaying-a-payload). Set *M* = 2ᵏ and divide the natural payload *n* as *n* = *qM* + *r*, with 0 ≤ *r* < *M*. The nonnegative tag denotes *n* and gives *r*. The negative tag denotes −(*n* + 1) and gives *M* − 1 − *r*. That value is in range and satisfies −(*n* + 1) = −(*q* + 1)*M* + (*M* − 1 − *r*). For example, the five-bit residues of −32 and −33 are 0 and 31. No step depends on the target word size. [Checked residue and quotient equations](../../examples/SignedResidues.agda)

### Fixed-width arithmetic

For signed and unsigned fixed-width integers, the library provides checked, wrapping, and saturating addition, subtraction, multiplication, and negation. Each operation takes operands of one integer type `T`. Its contract is defined by the exact mathematical result *r*, the width *w* of `T` in bits, and the range of `T`.

- **Checked** arithmetic returns `Result T E`. An in-range result yields `Ok` carrying *r*. A result below the minimum or above the maximum yields `Err` carrying an overflow error.
- **Wrapping** arithmetic returns the unique value of `T` congruent to *r* modulo 2ʷ. For a signed type this interprets the low *w* bits in two’s complement.
- **Saturating** arithmetic returns *r* when it fits, the minimum of `T` when *r* falls below it, and the maximum when *r* exceeds it.

| Operation on already-typed operands | Checked | Wrapping | Saturating |
| --- | --- | --- | --- |
| Negate −128 in `I8` | `Err` | −128 | 127 |
| Add 1 to 255 in `U8` | `Err` | 0 | 255 |
| Subtract 1 from 0 in `U8` | `Err` | 255 | 0 |
| Multiply −65 by 2 in `I8` | `Err` | 126 | −128 |
| Add 1 to 126 in `I8` | `Ok 127` | 127 | 127 |

These policies apply after the operands have been checked. The [literal rules](source-literals.md) still require the argument to fit before negation can run. Ordinary `Int` negation, addition, subtraction, and multiplication give exact results for all inputs.

### Widening, narrowing, and saturating in one call

This compile unit returns a function that widens its first operand exactly and checks whether the second fits in a signed byte. The result record retains the widened operand even when the conversion fails.

```sigmal
&{ ... } = .integerInputs;
Sum = Result I8 RangeError;
\ (left : I8) (right : Int) -> &{ original : Int; sum : Sum; } =
    &{
        original = widen left;
        sum = ^ (narrow right) {
            Ok(b) => Result.Ok I8 RangeError (saturating.add left b);
            Err(e) => Result.Err I8 RangeError e;
        };
    }
```

Here `.integerInputs` supplies `I8`, `Int`, `Result`, a range error type `RangeError`, `widen : I8 -> Int`, `narrow : Int -> Result I8 RangeError`, and a [dictionary](../typeclasses.md#addition) whose `add : I8 -> I8 -> I8` saturates. The resolver chooses these fixture names.

| `left : I8` | `right : Int` | `original : Int` | `sum` |
| ---: | ---: | ---: | --- |
| 120 | 20 | 120 | `Ok 127` |
| −120 | −20 | −120 | `Ok` carrying −128 |
| −1 | 128 | −1 | The range error from `narrow` |
| 1 | −129 | 1 | The range error from `narrow` |

The exact sum of −1 and 128 is 127, but the third call still fails. The `Ok` arm needs both operands at `I8` before it can call the selected addition.

The [checked integer model](../../examples/IntegerConversions.agda) represents each signed byte by a sign constructor and a magnitude index from 0 through 127. The negative constructor with index `n` denotes −(`n` + 1). It proves that narrowing a widened byte returns that byte and that widening any successfully narrowed integer recovers the original integer. Every integer below −128 or above 127 fails to narrow, however far it lies past the endpoint. The failure propagates for any supplied addition function. An independent Rust run exercised all 65,536 pairs of signed bytes and the two out-of-range inputs −129 and 128 with every possible left operand.

## Functions

The dependent function type `\ (x : A) -> B` binds `x` in `B`. If `A : $ { u }` and `B : $ { v }` under that binding, with finite levels `u` and `v` in scope outside the binder, the function type lies in `$ { max u v }`. A function value `\ (x : A) -> B = body` checks when `body` has type `B` under that binding. Applying the function to `a : A` gives the result type obtained by substituting `a` for `x` in `B`.

### Inferring dependent arguments

When checking a call, the checker reduces its type constraints using the same rules as [definitional equality](#conversion-and-proofs). When both sides reduce to the same constructor, the checker compares arguments at injective positions. At such a position, equal constructor values must have equal arguments. If reduction gets stuck on a function of an unknown argument, the checker retains the constraint. It rechecks the constraint once another argument, the expected result type, or a [lexical default](lexical-defaults.md#resolving-argument-holes) supplies the missing information. Ordinary inference does not search for inputs that make an arbitrary function produce a given result.

For example, suppose `first` takes `(n : Nat)` followed by `(xs : Vec Nat (S n))`. Given `four : Vec Nat 4`, the call `first _ four` equates the length `S n` with `4`. Since `4` is `S 3` and successor is injective, the call elaborates to `first 3 four`, even with `_ (Nat) = 2;` in scope.

Now suppose `pairs` takes `(n : Nat)` followed by `(xs : Vec Nat (double n))`, and `six : Vec Nat 6`. Let `double` recurse on its input, with `double 0` reducing to `0` and `double (S k)` reducing to `S (S (double k))`. In `pairs _ six`, reduction of `double n` needs to know the constructor of `n`. If nothing else determines `n` and there is no `Nat` default, the checker reports the unresolved argument. Both `pairs 3 six` and `pairs _ six` with `_ (Nat) = 3;` pass because `double 3` reduces to `6`. With `_ (Nat) = 2;` the latter call fails because `double 2` reduces to `4`.

### Functions over finite universe levels

Suppose the universe level of a result type depends on a parameter `u : Nat`. If that level is finite for every `u`, then ω, the least infinite ordinal, bounds it for every `u`. For a product ranging over all finite levels as in `identity` below, the checker assigns level ω and checks the result type once with `u` bound. A concrete application supplies a const-normalizable `Nat` for that parameter. An ordinary function type such as `Nat -> Nat` still lies in `$ { 0 }`.

For example, consider the type of [`identity`](syntax.md#bindings-and-functions). At a fixed level `u`, the type `\ (A : $ { u }) -> A -> A` lives one level above `u` because it quantifies over types in `$ { u }`. Binding `u` gives the full type `\ (u : Nat) (A : $ { u }) -> A -> A`. Its level is ω. A compile unit may return the function itself, store it in a record, or pass it as an argument before choosing any finite level.

The first profile has no source spelling for ω or its successors. The checker infers these levels for types that require them. Source expressions of the form `$ { e }` still require a finite natural number, so ω cannot serve as the `u` argument to `identity`. Predicativity also applies at ω. Classifying the universe at ω itself requires the higher level ω + 1.

### Storing a universe-generic function

Let `G` stand for the full type of the universe-generic identity above. The checker assigns `G` level ω. In a product whose domain and codomain levels are already determined independently of its binder, take their maximum. The same maximum rule applies to a record with a fixed finite list of independently determined field levels. For comparison, every finite level is below ω, and ω is below its successor.

| Type being classified | Level | Reason |
| --- | --- | --- |
| `&{ id : G; count : Nat; }` | ω | Its field types live at ω and zero. |
| `R -> Nat`, where `R` is that record type | ω | The domain type lives at ω and the result type at zero. |
| The universe classifying `G` | ω + 1 | The universe at ω itself has the successor level. |
| `Nat -> $ { 0 }` | 1 | The result type is a fixed universe, independent of the argument. |

Given `api : R`, the field `api.id` still has type `G`. Applying it at finite levels zero and one does not change the type of the stored field between calls. No entry in the table requires a source spelling for the universe at ω.

#### Checking a symbolic product level

The level of a product over `Nat` can depend on a function supplied by the caller. For example, if `f : Nat -> Nat`, the product `(n : Nat) -> $ { f n }` has codomain level `S (f n)` at each `n`. Here `S` is the successor of the level, since the codomain is a universe itself. Knowing that each result is finite gives the bound ω. It does not establish that the product lives at ω.

Write `supNat(n. L)` in checker notation for the least upper bound of the finite levels `L` over `n : Nat`. Form it only after checking the body level as finite with `n` bound. The domain type `Nat` lives at zero, so its level adds nothing to this supremum. The product in the example has level `supNat(n. S (f n))`. The binder scopes over the body level. An interface may carry the checked expression and its free parameters, including `f`.

| Body level after ordinary normalization under the binder | Result for `supNat(n. L)` |
| --- | --- |
| A finite level `k` independent of `n` | `k`. The domain `Nat` is inhabited. The result can still mention outer parameters. |
| `n`, or a fixed finite number of successors of `n` | ω. These levels exceed every fixed finite bound for some `n`. |
| A finite level such as `S (f n)` with `f` still a variable | Keep the symbolic supremum. A finite sample of inputs cannot decide whether its range is bounded. |

Substitute into a symbolic level as into a dependent type, avoiding capture. Reduce again after substitution. To compare two remaining `supNat` forms, use corresponding fresh binders and compare the finite body levels by conversion. Pointwise agreement asserted by a program dictionary adds no equation. An unresolved level may travel through an import or an ordinary type judgment. At a use requiring a particular level, its expression must reduce to or convert to the required one. An unproved match cannot authorize the use.

A closed symbolic level can also remain unresolved. For example, define `slowZero 0 = 0` and `slowZero (S k) = slowZero k` by natural-number recursion. Every numeral gives zero, but the recursor stays neutral at a bound `n`. The profile rules above leave `supNat(n. S (slowZero n))` symbolic. A use requiring level 1 fails this conversion even though a pointwise induction proves the mathematical bound. Every such finite-valued supremum is at most ω. That inequality alone authorizes no exact-level conversion.

The [checked bound example](../../examples/UniverseBounds.agda) proves `slowZero n = 0` by induction. It uses this equality to establish that 1 bounds every `S (slowZero n)`, and instantiates the bound at zero to show that 1 is least. Replacing the induction with reflexivity at an arbitrary `n` fails. The induction establishes a mathematical fact a program can use explicitly. It adds no step to the checker’s conversion procedure.

For fixed product or record levels, use the ordinary maximum, including `max(k, S k) = S k` for finite `k`. Thus the body level for universe-generic identity is `S n` and its outer product has level ω. The universe **at** ω has level ω + 1. Successor on the outside of a supremum cannot in general move inside it. The successor of `supNat(n. n)` is ω + 1, while `supNat(n. S n)` is ω. Neither internal level is a `Nat` that can be passed to `$ { … }`. The `supNat` rule concerns a natural-number binder and pointwise finite levels. It makes no assumption about inhabitants of another binder type.

A product with domain level ω and a pointwise finite codomain level has level ω, even when that finite level depends on the argument. The domain already supplies the maximum. For example, this rule types the [projection function on a record carrying its own level](kernel-records.md#a-universe-level-stored-in-a-record).

Any model of this rule must interpret the product over all finite levels as a type in the universe at ω. Taking only the union of types already assigned finite levels would omit that product. This is a closure requirement on a model of Sigmal. The finite-level checking rule still requires an explicit lift when the levels differ.

#### A symbolic bound over a finite enumeration

Let `D` be a checked inductive type with a finite, nonempty set of constructors, no indices, and no stored constructor fields. Its uniform parameters, if any, are fixed. For a product over `x : D` whose codomain has pointwise finite level `L`, retain the bound `sup(D; x. L)` in the checker. This is the same binding operation written `supNat` for a natural-number domain. The product's level is the maximum of the domain level and this bound. The bound over a finite enumeration is itself finite, but it may have no numeral normal form in the checker. An unresolved `supNat` need not be finite and cannot qualify as a pointwise finite body on that basis alone.

If `L` reduces to a level independent of `x`, the bound reduces to that level because `D` is inhabited. Otherwise keep the binder. Compare two such bounds by conversion of their domains and of their bodies under corresponding fresh binders. Substitution for an outer parameter can enable further reduction. The checker does not supply constructor values to a neutral variable to calculate every branch. A source program can still perform an explicit exhaustive match.

For example, take `choose Bool.True = 0` and `choose Bool.False = 3`. Let `T` stand for `(b : Bool) -> $ { choose b }`. These judgments answer different questions about a value `g : T`.

| Expression | Judgment |
| --- | --- |
| `T` | Its level is `sup(Bool; b. S (choose b))`. Checking `T` against `$ { 4 }` by conversion fails while the bound is neutral. |
| `g Bool.True` | Its type reduces to `$ { 0 }`. |
| `g Bool.False` | Its type reduces to `$ { 3 }`. Using it where a type in `$ { 0 }` is required fails. |

Application substitutes the supplied constructor into the **codomain**. The type of the original function still covers both inputs. The [fixture](../../examples/UniverseBounds.agda) proves by cases that 4 is the least numerical upper bound and checks the two application types. That proof contributes no extra kernel conversion rule. This example assumes `g` at its checked type. Constructing a value by an indexed match still requires a motive at an admitted universe.

#### A level that changes after specialization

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

## Records and dependent fields

The [kernel rules for records](kernel-records.md) define formation, field checking, structural comparison, and projection for concrete keys. A record type associates symbol keys with field types. A field type can refer to parameters in scope and to fields declared earlier in the same record type. Declare each field before any field whose type uses it. This rules out cyclic field dependencies. A record can also [store its own finite universe level](kernel-records.md#a-universe-level-stored-in-a-record) and expose a value at the corresponding type. A type field may depend jointly on [several independent selectors](kernel-records.md#a-level-depending-on-two-stored-fields).

```sigmal
HasDefault = &{
  A : $ { 0 };
  default : A;
};

natDefault : HasDefault = &{
  A = Nat;
  default = 0;
};
natDefault.default
```

For any `d : HasDefault`, the projection `d.default` has type `d.A`. When checking `natDefault`, substituting `Nat` for `A` makes the expected type of `default` concrete. The record type `HasDefault` itself lives in `$ { 1 }` because one of its fields ranges over `$ { 0 }`.

Record type equality requires the same key set and compares the types at matching keys, with references to corresponding fields identified. There is no implicit width subtyping. Reordering independent declarations preserves the type when the bindings stay the same. For instance, `empty : A` and `append : A -> A -> A` can appear in either order after a field `A`. Records with entirely independent fields follow the same rule. Two record literals of the same type compare structurally by their corresponding fields. These rules specify type checking and equality. A foreign interface that exposes the record directly selects its [target layout](../ffi.md#foreign-record-layout).

A dependent pair (Σ-type) packages a value `a : A` with a value of type `B a`. With `A` and `B` in scope, `&{ first : A; second : B first; }` expresses that pair with named projections. The same relationship can also be expressed with a single inductive constructor taking `a` and then an argument of type `B a`. The two representations support the same pairing operation. Choosing an inductive representation does not make its type definitionally equal to a record type.

## Inductive families and elimination

An inductive family can take parameters and indices. Each constructor has a type ending in an application of the family. The first profile checks [strict positivity for direct children, products, and structural record fields](kernel-inductives.md#checking-a-directly-recursive-declaration). Nested recursive occurrences under another family and mutual declaration groups are unsupported. Here `S` is the successor on natural numbers.

```sigmal
Vec =
  \ (A : $ { 0 }) (n : Nat) -> $ { 0 }
  = #{
      Nil  : Vec A 0;
      Cons : \ (k : Nat) -> A -> Vec A k -> Vec A (S k);
    };
```

In `Vec A n`, every constructor result and recursive occurrence passes `A` unchanged. `Nil` returns `Vec A 0`, so `n` is an index. The elaborator [infers the longest uniform prefix](kernel-inductives.md#inferring-the-parameter-prefix) and writes both telescopes into the checked declaration. For `Eq A x y` below, `Refl` returns `Eq A x x`, making `A` and `x` parameters and `y` the index.

Matching on a constructor makes its arguments and the corresponding index available to that branch. A dependent match supplies a motive, a type family giving the result type for each possible scrutinee. Each branch must inhabit the motive at its constructor, and the match must be exhaustive. Inductive families compare structurally by constructor keys and corresponding constructor types under a [correspondence for their recursive binders](kernel-inductives.md#comparing-separately-declared-families).

### A type constructor with a unique identity

A [nominal type expression such as `&@ UserId { value : Nat; }`](syntax.md#nominal-type-expressions) returns a type with an identity and ordinary public field names. A local unique symbol can also serve directly as the key of a data constructor. For example, let two **distinct** logical compile units each contain exactly this source.

```sigmal
brand = @{};
Box = \ (A : $ { 0 }) -> $ { 0 }
    = #{
        @{ brand } : A -> Box A;
    };
Box
```

Each unit returns a type constructor of type `$ { 0 } -> $ { 0 }`. Suppose the resolver supplies the first as `.left` and the second as `.right`. The declarations have different constructor keys because the two `brand` sites belong to different units. Consequently `.left Nat` and `.right Nat` are distinct types even though both wrap a single `Nat`. The following function fails at its body.

```sigmal
\ (x : .left Nat) -> .right Nat = x
```

If `.alias` refers to the same producing unit as `.left`, the analogous function from `.left Nat` to `.alias Nat` checks. Applying `.left` to another element type preserves the constructor site and changes its type argument. An ordinary local alias such as `UserId = Nat;` cannot introduce such a distinction. This encoding uses the existing [structural family comparison](kernel-inductives.md#comparing-separately-declared-families) and the [site identity rule](#identity-of-a-local-symbol). A library can expose ordinary named functions for constructing and inspecting its wrapped values.

### Checking a match result

For `^ x : P { … }`, first obtain the checked family, uniform parameters, and indices of `x`. Check that `P` accepts those indices and the scrutinee at those indices and returns a type. For each constructor, substitute its result indices and its constructed value into `P` to get the branch's expected result type. The match returns `P` applied to the original indices and scrutinee. A nominal brand is already among the fixed family parameters.

For example, assume `Bool` has the two nullary constructors used in the [surface grammar](syntax.md#records-inductives-and-matching).

```sigmal
Pick = \ (b : Bool) -> $ { 0 } = ^ b {
    True => Nat;
    False => Bool;
};
choose = \ (b : Bool) -> Pick b = ^ b : Pick {
    True => 7;
    False => Bool.False;
};
choose Bool.True
```

The first match returns a small type on each branch. The second match supplies `Pick` as its motive. Its `True` arm checks at `Nat` and its `False` arm at `Bool`. The final application reduces to `7 : Nat`. In the `False` arm, replacing `Bool.False` with `7` fails because a numeral cannot inhabit `Bool`. In the header, `Pick b` alone would be the result type at one input. The annotation calls for the family `Pick`.

For a non-dependent match, check the arms against a common result type in the enclosing scope. A known type expected of the match supplies that type, so in a function returning `U8` the arms `True => 0;` and `False => 255;` both check as bytes. When synthesizing a result, constraints from the arms must determine a common type without letting any arm-local variable escape. The [ordinary inference and numeral rules](lexical-defaults.md#numeric-literal-fallback) apply. Supplying an explicit motive expresses a result that varies with the scrutinee.

For a family `Empty` with no constructors, `\ (A : $ { 0 }) (e : Empty) -> A = ^ e {}` checks. The function’s return annotation supplies `A`. With an explicit motive `P : Empty -> $ { 0 }`, `^ e : P {}` has type `P e`. In an initializer with neither an expected type nor a motive, an empty match has no arm from which to infer a result type. Replacing `Empty` by `Unit` in the function fails coverage because `Unit` has a reachable constructor. [Empty elimination](kernel-inductives.md#equality-and-empty-elimination)

An omitted impossible arm still needs justification in checked core. For example, the [vector head derivation](kernel-inductives.md#vectors) uses an internal motive that returns `Unit` at zero and the element type at a successor. Its result agrees with the required source type at the actual scrutinee index. Merely omitting the constructor from the kernel branch map would fail checking.

### Coverage for indexed matches

The checker instantiates each constructor at the scrutinee’s family parameters, takes fresh variables for its fields, and compares its result indices with the scrutinee’s indices. It reduces both sides and compares matching constructors at [injective positions](#inferring-dependent-arguments). If a required equality would equate distinct constructors of the same inductive type, that arm may be omitted. The elaborator uses the contradiction to justify the omission during kernel checking. If the comparisons get stuck and none establishes a contradiction, the match must still cover that constructor.

| Scrutinee type | Required arms | Index comparison |
| --- | --- | --- |
| `Vec A 0` | `Nil` | `Cons` would require `S k` to equal `0`. |
| `Vec A (S n)` | `Cons` | `Nil` would require `0` to equal `S n`. In the `Cons` arm, matching `S k` with `S n` refines `k` to `n`. |
| `Vec A (double n)` for an unknown `n` | `Nil` and `Cons` | `double n` can reduce to zero or a successor depending on `n`. |

For `xs : Vec A 0`, the match `^ xs { Nil => 0; }` is exhaustive. The same match on `xs : Vec A (double n)` is rejected because it omits `Cons`. A [lexical default](lexical-defaults.md#lexical-defaults) such as `_ (Nat) = 0;` cannot specialize the bound `n` for coverage. The match must handle every value its declared input type permits.

A function returning the head of `xs : Vec Nat (S n)` can use a single `Cons` arm. Its head field has type `Nat`. The [kernel derivation](kernel-inductives.md#vectors) gives a motive and both branches for this source match. Returning the tail at the caller's length also needs the injectivity of successor. The [vector tail derivation](kernel-inductives.md#returning-a-tail-at-a-refined-index) constructs that equality and transports the branch result. A [checked search under successors](kernel-inductives.md#finding-a-contradiction-in-natural-number-indices) constructs the contradiction when two natural-number indices first differ several constructors deep.
An explicit arm can eliminate `Eq Nat n (S n)` using [checked induction](kernel-inductives.md#when-a-number-would-equal-its-own-successor). Independent `n` and `m` can satisfy `n = S m`.

#### When one index determines the type of the next

The [`Pick` family](#checking-a-match-result) gives `Nat` at `Bool.True` and `Bool` at `Bool.False`. In `Entry b i`, the type of the second index is `Pick b`. Assume `S` names the successor on `Nat`.

```sigmal
Entry = \ (b : Bool) (i : Pick b) -> $ { 0 } = #{
    Flag : \ (v : Bool) -> Entry Bool.False v;
    Zero : Entry Bool.True 0;
    More : \ (k : Nat) (xs : Vec Nat k) -> Entry Bool.True (S k);
};
readMore = \ (n : Nat) (t : Entry Bool.True (S n)) -> Vec Nat n = ^ t {
    More(k, xs) => xs;
};
```

Check the indices in dependency order. The first index excludes `Flag`. At `Bool.True` both second indices have type `Nat`, and `0` conflicts with `S n`, excluding `Zero`. On `Entry.More n xs` the result is the stored `xs : Vec Nat n`. Equating the Boolean field of `Flag` with the natural number `S n` would itself be ill-typed.

For `Entry Bool.True (double n)`, the first index still excludes `Flag`. Both remaining arms are reachable across calls. At `n = 0` the scrutinee can be `Entry.Zero`. At `n = 1`, `Entry.More 1 xs` fits for any one-element vector `xs`. One unresolved index preserves the coverage information already obtained from the other. [Core derivation](kernel-inductives.md#eliminating-at-two-dependent-indices)

### Structural recursion and induction

The kernel derives a recursor from each accepted inductive declaration. It takes a motive and one branch per constructor. Applied to a constructor, the recursor reduces to the corresponding branch with the constructor’s arguments and the recursive results for its children. Structurally recursive definitions elaborate to applications of this recursor. A proof by induction uses the same rule with the claim to be proved as its motive. The [kernel equations](kernel-inductives.md) give the branch types and reductions for natural numbers, vectors, equality, empty elimination, and continuation children.

[Recursion with a decrease proof](well-founded-recursion.md) applies the same kernel rule to an accessibility witness. For instance, Euclid’s algorithm recurses on a computed remainder by supplying evidence that it is smaller than the current divisor.

For `Vec A`, write `P n v` for the desired result type at `v : Vec A n`. The `Nil` branch supplies a result of type `P 0 Nil`. The `Cons` branch receives `k`, the element `a`, the tail `xs : Vec A k`, and the recursive result of type `P k xs`. From these it must produce a result of type `P (S k) (Cons k a xs)`.

A constructor can also store a family of children in a record. In [`Free Op A`](../effects.md#the-free-construction), the field `k : X -> Free Op A` places the recursive occurrence in the result of the continuation. For a motive `P` on programs, the branch for `Step f` gets a function of type `\ (x : f.X) -> P (f.k x)`. Applying it selects the recursive result for that child. Calling the interpreter on the original `Step f` again would require a recursive result for the parent, so the checker rejects that call. Strict positivity also rules out a constructor field of type `Bad -> Nat` in a declaration of `Bad`.

#### A recursive call in a match arm

A named function can use its own name in a constructor arm to refer to the recursive result for a child. For example, this right fold keeps its element type, accumulator type, combining function, and seed fixed. It recurses on the tail of the vector.

```sigmal
fold = \ (A : $ { 0 }) (B : $ { 0 }) (step : A -> B -> B)
          (seed : B) (n : Nat) (xs : Vec A n) -> B = ^ xs {
    Nil => seed;
    Cons(k, x, tail) => step x (fold A B step seed k tail);
};
```

Check the function's annotated header first. In its defining match, use the type of the scrutinee to obtain the family and its parameters. Abstract the scrutinee and its indices in the result type to form the motive. Here the motive is `λ n xs. B`. In each arm, introduce the constructor fields and the [recursive hypotheses generated for that constructor](kernel-inductives.md#generating-the-branch-hypotheses).

For a call to this definition inside the arm, check its ordinary argument types. Then check that its fixed arguments agree by conversion, its vector argument is the child supplied by a hypothesis, and its index agrees with that child's index. Replace the call with that hypothesis. In the example the two branches become `seed` and `λ k x tail ih. step x ih`. A transparent local alias for `tail` works by the same rule. Changing the call to `fold A B step seed n xs` asks for a result on the original vector. No hypothesis supplies it, so the definition fails. Both calls have ordinary result type `B`; checking the argument types alone would admit a loop.

For a function-valued child, apply the hypothesis to the same selector argument. In the `Free` example the result for `f.k answer` is `resume answer`. A branch can put `λ answer. resume answer` in another function or record and still use the ordinary recursor. A bare reference to the function being defined gives no unrestricted recursive value.

After elaboration, the right-hand side contains only the checked recursor, its arguments, and its branches. Binding the resulting function makes it an ordinary first-class value for the rest of the scope. For a vector with elements `a` and `b` in that order, the generated term reduces to `step a (step b seed)`. No target handler or termination assumption enters this calculation.

#### A recursive call with a changing accumulator

For a left fold, let recursion on the vector return a function that accepts the current accumulator. All arguments before the vector's index stay fixed. With `Vec` and its constructors as above, the following compile unit returns the fold.

```sigmal
foldFrom = \ (A : $ { 0 }) (B : $ { 0 }) (step : B -> A -> B)
             (n : Nat) (xs : Vec A n) -> B -> B = ^ xs {
    Nil => \ (acc : B) -> B = acc;
    Cons(k, x, tail) => \ (acc : B) -> B =
        foldFrom A B step k tail (step acc x);
};
foldFrom
```

Here the motive is `λ n xs. B -> B`, so the hypothesis for `tail` has type `B -> B`. Replace the prefix `foldFrom A B step k tail` with that hypothesis. The remaining application becomes `ih (step acc x)`. The accumulator can change freely within its type. Moving the call back to the parent `xs` still fails the structural check, even inside the lambda. For elements `a` then `b`, applying the result to `seed` reduces to `step (step seed a) b`. The empty vector returns `seed`. [Ordered folds](../collections.md#ordered-folds)

A function result can also take an accumulator whose type changes with its length. The [vector reversal derivation](kernel-inductives.md#an-accumulator-with-a-dependent-type) checks this case with the same recursor.

## Conversion and proofs

Definitional equality uses reduction and structural comparison. Applying a lambda substitutes its argument into the body. Projecting a field of a record literal selects its value. Matching a known constructor selects its branch. At const-required positions the checker compares normalized values.

Kernel conversion compares terms by reduction and structure, including under binders. It has no eta rule for functions or records. For an unknown `f : A -> B`, the expression `\ (x : A) -> B = f x` is a lambda and does not convert to `f` merely by removing its fresh argument. If `f` unfolds to the identity function, reducing under the lambda can still make the two terms alpha-equivalent. For an unknown `d : HasDefault`, the literal `&{ A = d.A; default = d.default; }` likewise does not convert to `d`. Projecting either expression at `default` gives definitionally equal terms.

Program-level equality uses the [comparison dictionary](../typeclasses.md#equality-dictionaries) selected by the caller. Its Boolean result has no role in conversion.

For claims that conversion alone cannot establish, supply a proof. Propositional equality is itself an inductive family. For example, equality at the lowest universe can be written as follows.

```sigmal
Eq =
  \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 }
  = #{
      Refl : Eq A x x;
    };
```

Dependent elimination on equality gives transport. The core does not search for a proof, rewrite by user-supplied laws automatically, or identify functions by extensional reasoning.

### Host-supplied evidence

A host may supply a proof term. The core checker checks it against the claimed type by the same rules it uses for a proof from a Sigmal compile unit. For example, `Eq.Refl Nat 0` checks at `Eq Nat 0 0`. The checker rejects it at `Eq Nat 0 1` because `0` and `1` are distinct normal forms.

A theorem that relies on an unproved claim must take the claim as an explicit parameter, either directly or as a field of a record parameter. This requirement follows the evidence through projections, function calls, and imports. The proof interface admits no user-declared axioms. A host declaration such as `p : Eq Nat 0 1` can state a premise. To discharge it, the caller must supply evidence the kernel can check, including any proof dependencies.

For example, a compile unit can return this function over a dictionary of facts, using the `Eq` family above.

```sigmal
\ (n : Nat) (facts : &{ zero : Eq Nat 0 n; }) -> Eq Nat 0 n
= facts.zero
```

The kernel can check the whole function as a closed term. Its type says exactly what the caller must provide to obtain the equality. If another unit imports the function, it can supply a checked record or bind a premise of its own. [Using the imported proof](../compile-units.md#importing-a-theorem)

## Symbols and static keys

`Sym : $ { 0 }` is the type of symbols used in quoted names and as structural keys for fields, constructors, and import path segments. An implementation may choose a symbol representation. For the four specified constructors, construction and key equality follow the same tag and payload rules in every implementation. Symbols require no global registry.

In `r.@{ e }`, the checker normalizes `e : Sym` and uses the resulting symbol to select a field of `r`. A named projection such as `r.level` uses this same rule with `.std.core.TextSym "level"` as its key expression. A [generic selector](index.md#generic-projection-keys) must justify the requested field in its signature and body. Ordinary dependent functions and fields can refer to bound terms, as in `Vec A n` or `d.A`. Universe levels and injected keys have the additional compile-time normalization requirement described in the [pure core](index.md).

### Text-derived symbol identity

The standard constructor has type `Text -> Sym`. For text values `s` and `t`, `TextSym s` and `TextSym t` are the same compiler key exactly when their decoded Unicode scalar sequences agree element by element. The rule covers field and constructor keys, lexical names, and resolver path segments. All accepted spellings that decode to the same sequence select the same key. Case folding and Unicode normalization would alter this equality and must not be applied.

| Scalars in the first text | Scalars in the second text | Key comparison |
| --- | --- | --- |
| U+0061 | U+0061 | Equal, even from two separately elaborated units. |
| U+00E9 | U+0065 U+0301 | Distinct, although both can display as é. |
| U+0041 | U+0061 | Distinct. |

For `count`, the bare key, the quoted key, and injection of `.std.core.TextSym "count"` all supply the same five scalars. A record type containing two of those spellings as field declarations fails the duplicate-key check. An implementation may intern keys, but a consumer importing a type from another unit must compare the underlying symbol values. A user comparison function can offer different text comparisons without affecting key identity.

An escape changes how a key is written. For example, a producer's field named `` `\u{e9}` `` is available to a consumer as `r.é`. A field named `` `e\u{301}` `` is a second key. `TextSym ""` also has a quoted spelling, an opening backtick immediately followed by its closing backtick. [Empty name in a wildcard binding](../compile-units.md#bringing-record-fields-into-scope)

### Other symbol constructors

The first profile also admits natural-number symbols, finite byte-array symbols, and local unique symbols. The constructor is part of the key's identity. A numeric, byte, or local key is always distinct from a text-derived key, even if a diagnostic prints them alike.

- `.std.core.NatSym` maps a `Nat` to a symbol. Two such symbols are equal exactly when their natural numbers are equal. Leading zeros or a different numeral base do not change the number.
- `.std.core.BytesSym` has type `ByteString -> Sym`. Both the length and every byte in order must agree. A zero byte anywhere in the sequence is significant. This operation accepts an empty byte sequence.
- A local unique symbol compares by the identity of its introduction. A display name, when present, supplies no equality with another local symbol. Generating or importing this identity must respect [pure normalization](index.md#compile-time-normalization).

With the two standard constructors in scope, `NatSym 0x41` and `NatSym 65` yield one key. `BytesSym b"A"` and `BytesSym b"\x41"` yield another. Both are distinct from `TextSym "A"`, and `BytesSym b"\x00A"` differs from all three. Two resolvers receiving the same numeric or byte payload must produce equal keys for the same constructor. No assignment of process-local intern numbers can alter these results.

The expression `r.@{ NatSym 65 }` selects a numeric field directly. A [wildcard binding](../compile-units.md#bringing-record-fields-into-scope) requires keys with identifier spellings. A numeric or byte key has none. Use an explicit projection to bind its value to a source name.

### Identity of a local symbol

A [named `key = @{};` definition](syntax.md#declaring-a-local-unique-symbol) or the [anonymous identity of a nominal type expression](syntax.md#nominal-type-expressions) introduces a site `s`. The core value `(localSym s)` refers to that particular site. A local site belongs to its resolved logical unit. Distinct introduction sites in that unit are distinct even when they have the same source spelling in different scopes. Two different logical units containing identical source introduce different local symbols. Loading the same pinned unit through two aliases or storage backends preserves its sites. An interface returning a symbol retains the producer's site reference as a dependency.

Calculate site identity **after desugaring and normalization**. Use the producing logical unit, the owning declaration and its normalized definition, and the introduction within that declaration. A unit result can itself own a site. During desugaring, keep track of which introduction each reference came from. Generating a symbol during reduction would make its identity depend on how often the checker unfolds a definition.

A named declaration can be anchored by its enclosing declaration and binding slot. Anonymous enclosing expressions also contribute their structural slots. For instance, two blocks passed as different arguments to one application can each declare a type named `T`. The argument positions distinguish their owners.

Keep an owner’s introductions as distinct binders during normalization. Substituting one key into two fields leaves two references to the same binder. Writing two introductions with identical payloads leaves two binders. Replaying the normalized declaration must preserve this correspondence, including when a checker sorts record keys or shares subterms. Exchanging two anonymous introductions in an edit can change which binder a reference denotes.

Bound references also let a site occur in its own declaration without embedding its final identity. References to external opaque declarations retain their checked identities. Changing an unrelated sibling leaves the owner’s normalized definition and site intact. Diagnostic spans, formatter whitespace, comments, a counter across the unit, and raw source revision hashes contribute nothing to a brand. Build and proof replay still check the actual dependency snapshot. A brand alone supplies no ownership grant.

| Operation | Result |
| --- | --- |
| Call a function twice when its body returns the symbol of one local declaration | Both calls return the same key. Inlining or specializing the function preserves that site. |
| Import that returned key and use it to project a field in another unit | The projection selects the producer's field, provided the imported key normalizes to that site. |
| Evaluate two local declarations with identical display names | The keys differ. A display name is not part of the comparison. |
| Re-export a key through two intermediate units | Both paths refer to the original site. Neither intermediate unit creates a new key. |

A value carrying a local symbol may escape its defining scope. Direct projection can use that value as its key. A wildcard cannot invent an identifier spelling for it. On replay, resolve references against the identified producer inputs and preserve the normalized site correspondence. Matching display names alone cannot establish it.
