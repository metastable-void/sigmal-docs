# Type system

Sigmal's pure core is a dependently typed calculus with structural type identity. Types are terms. A well-typed term can appear in a later type, as in a function whose result type depends on its argument.

## Universes

Write a finite universe as `$ { e }`, where `e` is a const-normalizable term of type `Nat`. A universe belongs to the next universe. For example, `$ { 0 } : $ { 1 }`. Two level expressions that normalize to the same natural number specify the same universe. For example, when `+` is bound to natural-number addition, `$ { + 1 1 }` and `$ { 2 }` are definitionally equal. The hierarchy is predicative.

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

### Integer conversions

Conversions between integer types are explicit. A value-preserving conversion uses the ranges of the source and destination types to determine its result type.

| Operation | Result |
| --- | --- |
| Exact widening | If every source value fits the destination, the operation returns the same mathematical integer directly in the destination type. Examples include `Nat` to `Int` and `I8` to `Int`. |
| Checked conversion | If any source value lies outside the destination range, the operation returns `Result D E`, where `D` is the destination type and `E` describes the range error. An input that fits yields `Ok` with the exact value in `D`. Any other input yields `Err`. |

For example, `I8` ranges from −128 through 127 inclusive. Converting either endpoint from `Int` to `I8` yields `Ok`. Converting −129 or 128 yields `Err`. Converting −1 from `Int` to `Nat` or `U8` also yields `Err`. The caller handles these results by [ordinary matching](../errors.md#recoverable-errors).

**Low-bit extraction** is a separate explicit operation. For a positive bit count *k*, it takes the low *k* bits of the input’s 2-adic expansion and returns their unsigned value, the least nonnegative residue modulo 2ᵏ. Extracting eight bits from −1 gives `255 : U8`. Extracting eight bits from 256 gives `0 : U8`.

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

These policies apply after the operands have been checked. The [literal rules](syntax.md#literals) still require the argument to fit before negation can run. Ordinary `Int` negation, addition, subtraction, and multiplication give exact results for all inputs.

## Functions

The dependent function type `\ (x : A) -> B` binds `x` in `B`. If `A : $ { u }` and `B : $ { v }` under that binding, with finite levels `u` and `v` in scope outside the binder, the function type lies in `$ { max u v }`. A function value `\ (x : A) -> B = body` checks when `body` has type `B` under that binding. Applying the function to `a : A` gives the result type obtained by substituting `a` for `x` in `B`.

### Inferring dependent arguments

When checking a call, the checker reduces its type constraints using the same rules as [definitional equality](#conversion-and-proofs). When both sides reduce to the same constructor, the checker compares arguments at injective positions. At such a position, equal constructor values must have equal arguments. If reduction gets stuck on a function of an unknown argument, the checker retains the constraint. It rechecks the constraint once another argument, the expected result type, or a [lexical default](syntax.md#resolving-argument-holes) supplies the missing information. Ordinary inference does not search for inputs that make an arbitrary function produce a given result.

For example, suppose `first` takes `(n : Nat)` followed by `(xs : Vec Nat (S n))`. Given `four : Vec Nat 4`, the call `first _ four` equates the length `S n` with `4`. Since `4` is `S 3` and successor is injective, the call elaborates to `first 3 four`, even with `_ (Nat) = 2;` in scope.

Now suppose `pairs` takes `(n : Nat)` followed by `(xs : Vec Nat (double n))`, and `six : Vec Nat 6`. Let `double` recurse on its input, with `double 0` reducing to `0` and `double (S k)` reducing to `S (S (double k))`. In `pairs _ six`, reduction of `double n` needs to know the constructor of `n`. If nothing else determines `n` and there is no `Nat` default, the checker reports the unresolved argument. Both `pairs 3 six` and `pairs _ six` with `_ (Nat) = 3;` pass because `double 3` reduces to `6`. With `_ (Nat) = 2;` the latter call fails because `double 2` reduces to `4`.

### Functions over finite universe levels

Suppose the universe level of a result type depends on a parameter `u : Nat`. If that level is finite for every `u`, then ω, the least infinite ordinal, bounds it for every `u`. The checker can use ω as the level of the dependent function type. It checks the result type once with `u` bound. A concrete application supplies a const-normalizable `Nat` for that parameter. An ordinary function type such as `Nat -> Nat` still lies in `$ { 0 }`.

For example, consider the type of [`identity`](syntax.md#bindings-and-functions). At a fixed level `u`, the type `\ (A : $ { u }) -> A -> A` lives one level above `u` because it quantifies over types in `$ { u }`. Binding `u` gives the full type `\ (u : Nat) (A : $ { u }) -> A -> A`. Its level is ω. A compile unit may return the function itself, store it in a record, or pass it as an argument before choosing any finite level.

The checker infers ω. Source expressions of the form `$ { e }` still require a finite natural number, so ω cannot serve as the `u` argument to `identity`. Predicativity also applies at ω. Classifying the universe at ω itself requires the higher level ω + 1.

## Records and dependent fields

A record type associates symbol keys with field types. A field type can refer to parameters in scope and to fields declared earlier in the same record type. Declare each field before any field whose type uses it. This rules out cyclic field dependencies.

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

Record type equality compares keys and the types at matching keys, with references to corresponding fields identified. Reordering independent declarations preserves the type when the bindings stay the same. For instance, `empty : A` and `append : A -> A -> A` can appear in either order after a field `A`. Records with entirely independent fields follow the same rule. Two record values of the same type compare structurally by their corresponding fields. These rules specify type checking and equality. A foreign interface that exposes the record directly selects its [target layout](../ffi.md#foreign-record-layout).

A dependent pair (Σ-type) packages a value `a : A` with a value of type `B a`. With `A` and `B` in scope, `&{ first : A; second : B first; }` expresses that pair with named projections. The same relationship can also be expressed with a single inductive constructor taking `a` and then an argument of type `B a`. The two representations support the same pairing operation. Choosing an inductive representation does not make its type definitionally equal to a record type.

## Inductive families and elimination

An inductive family can take parameters and indices. Each constructor has a type ending in an application of the family, and recursive occurrences must be strictly positive. Here `S` is the successor on natural numbers.

```sigmal
Vec =
  \ (A : $ { 0 }) (n : Nat) -> $ { 0 }
  = #{
      Nil  : Vec A 0;
      Cons : \ (k : Nat) -> A -> Vec A k -> Vec A (S k);
    };
```

Matching on a constructor makes its arguments and the corresponding index available to that branch. A dependent match supplies a motive, a type family giving the result type for each possible scrutinee. Each branch must inhabit the motive at its constructor, and the match must be exhaustive. Inductive families compare structurally by constructor keys and corresponding constructor types.

### Coverage for indexed matches

The checker instantiates each constructor at the scrutinee’s family parameters, takes fresh variables for its fields, and compares its result indices with the scrutinee’s indices. It reduces both sides and compares matching constructors at [injective positions](#inferring-dependent-arguments). If a required equality would equate distinct constructors of the same inductive type, that arm may be omitted. The elaborator uses the contradiction to justify the omission during kernel checking. If the comparisons get stuck and none establishes a contradiction, the match must still cover that constructor.

| Scrutinee type | Required arms | Index comparison |
| --- | --- | --- |
| `Vec A 0` | `Nil` | `Cons` would require `S k` to equal `0`. |
| `Vec A (S n)` | `Cons` | `Nil` would require `0` to equal `S n`. In the `Cons` arm, matching `S k` with `S n` refines `k` to `n`. |
| `Vec A (double n)` for an unknown `n` | `Nil` and `Cons` | `double n` can reduce to zero or a successor depending on `n`. |

For `xs : Vec A 0`, the match `^ xs { Nil => 0; }` is exhaustive. The same match on `xs : Vec A (double n)` is rejected because it omits `Cons`. A [lexical default](syntax.md#lexical-defaults) such as `_ (Nat) = 0;` cannot specialize the bound `n` for coverage. The match must handle every value its declared input type permits.

The `first` function above takes `xs : Vec Nat (S n)`. Its single `Cons` arm can return the head, which has type `Nat`.

### Structural recursion and induction

The kernel derives a recursor from each accepted inductive declaration. It takes a motive and one branch per constructor. Applied to a constructor, the recursor reduces to the corresponding branch with the constructor’s arguments and the recursive results for its children. Structurally recursive definitions elaborate to applications of this recursor. A proof by induction uses the same rule with the claim to be proved as its motive.

For `Vec A`, write `P n v` for the desired result type at `v : Vec A n`. The `Nil` branch supplies a result of type `P 0 Nil`. The `Cons` branch receives `k`, the element `a`, the tail `xs : Vec A k`, and the recursive result of type `P k xs`. From these it must produce a result of type `P (S k) (Cons k a xs)`.

A constructor can also store a family of children in a record. In [`Free Op A`](../effects.md#the-free-construction), the field `k : X -> Free Op A` places the recursive occurrence in the result of the continuation. For a motive `P` on programs, the branch for `Step f` gets a function of type `\ (x : f.X) -> P (f.k x)`. Applying it selects the recursive result for that child. Calling the interpreter on the original `Step f` again would require a recursive result for the parent, so the checker rejects that call. Strict positivity also rules out a constructor field of type `Bad -> Nat` in a declaration of `Bad`.

## Conversion and proofs

Definitional equality uses reduction and structural comparison. Applying a lambda substitutes its argument into the body. Projecting a field of a record literal selects its value. Matching a known constructor selects its branch. At const-required positions the checker compares normalized values.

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

A host may supply a proof term. The core checker checks it against the claimed type by the same rules it uses for a proof from a Sigmal compile unit. For example, `Refl` checks at `Eq Nat 0 0`. The checker rejects it at `Eq Nat 0 1` because `0` and `1` are distinct normal forms.

A theorem that relies on an unproved claim must take the claim as an explicit parameter, either directly or as a field of a record parameter. This requirement follows the evidence through projections, function calls, and imports. The proof interface admits no user-declared axioms. A host declaration such as `p : Eq Nat 0 1` can state a premise. To discharge it, the caller must supply evidence the kernel can check, including any proof dependencies.

For example, a compile unit can return this function over a dictionary of facts, using the `Eq` family above.

```sigmal
\ (n : Nat) (facts : &{ zero : Eq Nat 0 n; }) -> Eq Nat 0 n
= facts.zero
```

The kernel can check the whole function as a closed term. Its type says exactly what the caller must provide to obtain the equality. If another unit imports the function, it can supply a checked record or bind a premise of its own. [Using the imported proof](../compile-units.md#importing-a-theorem)

## Symbols and static keys

`Sym : $ { 0 }` is the type of symbols used in quoted names and as structural keys for fields, constructors, and import path segments. An implementation may choose a symbol representation. Construction and equality must be deterministic for fixed inputs and implementation. Symbols require no global registry.

In `r.@{ e }`, the checker normalizes `e : Sym` and uses the resulting symbol to select a field of `r`. A named projection such as `r.level` uses this same rule with `.std.core.TextSym "level"` as its key expression. Ordinary dependent functions and fields can refer to bound terms, as in `Vec A n` or `d.A`. Universe levels and injected keys have the additional compile-time normalization requirement described in the [pure core](index.md).
