# Typeclasses

A typeclass is a struct (record type). Its implementation is a value of that type, often called a dictionary. Code that uses an operation obtains it by projecting a field from a particular dictionary. The caller can pass different dictionaries for the same type. The compiler performs no global instance registration, search, or coherence check.

Standard dictionary types have nominal identities. Each defining site below illustrates one such type constructor. Clients of a standard dictionary import that constructor or use an alias. Evaluating `Add u A` repeatedly supplies the same brand at that site. Each implementation is an ordinary record literal checked at the resulting type. A user library can also define a structural dictionary with `&{ … }`. [Standard type identities](compile-units.md#identity-of-standard-structs-and-enums)

## Addition

A library can bind the ordinary name `+` to a function that takes an `Add` dictionary. Here the operands and the result share a type `A`.

```sigmal
Add = \ (u : Nat) (A : $ { u }) -> $ { u }
      = &@{} { add : A -> A -> A; };

+ = \ (u : Nat) (A : $ { u }) (ops : Add u A) -> (A -> A -> A)
    = ops.add;
```

Given a natural-number addition dictionary `natAdd : Add 0 Nat`, the call `+ 0 Nat natAdd 2 3` reduces to `natAdd.add 2 3`. Partial application lets a caller choose once and reuse the operation.

```sigmal
addNat = + 0 Nat natAdd;
addNat 2 3
```

A caller can supply another `Add 0 Nat` to select a different implementation for the same operand type. In a scope where the two-argument operation should be called `+`, the caller can bind `+ = natAdd.add;` directly. The [binary32 example](core/numbers.md#a-pure-addition-dictionary-for-binary32) shows what one such dictionary promises for NaNs and signed zeros.

## Negation

For types in `$ { 0 }`, a library can describe unary negation with a one-field record.

```sigmal
Neg = \ (A : $ { 0 }) -> $ { 0 } = &@{} { neg : A -> A; };
```

Given `i32Neg : Neg I32` for the signed 32-bit integer type `I32`, a caller can bind `- = i32Neg.neg;`. In that scope, `-1` applies `i32Neg.neg` to `1`. The parameter type of `i32Neg.neg` makes `1` an `I32` literal.

In a different scope, the caller can give `-` a generic binding and pass the dictionary at the call site.

```sigmal
- = \ (A : $ { 0 }) (ops : Neg A) -> (A -> A) = ops.neg;
- I32 i32Neg 1
```

The call reduces to `i32Neg.neg 1`. With this generic binding, `-1` is a type error because the first argument must be a type. Supplying `I32` fixes the operand type but still leaves the caller free to choose any `Neg I32` dictionary. The checker never infers that choice from the numeral.

Wrapping and saturating negation each have type `I8 -> I8`, so either can supply `Neg I8`. Their addition counterparts can supply `Add 0 I8`. A caller can also bind `-` directly to checked negation, whose type is `I8 -> Result I8 E`, and match on the result. The binding selects the [overflow policy](core/numbers.md#fixed-width-arithmetic).

## Lexical defaults

A dictionary is one application of the [lexical default rule](core/lexical-defaults.md#lexical-defaults). For example, `_ (Neg I8) = wrappingNeg;` registers a value of type `Neg I8`. An inner registration for `Neg I8` shadows it. Defaults for other types remain in scope.

For the generic `-` above, suppose `x : I8` holds −128 and both negation dictionaries are in scope.

```sigmal
_ (Neg I8) = wrappingNeg;
inner = {
    _ (Neg I8) = saturatingNeg;
    - _ _ x
};
&{ inner = inner; outer = - _ _ x; }
```

In both calls, `x` determines the first argument, `I8`. The call inside the block uses `saturatingNeg` and yields 127. The call in the final record uses `wrappingNeg` and yields −128. Writing `- I8 wrappingNeg x` selects wrapping negation in either scope.

For a call with a numeral, suppose the generic `-` has only `_ (Neg I8) = wrappingNeg;` in scope and the result has no expected type. In `- _ _ 1`, the operand type is still an inference variable. Searching the dictionary registrations to choose `I8` would make the operand type depend on which dictionaries happen to be visible. The numeral falls back to `Nat`, leaving the dictionary hole at `Neg Nat` unresolved. Writing `- I8 _ 1` selects the registered dictionary and gives −1 at `I8`. [Argument holes](core/lexical-defaults.md#resolving-argument-holes)

### Choosing between two additions

This example runs in the reference compiler. Both calls use the same `+` binding and the same two `I8` operands. The inner block changes which [operations](running-compiler.md#selecting-the-operations) fill the dictionary hole.

```sigmal
&{ I8; } = .machine;
&{ Operations; i8; } = .std.low;
Op = Operations I8 I8;
+ = \ (ops : Op) (x : I8) (y : I8) -> I8 = ops.add x y;
_ (Op) = i8.saturating;
&{
    outer = + _ 127 1;
    inner = { _ (Op) = i8.wrapping; + _ 127 1 };
}
```

The result has `outer = 127` and `inner` equal to −128. Writing `+ i8.wrapping 127 1` selects wrapping addition in either scope. Changing the inner registration to `i8.checked` fails because its operations return `Result I8 Overflow` and `Op` requires `I8`. A caller that needs only the [`Add` dictionary](#addition) can construct one with `&{ add = i8.saturating.add; }` at the expected type `Add 0 I8`.

## Functor

Here `F` maps types in `$ { 0 }` to types in the same universe. The dictionary type lives in `$ { 1 }` because its operation quantifies over those types.

```sigmal
Functor =
  \ (F : $ { 0 } -> $ { 0 }) -> $ { 1 }
  = &@{} {
      map : \ (A : $ { 0 }) (B : $ { 0 })
            -> (A -> B) -> F A -> F B;
    };
```

Given `fun : Functor F`, the expression `fun.map A B f xs` uses the implementation supplied by `fun`. Here `F` is an external parameter shared by the caller and the dictionary. A dictionary can also package a type in a field when the caller needs the implementation to choose that type. The [record typing rules](core/type-system.md) cover both cases.

## Applicative and Monad

```sigmal
Applicative =
  \ (F : $ { 0 } -> $ { 0 }) -> $ { 1 }
  = &@{} {
      pure : \ (A : $ { 0 }) -> A -> F A;
      ap   : \ (A : $ { 0 }) (B : $ { 0 })
             -> F (A -> B) -> F A -> F B;
    };

Monad =
  \ (M : $ { 0 } -> $ { 0 }) -> $ { 1 }
  = &@{} {
      pure : \ (A : $ { 0 }) -> A -> M A;
      bind : \ (A : $ { 0 }) (B : $ { 0 })
             -> M A -> (A -> M B) -> M B;
    };
```

A conversion between interfaces is an ordinary function. For instance, given `m : Monad M`, an implementation of `map` can use `m.bind A B xs (\ (x : A) -> M B = m.pure B (f x))`. The conversion constructs a Functor dictionary containing that implementation. A conversion to Applicative can use `m.pure` directly and implement `ap` by sequencing its two arguments with `m.bind`.

## Equality dictionaries

A program can choose any well-typed implementation of its equality operation. For example, a library can use this record for Boolean comparison at level zero.

```sigmal
Compare = \ (A : $ { 0 }) -> $ { 0 } = &@{} {
    equal : A -> A -> Bool;
};
never : Compare Nat = &{
    equal = \ (x : Nat) (y : Nat) -> Bool = Bool.False;
};
never.equal 3 3
```

The call returns `False`. Another dictionary can compare natural numbers exactly, or report whether their parities agree. The caller can select any of them explicitly or via an ordinary lexical default. The field's type requires a total function. A caller relying on a law such as reflexivity must also require evidence for that particular operation. The `never` dictionary satisfies the comparison interface and cannot supply a proof that its comparison returns `True` for every value compared with itself.

The kernel uses [definitional equality](core/type-system.md#conversion-and-proofs) to typecheck the call. Selecting a dictionary cannot change that judgment. For example, parity comparison can return `True` for `1` and `3`, while `Eq.Refl Nat 1` still fails at the inductive identity type `Eq Nat 1 3`. A program can choose an ordinary lexical name such as `Eq` for a comparison interface. The spelling of that binding grants no special checking rule.

### Using a comparison result as evidence

Suppose a record has a `size : Nat` field and a caller supplies a key `k : Sym`. The [generic projection](core/index.md#generic-projection-keys) accepts evidence of `Eq Sym sizeKey k`. A library comparison can provide that evidence when it returns `True`. Its dictionary needs a second field certifying that particular comparison. The following unit assumes the level-zero identity family `Eq` and the usual `Bool` and `Option` families in scope. [Compile unit](../examples/checked-comparison.sigmal)

```sigmal
{{#include ../examples/checked-comparison.sigmal}}
```

The match remembers how it reached its arm. In the `True` arm, `yes` proves that `d.equal x y` returned `True`, so the call to `d.sound` produces the required equality. At the end of the block, reflexivity supplies the equation between the original call and its own result. A caller matching on `recognize Sym d sizeKey k` can pass the proof from `Some(p)` to `readSize r k p`. If the proof is opaque, the elimination inside `readSize` can remain stuck during checking. Its type still checks.

`None` means this dictionary supplied no proof. For example, a comparator can recognize only `sizeKey` compared with itself and return `False` for every other pair. It satisfies `sound` even when it misses two copies of the same other key. Conversely, a comparator that always returns `True` would need to prove that two distinct keys are equal to satisfy `sound`. A caller that needs a negative answer to rule out equality can also require a proof that the comparison returns `True` at every pair `x, x`. Substituting equals then rules out a `False` answer at equal inputs. The [checked example](../examples/ComparisonEvidence.agda) covers both kinds of comparator and the extra law.

### Looking up one of two fields by a supplied key

The [packet reader](core/index.md#selecting-a-field-whose-type-depends-on-the-record) has two selectors. One reads `count : Nat` and the other reads `item : p.A`. A library can accept any `k : Sym` and return evidence that one of these selectors applies, or a proof that neither does. Here is its result type, with `Select` from the reader and an empty inductive type `Empty` in scope.

```sigmal
Lookup = \ (A : $ { 0 }) (k : Sym) -> $ { 1 } = #{
    Found : \ (T : $ { 0 }) -> Select A k T -> Lookup A k;
    Missing : (\ (T : $ { 0 }) -> Select A k T -> Empty) -> Lookup A k;
};
```

Take an explicit `d : Sound Sym` as above. Ask the caller for two more proofs, one that `d.equal countKey countKey` returns `True` and one that `d.equal itemKey itemKey` returns `True`. Evaluate `d.equal k countKey` first. If it returns `False`, evaluate `d.equal k itemKey`. Keep the equation between each Boolean result and its call, as in `recognize`. On a hit, `d.sound` gives an identity between `k` and that field’s key. Eliminating the identity gives a selector at `k`. Return it together with the selected type.

If both comparisons return `False`, suppose a selector at `k` existed. Its `Count` branch sets `k` to `countKey`. The recorded miss then contradicts the first self-comparison proof. The `Item` branch contradicts the second proof in the same way. This gives exactly the function required by `Missing`. The two self-comparisons suffice because those are the only constructors of `Select`.

| Input key | Result on the example packets |
| --- | --- |
| `countKey` on `numbers` | The selector reads `3 : Nat`. |
| `itemKey` on `numbers` or `flag` | The selector reads `17 : Nat` or `Bool.True : Bool`, respectively. |
| `TextSym "A"` | `Missing`. The packet contains its carrier field, but this reader exposes only the count and the item. |
| `NatSym 0` | `Missing`. Neither selector has a numeric key. |

The keys are the distinct text symbols `count` and `item`. An input cannot match both. A caller receiving `Found(T, s)` can read a value of type `T` and return it paired with that type. This package lives in `$ { 1 }`. For an input supplied at runtime, the reader still projects at the two fixed keys in its checked branches.

The [Agda fixture](../examples/PacketLookup.agda) proves that transporting a selector along any key identity preserves the value read. Equality elimination reduces the proof to reflexivity at the original key. Its sample dictionary recognizes equal text keys and returns false for every other pair, even two copies of `NatSym 0`. All four cases in the table compute with that dictionary. A call with an opaque comparison or identity proof can stay neutral during checking.

## Laws and optimization

The operations in these examples carry no proofs of laws. Code that needs a law, such as associativity of an operation, must receive evidence for it. A dependent dictionary can include the proof in a field after the operation it mentions.

Signed saturating addition gives a concrete counterexample to associativity. In `I8`, adding 127 and 1 saturates to 127, then adding −1 gives 126. Adding 1 and −1 first gives zero, so the other grouping gives 127. An `Add 0 I8` dictionary alone cannot justify regrouping those additions.

Two dictionaries of type `Monad Option` can produce different results from the same call. Let both implement `pure A x` as `Option.Some A x`. The first dictionary's `bind A B input k` applies `k` to the payload of `Some` and returns `Option.None B` for `None`. The second dictionary's `bind` always returns `Option.None B`. Both operations have the declared types.

For `m : Monad Option`, evaluate `m.bind Nat Nat (m.pure Nat 3) (m.pure Nat)`. With the first dictionary the result is `Option.Some Nat 3`. With the second it is `Option.None Nat`. Replacing that call with `m.pure Nat 3` would change the second program's result. The left-identity law would justify this rewrite only for an implementation that satisfies it.

The compiler may inline a projection or specialize a known dictionary. Any optimization must preserve the caller's choice of implementation. Any future notation for monadic sequencing must desugar to operations on an explicit dictionary. The [Free sequencing proof](effects.md#sequencing-under-a-stateful-handler) gives the laws for one dictionary and checks the resulting request traces.
