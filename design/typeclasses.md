# Typeclasses

A typeclass is a struct (record type). Its implementation is a value of that type, often called a dictionary. Code that uses an operation obtains it by projecting a field from a particular dictionary. The caller can pass different dictionaries for the same type. The compiler performs no global instance registration, search, or coherence check.

## Addition

A library can bind the ordinary name `+` to a function that takes an `Add` dictionary. Here the operands and the result share a type `A`.

```sigmal
Add = \ (u : Nat) (A : $ { u }) -> $ { u }
      = &{ add : A -> A -> A; };

+ = \ (u : Nat) (A : $ { u }) (ops : Add u A) -> (A -> A -> A)
    = ops.add;
```

Given a natural-number addition dictionary `natAdd : Add 0 Nat`, the call `+ 0 Nat natAdd 2 3` reduces to `natAdd.add 2 3`. Partial application lets a caller choose once and reuse the operation.

```sigmal
addNat = + 0 Nat natAdd;
addNat 2 3
```

A caller can supply another `Add 0 Nat` to select a different implementation for the same operand type. In a scope where the two-argument operation should be called `+`, the caller can bind `+ = natAdd.add;` directly.

## Negation

For types in `$ { 0 }`, a library can describe unary negation with a one-field record.

```sigmal
Neg = \ (A : $ { 0 }) -> $ { 0 } = &{ neg : A -> A; };
```

Given `i32Neg : Neg I32` for the signed 32-bit integer type `I32`, a caller can bind `- = i32Neg.neg;`. In that scope, `-1` applies `i32Neg.neg` to `1`. The parameter type of `i32Neg.neg` makes `1` an `I32` literal.

In a different scope, the caller can give `-` a generic binding and pass the dictionary at the call site.

```sigmal
- = \ (A : $ { 0 }) (ops : Neg A) -> (A -> A) = ops.neg;
- I32 i32Neg 1
```

The call reduces to `i32Neg.neg 1`. With this generic binding, `-1` is a type error because the first argument must be a type. Supplying `I32` fixes the operand type but still leaves the caller free to choose any `Neg I32` dictionary. The checker never infers that choice from the numeral.

Wrapping and saturating negation each have type `I8 -> I8`, so either can supply `Neg I8`. Their addition counterparts can supply `Add 0 I8`. A caller can also bind `-` directly to checked negation, whose type is `I8 -> Result I8 E`, and match on the result. The binding selects the [overflow policy](core/type-system.md#fixed-width-arithmetic).

## Lexical defaults

The declaration `_ (T) = value;` checks `value` against dictionary type `T` using the defaults already in scope. It binds the value once to a fresh internal name. That binding becomes the default for `T` after the declaration and remains visible through the rest of the scope unless shadowed. An inner declaration can therefore use an outer default in its initializer.

An argument written as `_` can request that default. After ordinary inference determines the requested type, lookup selects the nearest enclosing registration of that type visible at the call site. Types match by [definitional equality](core/type-system.md#conversion-and-proofs), so two names for the same structural record type share a key. Two registrations for the same key in one scope are an error. Lookup never chooses an operand type by trying registered dictionaries.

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

Elaboration inserts the dictionary as an ordinary argument. A nested registration therefore cannot change a choice already captured in a function or a partial application. An imported unit can supply dictionary values. Using one as a default in the importing scope requires an explicit registration there.

## Functor

Here `F` maps types in `$ { 0 }` to types in the same universe. The dictionary type lives in `$ { 1 }` because its operation quantifies over those types.

```sigmal
Functor =
  \ (F : $ { 0 } -> $ { 0 }) -> $ { 1 }
  = &{
      map : \ (A : $ { 0 }) (B : $ { 0 })
            -> (A -> B) -> F A -> F B;
    };
```

Given `fun : Functor F`, the expression `fun.map A B f xs` uses the implementation supplied by `fun`. Here `F` is an external parameter shared by the caller and the dictionary. A dictionary can also package a type in a field when the caller needs the implementation to choose that type. The [record typing rules](core/type-system.md) cover both cases.

## Applicative and Monad

```sigmal
Applicative =
  \ (F : $ { 0 } -> $ { 0 }) -> $ { 1 }
  = &{
      pure : \ (A : $ { 0 }) -> A -> F A;
      ap   : \ (A : $ { 0 }) (B : $ { 0 })
             -> F (A -> B) -> F A -> F B;
    };

Monad =
  \ (M : $ { 0 } -> $ { 0 }) -> $ { 1 }
  = &{
      pure : \ (A : $ { 0 }) -> A -> M A;
      bind : \ (A : $ { 0 }) (B : $ { 0 })
             -> M A -> (A -> M B) -> M B;
    };
```

A conversion between interfaces is an ordinary function. For instance, given `m : Monad M`, an implementation of `map` can use `m.bind A B xs (\ (x : A) -> M B = m.pure B (f x))`. The conversion constructs a Functor dictionary containing that implementation. A conversion to Applicative can use `m.pure` directly and implement `ap` by sequencing its two arguments with `m.bind`.

## Laws and optimization

The operations in these examples carry no proofs of laws. Code that needs a law, such as associativity of an operation, must receive evidence for it. A dependent dictionary can include the proof in a field after the operation it mentions.

Signed saturating addition gives a concrete counterexample to associativity. In `I8`, adding 127 and 1 saturates to 127, then adding −1 gives 126. Adding 1 and −1 first gives zero, so the other grouping gives 127. An `Add 0 I8` dictionary alone cannot justify regrouping those additions.

The compiler may inline a projection or specialize a known dictionary. Any optimization must preserve the caller's choice of implementation. Any future notation for monadic sequencing must desugar to operations on an explicit dictionary.
