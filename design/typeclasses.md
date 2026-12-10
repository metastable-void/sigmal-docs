# Typeclasses

A typeclass is a struct (record type). Its implementation is a value of that type, often called a dictionary. Code that uses an operation obtains it by projecting a field from a particular dictionary. The caller can pass different dictionaries for the same type. The compiler performs no global instance registration, search, or coherence check.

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

The compiler may inline a projection or specialize a known dictionary. Any optimization must preserve the caller's choice of implementation. Any future notation for monadic sequencing must desugar to operations on an explicit dictionary.
