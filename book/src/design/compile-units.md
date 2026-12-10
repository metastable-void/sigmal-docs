# Compile units and imports

A compile unit evaluates to an arbitrary value in any universe. It consists of zero or more local definitions followed by an expression. That expression determines the unit's value. A trailing definition with no final expression yields the unit value. Its definitions are lexically scoped. A [block expression](core/syntax.md#block-expressions) uses the same binding and result rules in a nested scope. Sigmal has no source-language module construct or global namespace.

For example, with `+` bound to natural-number addition, a unit can return an increment function directly.

```sigmal
\ (x : Nat) -> Nat = + x 1
```

If that unit is available as `.inc`, another unit can evaluate `.inc 41` to obtain `42`. A unit whose final expression is `Nat` supplies a type. A unit whose final expression is the following record supplies two fields.

```sigmal
zero = 0;
&{
  start = zero;
  next = .inc;
}
```

A consumer can project `start` and `next` from this value. The binding `zero` is local to the unit. Returning a record is one way of choosing which names to expose. Passing a value between units is separate from exporting a native or WebAssembly symbol across an [ABI](ffi.md).

A unit can return the [universe-generic identity function](core/type-system.md#functions-over-finite-universe-levels) as its final expression.

```sigmal
\ (u : Nat) (A : $ { u }) (x : A) -> A = x
```

If the resolver supplies this unit as `.id`, a second unit can return `&{ id = .id; }`. Given that record as `.api`, a consumer can use `.api.id 0 Nat 3` to obtain `3` and `.api.id 1 ($ { 0 }) Nat` to obtain `Nat`. Both projections select the same function.

## Importing a theorem

Suppose the resolver supplies the [function over a dictionary of facts](core/type-system.md#host-supplied-evidence) as `.fromFacts`. Then `.fromFacts 0 (&{ zero = Refl; })` proves `Eq Nat 0 0`. Replacing the first argument with `1` fails because `Refl` cannot fill the required field of type `Eq Nat 0 1`. An executable host dictionary with only a declaration for that field also leaves the premise outstanding.

A consumer can pass the premise on explicitly. The following unit returns a theorem whose type exposes `p`, even though the imported function receives the evidence inside a record.

```sigmal
\ (n : Nat) (p : Eq Nat 0 n) -> Eq Nat 0 n
= .fromFacts n (&{ zero = p; })
```

## Resolver

A resolver supplies the root for dot-starting projections. Given that root, `.std.core` means projecting `std` and then `core`. A binding such as `core = .std.core;` binds the resulting value by the ordinary binding rule. A dot-starting expression can appear anywhere a value is expected. A bare dot has no value of its own.

The resolver determines how to obtain the units and values represented by the root. One implementation might read files, another might fetch objects from object storage, and another might read rows from a relational database. The language assumes no filesystem, including on the development host. Record keys in an import do not prescribe paths, filenames, or a storage protocol.

Resolution must be deterministic for the same input units, resolver configuration, and target. Resolution supplies values for type checking and compilation. Resolving a name introduces no runtime lookup by that name. Switching between resolvers that supply the same logical unit identities and values preserves the artifact bytes in [reproducible mode](compilation.md#reproducible-builds) when the other build inputs agree.

## Bringing record fields into scope

`&{ ... } = expr;` binds the immediate named fields of a record in the current lexical scope. The three dots are a single wildcard in this binding pattern. The fields come from the static record type of `expr`. The right-hand side is evaluated once.

For example, suppose the resolver supplies `.std.core.prelude` with exactly the fields `Nat` and `Bool`. Then

```sigmal
&{ ... } = .std.core.prelude;
```

desugars to the following bindings, where `preludeValue` stands for a fresh compiler-generated name.

```sigmal
preludeValue = .std.core.prelude;
Nat = preludeValue.Nat;
Bool = preludeValue.Bool;
```

The expansion binds each field through a projection of the same record, including when its type depends on another field. Every key must name a valid identifier, and a duplicate binding in the same scope is an error. For a conflicting or non-identifier key, bind the record and project the field under a name of your choice. The wildcard opens one level. It introduces no recursive imports or implicit prelude.

## Standard library names

The standard library uses resolver-rooted names. `.std.core` provides the pure foundation, including symbol construction such as `TextSym`, on freestanding and hosted targets. The other standard library areas include `.std.low` for machine operations, `.std.alloc` for allocators, `.std.cap` for capability implementations, `.std.abi` for target ABI definitions, and `.std.high` for higher-level utilities. A stable library name does not imply that every target supplies the same devices or OS services.
