# Surface syntax

A compile unit is an expression with local bindings. Names are case-sensitive. A name that starts with a letter may also contain letters, digits, and underscores. Symbolic names such as `+` are identifiers too. Tokens such as `=` and `->` have reserved grammatical roles. There are no reserved alphanumeric keywords.

`+` can be bound to any value. This compile unit evaluates to `3`.

```sigmal
+ = 3;
+
```

When `+` is bound to a function, `+ x y` applies it by ordinary prefix application. Symbolic names have no infix precedence.

## One form for each construct

When several surface forms express the same construct, they must desugar to one form. Type checking and evaluation use that common form. A proposed shorthand must specify its expansion, including which names it binds.

| Surface notation | Expansion or interpretation |
| --- | --- |
| `A -> B` | `\ (_ : A) -> B` with a fresh, unused binder |
| `\ (x : A) (y : B) -> C` | `\ (x : A) -> \ (y : B) -> C` |
| `\ (x : A) (y : B) -> C = e` | `\ (x : A) -> (\ (y : B) -> C) = (\ (y : B) -> C = e)` |
| `f x y` | `(f x) y`, two applications |
| A bare key `k` | `@{ TextSym "k" }` in a symbol-key position |
| `r.k` | `r.@{ TextSym "k" }` |
| `r.a.b` | `(r.a).b`, with each key expanded as above |
| `.a.b` | The same two projections from the resolver-supplied root record |

Parentheses group expressions. `f (g x)` passes the result of `g x` to `f`. In `g f x` the first argument to `g` is `f`. An identifier in a variable position is a lexical reference. Key expansion applies only in key positions.

## Bindings and functions

`=` binds a name and `:` introduces a type annotation. A definition ends with `;`. Two bindings in the same scope must have distinct names, including bindings introduced by desugaring. The final expression gives the value of the unit.

```sigmal
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
identity 0 Nat 3
```

The name `identity` alone denotes a function value. Applying it to a level supplies a `u` that must normalize to a concrete natural number. At level `0`, the call above returns `3`. At level `1`, `identity 1 ($ { 0 }) Nat` returns `Nat`, since `$ { 0 } : $ { 1 }` and `Nat : $ { 0 }`.

An abstraction without a body, such as `\ (x : A) -> B`, denotes a function type. Adding `= body` constructs a function of that type. Application uses whitespace. Literal conversions that require an operation must be explicit.

## Records, inductives, and matching

| Form | Meaning |
| --- | --- |
| `&{ key : T; }` | Record type |
| `&{ key = v; }` | Record value |
| `#{ ... }` | Inductive type or family with the listed constructors |
| `^ x { ... }` | Exhaustive match with a non-dependent result |
| `^ x : Motive { ... }` | Match with an explicit result family |
| `$ { e }` | Universe at natural-number level `e` |
| `@{ e }` | Symbol injection in a key position |

Whitespace between `&` and `{` has no effect on the parse. For example, `& { ... } = r;` and `&{ ... } = r;` are the same wildcard binding. Its expansion to ordinary projections is defined in [Compile units and imports](../compile-units.md).

The final `;` inside a record is optional. Both spellings produce the same field list. The rules for dependent fields and constructor types are in the [type system](type-system.md).

```sigmal
Bool = #{
  True : Bool;
  False : Bool;
};
asNat = \ (b : Bool) -> Nat = ^ b {
  True => 1;
  False => 0;
};
asNat
```

Inside an inductive definition, the shorthand declaration `True;` gives the same nullary constructor as `True : Bool;` in this example. For a constructor with fields, `Some(x : A);` abbreviates `Some : \ (x : A) -> Option A;` in a definition of `Option A`. Indexed constructors can give their result index explicitly, as in `Vec`. A match arm uses `=>` between its pattern and its result. Omitting the motive in a non-dependent match uses the constant family returning the match's result type.

## Comments

`//` starts a line comment. `/*` and `*/` delimit a block comment. Block-comment nesting is implementation-defined. Documentation comments beginning with `///` or `/**` are comments for the purposes of core evaluation.
