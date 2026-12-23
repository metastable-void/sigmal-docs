# Constructors and match expressions

A match selects an arm by the constructor of its scrutinee. For example, `^ b { True => 1; False => 0; }` returns a natural number for either constructor of `Bool`. A match can itself supply a scrutinee, a result family (the *motive*), a function, or an argument.

## Where a match header ends

After `^`, read the scrutinee up to a single `:` or the opening brace of the arms. If there is a `:`, read the motive up to the opening brace. Both expressions are required in their respective positions. Only a bare brace at the current header's delimiter depth opens its arms.

A nested `^` reads its own header and arms first. Once its arms close, the enclosing expression resumes. A following `.key` projects from the completed match. If the enclosing expression is itself a header, the next bare opening brace at that depth starts its arms. The two introducers in `^ ^ x` are separate tokens. The single token `^^` names an ordinary binding. [Symbolic tokens](source-tokens.md#classifying-a-symbolic-run)

Ordinary application resumes on the left. In `^ s { C => g; } x`, the match returns the function to apply to `x`. In `f ^ s { C => g; } x`, the match supplies the first argument of `f`, and `x` supplies the second. To pass the entire application as one argument, write `f (^ s { C => g; } x)`. [Projection and application](function-expressions.md#projection-and-application)

When a header contains a brace form, the parser first consumes the braces of that form. This includes a structural inductive `#{ … }`, a universe, and a computed projection key. In `^ r.@{ k } { … }`, the first pair contains the key expression. In `^ f &@{} { v : Nat; } { … }`, the first two pairs belong to the nominal argument. Once the type body closes, the next bare brace opens the arms. In `^ r.&@ { C => 7; }`, the dot puts `&@` in key position, so the sole brace pair contains the arms. Whitespace between tokens leaves these roles intact. [Nominal type expressions](syntax.md#nominal-type-expressions)

After a dot the parser expects a key. In `^ r.&{ C => 7; }`, the unquoted `&` names the field and the brace opens the arms. In `^ &{ & = b; }.& { C => 7; }`, the first `&` starts an operand, so its brace opens a record. The record has a field named `&`, and the projection selects it. An injected key still consumes its own braces after a dot. Matching on `r.@{ k }` therefore needs another brace pair for the arms. To select the text key `@` immediately before the arms, quote it, as in `` ^ r.`@` { C => 7; } ``. Adding a space between bare `@` and `{` still starts a key injection. [Symbolic identifiers](source-tokens.md#symbolic-identifiers)

To use a bare block in a header, put it or its enclosing application in parentheses. Both `^ f ({ x }) { … }` and `^ (f { x }) { … }` match on the result of applying `f` to the block. In `^ f { x } { … }`, the parser starts reading arms at the first opening brace and encounters `}` where the arm needs `=>`. An arm result is an ordinary expression and may start with a bare block. [Block expressions](syntax.md#block-expressions)

With `Nat` and the two-constructor `Bool` in scope, this unit returns six natural numbers. [Source fixture](../../examples/match-headers.sigmal)

```sigmal
{{#include ../../examples/match-headers.sigmal}}
```

| Field | Expected value | How the expression groups |
| --- | --- | --- |
| `projected` | `42` | The inner match returns a record containing `Bool.False`. Its `.flag` field supplies the outer scrutinee. |
| `chosen` | `5` | The inner match selects `AsNat` as the outer motive. The outer scrutinee is `Bool.False`, whose arm returns `5`. |
| `applied` | `9` | The match returns `identity`. The block after the arms supplies its argument. |
| `sigils` | `7` | The match projects the field named `&` from a record literal. The field holds `Bool.True`. |
| `caret` | `19` | In `^ r.^ { ^ n => n; }`, the first caret opens the match, the second selects a field, and the third names the constructor in the scrutinee’s family. |
| `picked` | `17` | The match in the definition annotation selects `Nat`. The `=` after its arms starts the initializer. |

Changing the selector in the motive from `Bool.True` to `Bool.False` selects `AsBool`. The syntax still parses, but the two numeric arm results then fail to check at `Bool`. [Checking a match result](type-system.md#checking-a-match-result)

The example binds `^` to a function on natural numbers. In `` Choice.^ (`^` 19) ``, the qualified constructor wraps the result of that function. Writing `^ n = r.^; n` as a block body also recovers 19. The `=` after the binder list makes this a constructor binding, and `Choice` has just that constructor. In `^ (r.^) { ^ n => n; }` the brace after the parenthesized scrutinee opens the match arms. [Constructor bindings](syntax.md#destructuring-bindings)

The following two controls distinguish constructor lookup from arm order and nested headers from a single flat header.

- Given `[ = Bool.True;`, the expression `^ [ { False => 42; True => 17; }` returns `17`. Putting the `True` arm first gives the same result. The token `[` refers to the local binding. [Symbolic identifiers](source-tokens.md#symbolic-identifiers)
- In `^ ^ a : ^ m { K => P; } { A => x; } : Q { B => y; }`, the match on `m` supplies the motive for the match on `a`. The outer match takes that second match as its scrutinee and `Q` as its motive. Removing the final arms leaves the outer match incomplete.

### A lambda inside the header of an annotated definition

In the definition of `picked`, the first `=` belongs to the lambda passed to `test`. Its body ends at the bare opening brace of the arms. The enclosing definition still needs the complete match as its type. Once the arms close, the parser returns to that annotation and the second `=` binds `picked`. Changing the lambda body to `Bool.False` selects `Bool` as the type of `picked`, so the initializer `17` fails to check. Removing the arms entirely leaves an incomplete match.

Grouping can change the extent of the lambda body. In a header, use `= ({ x })` to make a bare block its body, then supply the arms. In an arm result, a lambda body can begin directly with a block. The arm ends at its semicolon. [A lambda as an argument](function-expressions.md#a-lambda-as-an-argument)

## Referring to constructors

In an expression, a bare constructor name follows ordinary lexical lookup. A family expression returns its type value. Its constructor list introduces no bindings in the surrounding block. To obtain a constructor value, qualify its key with the family, as in `Vec.Nil` or `Vec.Cons`. A library can return those values in a record, and a caller can bind them under any names.

The parser reads `D.k` with the usual dot rule. When the receiver exposes a checked inductive family, the elaborator selects the constructor with that key from its interface. For an unapplied family this produces `(ctor D k)`. Supply the family's uniform parameters and then the constructor fields by ordinary application. For a receiver already specialized at a prefix of uniform parameters, carry those arguments into the constructor reference. Thus `(Vec Nat).Cons` and `Vec.Cons Nat` produce the same partial application. Once a receiver supplies an index, qualify the family before that index. For example, use `Vec.Nil Nat` to construct the empty vector at index zero. An alias of the same family provides the same constructors. A nominal family supplies its own brand during this expansion. A record receiver still projects a field. An unknown type with no known family interface cannot supply a constructor by name.

In a match arm the constructor key comes from the pattern. Look it up in the family of the scrutinee, with the scrutinee's parameters fixed. A same-named local value has no effect on that lookup. The fields bound by the pattern have scope in that arm. Constructor keys can use the same quoted and computed key syntax as their declarations.

For example, assume `Nat`, `S`, `List`, and `Vec` in scope. This unit returns a one-element vector containing `7`.

```sigmal
Nil = List.Nil Nat;
xs : List Nat = Nil;
empty : Vec Nat 0 = Vec.Nil Nat;
prepend = Vec.Cons Nat;
one = prepend 0 7 empty;
^ empty { Nil => one; }
```

The expression `Nil` binds `xs` to the empty list. The pattern `Nil` matches the empty vector. The partial application `prepend` fixes the element type and still expects the tail length, element, and tail. Replacing `Vec.Nil Nat` in the definition of `empty` with bare `Nil` fails because the lexical value has type `List Nat`. Without the first binding or another lexical import, bare `Nil` in the definition of `xs` is unbound even at that expected type. [Core constructor references](kernel-inductives.md#core-forms)

### Where constructor qualification stops

A producer exports two structural families. Each has a constructor called `Mark`. Calling either constructor takes a type `A` and a value of that type.

```sigmal
Fixed = \ (A : $ { 0 }) (x : A) -> $ { 0 } = #{ Mark; };
Indexed = \ (A : $ { 0 }) (x : A) -> $ { 0 } = #{
    Mark : \ (v : A) -> Indexed A v;
};
&{ Fixed = Fixed; Indexed = Indexed; }
```

The two introductions differ in what they give a match arm. The shorthand in `Fixed` returns `Fixed A x` using both header parameters. Its constructor has no fields. In `Indexed`, the result uses the constructor’s field `v` at the second position, so only `A` is uniform. With the standard `Nat` in scope, the client below imports the producer as `.stamps` and returns 7. [Inferring the parameter prefix](kernel-inductives.md#inferring-the-parameter-prefix)

```sigmal
&{ Fixed; Indexed; } = .stamps;
p : Fixed Nat 7 = (Fixed Nat 7).Mark;
i : Indexed Nat 7 = (Indexed Nat).Mark 7;
^ p { Mark => ^ i { Mark k => k; }; }
```

Qualification uses the producer’s checked parameter and index telescopes. If the receiver exposes `D a₁ … aⱼ` and those arguments fill only uniform parameter slots, `.Mark` expands to `(ctor D Mark) a₁ … aⱼ`. Apply the arguments once, in order, substituting each into the remaining parameter and field types. Here both `(Fixed Nat).Mark` and `(Indexed Nat).Mark` next expect a `Nat`. In `(Indexed Nat 7).Mark`, the receiver has supplied an index. Reject that qualification even though only one constructor can return a value at index 7. Binding `J = Indexed Nat 7;` gives the same rejection for `J.Mark`.

If a consumer flattens both constructor signatures to `(A : U 0) → (z : A) → D A z` under a shared family head `D`, it loses the distinction. Assigning `i` to a variable of type `Fixed Nat 7` must fail the [structural family comparison](kernel-inductives.md#comparing-separately-declared-families). The [qualification fixture](../../examples/ConstructorScope.agda) uses that same flattened signature for both inputs. It checks the qualified calls and the branch types. For a constant motive returning `A`, the kernel expects a branch of type `A` for `Fixed` and `A -> A` for `Indexed`.

### Checking a qualified call from source

This [standalone unit](../../examples/qualified-constructors.sigmal) uses the same two families. It names the partially applied family `Indexed Unary` before calling its constructor.

```sigmal
{{#include ../../examples/qualified-constructors.sigmal}}
```

The [reader](../../examples/read-identity.rs) resolves the receiver in the surrounding scope and looks up `Mark` in that family’s constructor table. It counts the arguments supplied before the dot, including any supplied by an alias. As soon as the [declaration checker](kernel-inductives.md#checking-constructor-types-from-source) infers the family’s uniform prefix, it checks that every receiver fits within it.

| Source | Arguments before the dot | Expansion or error |
| --- | --- | --- |
| `(Fixed Unary z).Mark` | `Unary`, `z` | `Fixed.Mark Unary z` |
| `J.Mark z` | `Unary` | `Indexed.Mark Unary z` |
| `(J z).Mark` | `Unary`, `z` | `z` supplies an index. Reject the qualification at `Mark`. |

In the last row, moving both arguments after `Mark` would turn the index into a field argument and produce a well-typed call. A consumer of that term cannot recover where the dot was. The reader therefore checks the boundary before returning the term, even for a call inside an unused definition.

The [replay test](../../examples/check-identity-source.sh) compares the first two expansions with the ordinary calls byte for byte. Agda independently derives the two parameter counts, applies the qualification rule to the same pair of arguments and checks the returned value at `Indexed Unary Unary.Zero`. The expansion retains the binding of `J`, so changing its result universe to `$ { 1 }` still fails when the checker reaches the alias.

The fixture follows family names, partially applied families and [projections from known records](#selecting-a-family-from-a-record) through chains of aliases. An argument keeps the bindings it had at the definition of the alias. The [Rust tests](../../examples/read-identity.rs) use `J` through a second alias inside a function whose argument shadows `Unary`.

### Computing the family before a constructor call

A function can return a family with some of its parameters already fixed. In this [unit](../../examples/computed-receiver.sigmal), `choose n` returns `Indexed Unary` for every `n`.

```sigmal
{{#include ../../examples/computed-receiver.sigmal}}
```

Check `choose n` in the scope of `put` before reducing it. The result exposes `Indexed` with one uniform parameter, `Unary`. The elaborator expands `(choose n).Mark n` to `Indexed.Mark Unary n`. The argument after `Mark` supplies the stored field. The unit returns a value of type `Indexed Unary Unary.Zero`.

Two small changes fail for different reasons.

- In `(choose Unary).Mark n`, the argument to `choose` is a type. The function expects a value of type `Unary`, even though it ignores that value.
- In `(choose n n).Mark`, the receiver reduces to `Indexed Unary n`. The second `n` has already filled the index.

The [Rust reader](../../examples/replay-identity.rs) keeps the checked call `choose n` in an ordinary local binding around the expanded constructor reference. This lets Agda check the argument independently. The [replay test](../../examples/check-identity-source.sh) replaces `n` with `Unary` in that binding alone. Agda rejects the reading even though the constructor application still checks.

Checking the two terms separately can miss a wrong choice of family. For example, change `choose` to return the constant function `\ (_ : Unary) -> $ { 0 } = Unary` and leave the expansion of `Mark` untouched. Both terms still check.

For this example, Agda also compares the retained call with `Indexed Unary` at type `Unary -> $ { 0 }` in the scope of `put`. It checks that the expansion applies `Mark` to `Unary`. The comparison succeeds for the original function and fails for the replacement. For arbitrary inputs the replay relies on Rust to reduce the receiver, look up the constructor key and emit the corresponding application.

The fixture needs a checked family at the head of the reduced receiver. A call through an unknown function or a lambda that still expects an argument does not expose one.

### Selecting a family from a record

In `api.indexed.Mark`, resolve each dot from left to right. The type of `api` tells the checker how to project `indexed`. The **value** of `api.indexed` tells it which family supplies `Mark`. Binding `F = api.indexed;` under a fresh name and writing `F.Mark` gives the same constructor. An expected result type cannot choose the family.

This [unit](../../examples/projected-constructors.sigmal) stores two families with the same type, `Unary -> $ { 0 }`. Both have a constructor named `Mark`. The lowercase field names leave the outer names `Fixed` and `Indexed` visible in both initializers.

```sigmal
{{#include ../../examples/projected-constructors.sigmal}}
```

| Call | Receiver after projection | Expansion |
| --- | --- | --- |
| `(api.fixed api.z).Mark` | `Fixed Unary Unary.Zero` | `Fixed.Mark Unary api.z` |
| `api.indexed.Mark api.z` | `Indexed Unary` | `Indexed.Mark Unary api.z` |

Exchange the two family values in the record. Both fields still check at their original types. Even if we change the annotation on `p` to `Indexed Unary api.z`, the call `(api.fixed api.z).Mark` fails because `api.z` would supply an index. Remove the binding of `p` and the last call produces a value of `Fixed Unary Unary.Zero`. A consumer expecting `Indexed Unary Unary.Zero` must reject it.

The [proof reader](../../examples/read-identity.rs) uses the [local definitions for the initializers](syntax.md#scope-of-record-initializers). It infers each type in written order and keeps every binding, including unused ones. A projection refers to the corresponding binding. This expansion works for nonempty, unannotated literals bound at the top level and used only through named projections. When a caller passes the whole record, the checker uses its [inferred or declared type](syntax.md#inferring-a-record-values-type).

The [replay script](../../examples/check-identity-source.sh) compares the output byte for byte with the reading of the same program written with explicit local definitions. It then builds a record from the three emitted initializers, stores `z` first and replaces references to the three locals in the rest of the term with projections. [Agda’s record checker](../../examples/RecordReplay.agda) checks this same body twice in each context. The constructor references stay fixed throughout this test.

| What the checker knows about `api` | At `Indexed Unary api.z` | At `api.indexed api.z` |
| --- | --- | --- |
| Original record | Accept | Accept |
| Same record type, family values exchanged | Accept | Reject |
| Parameter with only the record type | Accept | Reject |

In the second row, the projection exposes the other family. In the third, the projection stays stuck.

### Following a family through nested records

In this [example](../../examples/nested-factory.sigmal), `box` stores the whole `kit` record. Which `A` supplies the argument to `Indexed` when the checker reaches `Mark`?

```sigmal
{{#include ../../examples/nested-factory.sigmal}}
```

The initializer `F = Indexed A;` refers to the field immediately before it. Outside the literal, the reader can name that field as `kit.A`. It follows `box.tools` to `kit` and reads the two constructor calls as follows.

| Source | Constructor application |
| --- | --- |
| `box.tools.A.Zero` | `Unary.Zero` |
| `box.tools.F.Mark z` | `Indexed.Mark kit.A z` |

A local binding named `A` at the call site cannot change either expansion. The [reader](../../examples/read-identity.rs) tracks the binding of `kit` and the key of its field. It keeps `box.tools.F z` in the annotation on `v`. [Agda](kernel-records.md#inferring-the-public-field-types) checks that the constructor application has that projected type.

The path changes if `kit` is itself a field. Replace the definitions of `kit` and `box` with this binding.

```sigmal
box = &{ T = Unary; kit = &{ A = T; F = Indexed A; }; tools = kit; };
```

Now `box.tools.F.Mark z` expands to `Indexed.Mark box.kit.A z`. Changing the initializer to `F = Indexed T` makes the argument `box.T`. The [reader tests](../../examples/read-identity.rs) check both paths, including the alias `tools = kit`.

The [test](../../examples/check-identity-source.sh) adds a second field `G = Other A;` where `Other` also has a constructor named `Mark`. Exchanging the initializers of `F` and `G` changes the result type to `Other Unary Unary.Zero`. Changing only the call to `box.tools.G.Mark z` leaves the original annotation on `v` and fails even if the unit never uses `v`.

### Constructing a value through an abstract interface

A caller can pass a family `F` together with an operation `make` that constructs a value of `F x` for each `x`. The type of the second field refers to the first. This [complete unit](../../examples/record-factory.sigmal) passes both fields together.

```sigmal
{{#include ../../examples/record-factory.sigmal}}
```

Inside `build`, the checker knows only that `p : Factory A`. Projecting `make` replaces the field variable `F` in its type with `p.F`. Applying the result to `x` gives exactly `p.F x`. At the call site, `api.F` reduces to `Indexed Unary`, so the call has type `Indexed Unary Unary.Zero`.

The [source replay](kernel-records.md#from-a-source-literal-to-a-checked-call) accepts either order of the two initializers. It rejects the result at `Indexed Unary (Unary.Next Unary.Zero)`. It also rejects a version of `build` that returns `Indexed.Mark A x`. That happens to work for `api`, but the signature lets a caller supply a different family.

The same reasoning applies one level deeper. For `b : &{ inner : Factory Unary; }` and `x : Unary`, the replay accepts `b.inner.make x` at `b.inner.F x`. It rejects `b.inner.F.Mark x` even when the only call passes a box containing `api`.

Remove `: Factory Unary` from the binding of `api`. The call `api.make Unary.Zero` still checks. The inferred type of `make` now returns `Indexed Unary x` for an argument `x`. The record type makes no promise that this is the family stored in `F`, so `build Unary api Unary.Zero` fails at the record argument.

The same literal works [directly in the call](../../examples/inline-factory.sigmal). Once the checker sees `build Unary`, it knows that the next argument must have type `Factory Unary`. This gives `make` its dependency on `F`, just as the annotation on `api` did.

```sigmal
build Unary &{ F = Indexed Unary; make = Indexed.Mark Unary; } Unary.Zero
```

[Checking a record at the call site](kernel-records.md#checking-a-record-at-the-call-site) also covers a call inside a field initializer.

Replacing `p.make x` with `p.F.Mark x` fails inside `build`, even if every call supplies that literal. The body has to work for every `p : Factory A`. The [projection proof](../../examples/ProjectionIdentity.agda) shows why. If the receiver cannot reduce to a record literal, every reduct of `p.F` is still a projection. It cannot expose a declared family with its arguments. A client that needs to inspect the result also needs an elimination operation or a visible family definition. [What the prelude exposes](../compile-units.md#which-names-a-prelude-version-exports)

### Returning a factory

A function can also build the interface for its caller. Keep the definitions of `Unary`, `Indexed` and `Factory` above and replace the rest of the unit with the following [definitions and call](../../examples/return-factory.sigmal).

```sigmal
{{#include ../../examples/return-factory.sigmal:9:}}
```

The result annotation `Factory A` supplies the expected type of the literal. The checker verifies `make` for an arbitrary `A` before it sees the call with `Unary`. At that call, `api.make Unary.Zero` has type `api.F Unary.Zero`. Since `api.F` reduces to `Indexed Unary`, the result type reduces to `Indexed Unary Unary.Zero`.

The [replay](kernel-records.md#checking-a-returned-record) also checks the same call written as `(factory Unary).make Unary.Zero`. The parentheses put the projection on the result of `factory`.

## Binding constructor fields

In a match arm, write the key alone for a nullary constructor, as in `unit => 7;`. To eliminate a value of standard `Unit`, use a match such as `^ v { unit => 7; }`. The spelling `unit = v;` defines an ordinary name. [Destructuring bindings](syntax.md#destructuring-bindings)

For a constructor with fields, give its binders in field order after the key, separated by whitespace. The count must match the constructor's field telescope. The pattern does not take the family's uniform parameters or the induction hypotheses generated by its recursor.

Group a field binder with a type to check it explicitly, as in `Some (x : Nat) => x;`. The checker compares the annotation with the constructor's specialized field type, including an unnamed binder `Some (_ : Nat) => 0;`. The annotation sees the outer scope and earlier constructor fields, as in a constructor declaration. It cannot refer to its own name or a later field. A bare `Some x` binds the field without an annotation. `Some x : T` is not a field annotation; use parentheses when the annotation belongs to `x`.

```sigmal
first = \ (n : Nat) (xs : Vec Nat (S n)) -> Nat = ^ xs {
    Cons k x tail => x;
};
```

Here `Cons` binds its stored length `k`, its head `x : Nat`, and its tail `tail : Vec Nat k`. Matching its result index `S k` with `S n` refines `k` to `n` in the arm. The `Nil` result index is zero, so that arm is impossible. Omitting the binder for `k` would give the wrong arity. In an equality match, `Refl` takes no pattern arguments because its type and fixed endpoint are family parameters.

Each bound name scopes over that arm's result. The same name may be used in another arm. A name bound twice in one pattern is an error. For a dependent constructor field, substitute the preceding field arguments into its type as the constructor signature requires. The [kernel branch rule](kernel-inductives.md#generating-the-branch-hypotheses) also supplies recursive hypotheses for the fields that have children. An ordinary case analysis can ignore them.

In a field-binder list, each bare `_` occupies one slot and introduces no source name. It can appear several times. A quoted underscore binds an ordinary name, so `` Cons _ `_` _ => `_` `` returns the head. With three unnamed fields, that quoted reference would need an outer binding. A bare `_` in the arm result is a separate hole. Field binders install no lexical defaults. The usage checker treats an unnamed field as it would a field bound to a fresh, unused name under the same contract. [Standalone constructor bindings](syntax.md#destructuring-bindings) · [Cleanup in a consuming match](../owned-fields.md#cleanup-after-destructuring)

A constructor can itself have the quoted name `` `_` ``. In the following unit, the quoted underscore in the arm selects that constructor. The bare underscore leaves its field unnamed.

```sigmal
Nat = .std.core.prelude.Nat;
Choice = #{ `_` (n : Nat); Other; };
read = \ (v : Choice) -> Nat = ^ v { `_` _ => 7; Other => 9; };
read (Choice.`_` 4)
```

The result is `7`. Calling `read Choice.Other` gives `9`. Removing the `Other` arm fails coverage because both constructors are possible for `v`. [Quoted identifiers](source-tokens.md#quoted-identifiers)

A later field can depend on an unnamed one. In this example, the first field of `Pack` supplies the type of `x` and the argument type of `f`.

```sigmal
Packet : $ { 1 } = #@{} {
    Pack : \ (A : $ { 0 }) -> A -> (A -> Nat) -> Packet;
};
read = \ (p : Packet) -> Nat = ^ p { Pack _ x f => f x; };
read (Packet.Pack Nat 7 (\ (n : Nat) -> Nat = n))
```

While checking the branch, keep its stored type as a fresh variable in the typing context. The value `x` has this type and `f` accepts it, so `f x` has type `Nat` and the call returns 7. Returning `x` directly fails because the caller can pack any small type. If a constructor instead stores two types `A` and `B` followed by `x : A` and `f : B -> Nat`, then `Pack _ _ x f => f x` fails too. The two unnamed positions still hold independently chosen types. [Checked dependent examples](../../examples/DependentReductions.agda)

## Matching a field with a second match

Each arm covers exactly one constructor key. Resolve that key in the family of the scrutinee before introducing the arm’s field binders. Two arms in the same match that resolve to the same key are an error, even if their results agree. For example, `Some x` and `` `Some` y `` both select the constructor named `Some`. An injected key that normalizes to that symbol also duplicates it. Reordering the arms cannot resolve the duplicate.

The names after the key bind the constructor’s fields as whitespace-separated tokens. `Some None` binds the name `None` to whatever the field contains. To test which constructor that value has, match on it in the arm body. Patterns cannot be nested or parenthesized. Parentheses still enclose typed binders in constructor declarations and group expressions.

Suppose `Option A` has constructors `None : Option A` and `Some : A -> Option A` once `A` is supplied. This function returns the stored number if both levels contain a value. Each level supplies its own fallback.

```sigmal
read = \ (v : Option (Option Nat)) -> Nat = ^ v {
    None => 0;
    Some inner => ^ inner {
        None => 1;
        Some n => n;
    };
};
```

`read (Option.None (Option Nat))` returns `0`. Wrapping `Option.None Nat` in an outer `Some` returns `1`. Wrapping `7` twice in `Some` returns `7`. Each `^` elaborates to the ordinary `Option` recursor at its own element type. On an outer `Some` with an unknown field, the outer match reduces to the inner match on that field.

Check coverage for each scrutinee in its own context, including any index refinements established by the enclosing arm. Deleting the inner `None` arm leaves `Some` of `None` uncovered, even though the outer match has a `None` arm. For a value of type `Option Empty`, where `Empty` has no constructors, write `None => 0;` and `Some e => ^ e {};`. The inner match checks at the expected type `Nat`. The outer family has no index that could discharge its `Some` arm. [Coverage for indexed matches](type-system.md#coverage-for-indexed-matches)
