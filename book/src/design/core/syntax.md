# Surface syntax

A compile unit is an expression with local bindings. Names are case-sensitive. Bare alphanumeric identifiers follow the Unicode rule below. Only the single, unquoted `_` has the special uses described below. Symbolic names such as `+` are identifiers too. Unquoted tokens such as `=` and `->` have reserved grammatical roles. There are no reserved alphanumeric keywords.

## Source text and bare names

The lexer preserves the Unicode scalars of names and reads tokens across input boundaries. [Source text and bare names](source-tokens.md#source-text-and-bare-names) · <span id="checking-a-source-delivered-in-pieces"></span>[Checking a source delivered in pieces](source-tokens.md#checking-a-source-delivered-in-pieces)

A run such as `->>` is an ordinary name. Quoting also lets a program use the exact arrow spelling as a name. <span id="symbolic-identifiers"></span>[Symbolic identifiers](source-tokens.md#symbolic-identifiers) · <span id="classifying-a-symbolic-run"></span>[Classifying a symbolic run](source-tokens.md#classifying-a-symbolic-run) · <span id="quoted-identifiers"></span>[Quoted identifiers](source-tokens.md#quoted-identifiers)

## One form for each construct

Sigmal has no macro system. Libraries express abstractions as ordinary values, including functions, types, and proofs. Importing a compile unit supplies its value. Only the language specification defines syntax and binding forms.

When several surface forms express the same construct, they must desugar to one form. Type checking and evaluation use that common form. Each shorthand has a specified expansion, including which names it binds.

| Surface notation | Expansion or interpretation |
| --- | --- |
| `A -> B` | `\ (_ : A) -> B` with a fresh, unused binder |
| `\ (x : A) (y : B) -> C` | `\ (x : A) -> \ (y : B) -> C` |
| `\ (x : A) (y : B) -> C = e` | `(lam x A (Pi y B C) (lam y B C e))`, using the [same annotations](#expanding-a-function-with-several-binders) in both places |
| `\ (x : A) ^ (down = cert) -> B = body` | A lambda calling the checked [accessibility recursor](well-founded-recursion.md#surface-shorthand) at `x` and `cert` |
| `f x y` | `(f x) y`, two applications |
| A bare key `k` | `@{ .std.core.TextSym "k" }` |
| `r.k` or `` r.`k` `` | `r.@{ .std.core.TextSym "k" }` |
| `r.a.b` | `(r.a).b`, with each key expanded as above |
| `.a.b` | The same two projections from the resolver-supplied root record |

Parentheses group expressions. `f (g x)` passes the result of `g x` to `f`. In `g f x` the first argument to `g` is `f`. A bare identifier in an expression refers to its lexical binding.

### Projection and application

At the start of an operand, a dot followed by a key starts from the resolver root. After an operand, consume its following dot projections before looking for another argument. Whitespace and comments on either side of a dot do not change this rule. Parentheses start a new expression and can make a resolver-rooted value the argument of an application.

| Input | Parse |
| --- | --- |
| `f.x`, `f .x`, `f . x` | Project `x` from `f`. |
| `f (.x)` | Apply `f` to field `x` of the resolver root. |
| `f x.y`, `f x .y` | Apply `f` to the projection of `y` from `x`. |
| `(f x).y` | Project `y` from the result of applying `f` to `x`. |
| `.a.b c` | Select `a` then `b` from the root and apply the result to `c`. |

Application associates to the left and binds more tightly than the nondependent function arrow. The arrow associates to the right. Thus `F A -> B -> C` means `(F A) -> (B -> C)`. A trailing dot without a key is a syntax error.

## Literals

The [source literal rules](source-literals.md) specify token boundaries, decoding, and the value a spelling denotes at its expected type.

| Rule | Example |
| --- | --- |
| <span id="numeral-tokens"></span>[Numeral tokens](source-literals.md#numeral-tokens) | `0xff_ff` is one hexadecimal number. |
| <span id="exact-decimals-and-floating-point-rounding"></span>[Exact decimals and rounding](source-literals.md#exact-decimals-and-floating-point-rounding) | `0.1` denotes one tenth before conversion to a floating-point type. |
| <span id="checking-a-whole-number"></span>[Checking a whole number](source-literals.md#checking-a-whole-number) | `0x100` exceeds the range of `U8`. |
| <span id="recognizing-the-expected-carrier"></span>[Recognizing the expected carrier](source-literals.md#recognizing-the-expected-carrier) | A transparent alias of `U8` uses the same range check. |
| <span id="literal-contents"></span>[Text and byte contents](source-literals.md#literal-contents) | `c""` contains one zero byte. |
| <span id="escapes-and-line-endings"></span>[Escapes and line endings](source-literals.md#escapes-and-line-endings) | `b"\xff"` contains the single byte `FF`. |

## Bindings and functions

`=` binds a name and `:` introduces a type annotation. A definition ends with `;`. Two bindings in the same scope must have distinct names, including bindings introduced by desugaring. The final expression gives the value of the unit.

```sigmal
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
identity 0 Nat 3
```

The name `identity` alone denotes a function value. A generic caller can [forward a static level expression](kernel-records.md#forwarding-a-stored-level) and a carrier checked at that level. An application at a particular finite level requires conversion to the specified numeral. At level `0`, the call above returns `3`. At level `1`, `identity 1 ($ { 0 }) Nat` returns `Nat`, since `$ { 0 } : $ { 1 }` and `Nat : $ { 0 }`.

An abstraction without a body, such as `\ (x : A) -> B`, denotes a function type. Adding `= body` constructs a function of that type. Application places the argument after the function. Whitespace can be omitted when the tokens stay the same, as in `-1`. To pass the result of that application to `f`, write `f (-1)`.

### Expanding a function with several binders

In `\ (x : A) (y : B) -> C = e`, resolve `B` with `x` in scope and resolve `C` and `e` with both binders in scope. The outer lambda returns a function of type `(Pi y B C)`. The inner lambda uses those same resolved annotations for its parameter and result. An occurrence of `y` in `C` refers to the parameter of the product in one use and the corresponding parameter of the lambda in the other. Each [local symbol introduction](type-system.md#identity-of-a-local-symbol) in an annotation keeps its origin across both uses.

For instance, suppose `P : A -> $ { 0 }` and `make : \ (z : A) -> P z`. The term `\ (x : A) (y : A) -> P y = make y` checks. If the outer product accidentally refers to `x` in its result while the inner lambda still returns `P y`, the check fails for an opaque `P`. Both variables have type `A`.

This unit uses two nominal record types and returns `7 : Nat`.

```sigmal
copy = \ (A : $ { 0 }) (x : &@{} { value : A; }) -> &@{} { value : A; } =
    &{ value = x.value; };
(copy Nat &{ value = 7; }).value
```

The argument literal checks at the input type. The body constructs a record at the output type. Returning `x` directly would fail because the two written `&@{}` occurrences introduce distinct identities. For the same reason, `copy Nat (copy Nat &{ value = 7; })` fails. Conversely, creating fresh identities when copying the annotations into the outer product would reject the valid definition itself.

For any number of binders, start with the resolved result annotation and body. Work outward one binder at a time. Given the remaining type `T` and term `t`, a binder `(x : A)` produces the type `(Pi x A T)` and term `(lam x A T t)`. The finite-kernel proof checks that this expansion preserves typing for every well-formed sequence of annotations. Substituting for an enclosing variable before or after expansion gives the same core term, including under the new binders. The proof’s nominal example models the resolved input and output types with distinct opaque type families. [Checked expansion](../../examples/FunctionBinders.agda) · [Kernel notation](kernel.md)

### Scope of an inductive self-reference

In `Bool = #{ … };`, the constructor signatures can refer to the family being checked as `Bool`. In `Vec = \ (A : $ { 0 }) (n : Nat) -> $ { 0 } = #{ … };`, they can refer to `Vec` at its declared family type. The same rule applies to a nominal family body. Check the header before introducing the self-reference, then check the constructor signatures under that reference. A later sibling definition is out of scope. Every recursive occurrence must pass [declaration checking](kernel-inductives.md#checking-a-directly-recursive-declaration).

An ordinary definition still takes effect after its initializer. With no outer `x`, `x = x;` fails. In a recursive function body, a self-call must elaborate to a [recursive result supplied to the current arm](type-system.md#a-recursive-call-in-a-match-arm).

### Declaring a local unique symbol

In a block or compile unit, a named definition whose whole initializer is `@{}` introduces a [local symbol site](type-system.md#identity-of-a-local-symbol). Write `key = @{};` or `key : Sym = @{};`. Whitespace, comments, and grouping parentheses do not change this rule. The elaborator binds the name to `(localSym s) : Sym`, where `s` is this declaration's identity. Each reference to the name uses that value.

The braces in `@{ expr }` still require a `Sym` expression whose value is used as a name or key. The empty form can introduce a site in a named definition or in the [identity position of a nominal type expression](#nominal-type-expressions). A standalone `@{}` outside these forms fails elaboration. A block can introduce a site anywhere a block expression is accepted.

For example, this producer returns both a key and a record with a field named by that key.

```sigmal
key = @{};
&{
    token = key;
    data = &{ @{ key } = 17; };
}
```

If the resolver supplies that unit as `.producer`, the following consumer returns `17`.

```sigmal
api = .producer;
api.data.@{ api.token }
```

Declaring another `key = @{};` in the consumer and projecting `api.data.@{ key }` fails. The consumer's new site names no field in the producer's record.

### Underscores in bindings and arguments

An identifier such as `_unused_param` binds an ordinary name. It can be referenced, and binding it twice in the same scope is an error. For any parameter or local name beginning with an underscore, the linter suppresses the unused-binding warning. A quoted underscore (`` `_` ``) also names an ordinary identifier.

In a parameter list, `(_ : A)` accepts an argument of type `A` and introduces no name for it. In a block or compile unit, `_ = (expr);` checks the expression and discards its value. The parentheses are optional. This form introduces no binding or default, so several discards can appear in the same scope. As with any other trailing definition, `{ _ = 1; }` yields the unit value. Discarding a value follows the ordinary ownership rules. Discarding an effect description leaves the described effect unexecuted.

As an argument, bare `_` asks the checker to fill that position. `f x _` requests a second argument. `f x` applies `f` only to `x`.

### Lexical defaults

At a definition boundary, `_ (T) = value;` registers a default of any type `T` in the current scope. For example, with `inc : Nat -> Nat` in scope, `{ _ (Nat) = 3; inc _ }` calls `inc 3`. An explicit argument bypasses that lookup. [Lexical defaults](lexical-defaults.md)

- <span id="resolving-argument-holes"></span>[Resolving argument holes](lexical-defaults.md#resolving-argument-holes) gives the order of inference, lookup, and literal fallback.
- <span id="defaults-under-type-parameters"></span>[Defaults under type parameters](lexical-defaults.md#defaults-under-type-parameters) and <span id="when-a-match-arm-makes-defaults-ambiguous"></span>[defaults in a match arm](lexical-defaults.md#when-a-match-arm-makes-defaults-ambiguous) explain when registrations can share a type.
- <span id="nested-calls-and-expected-types"></span>[Nested calls](lexical-defaults.md#nested-calls-and-expected-types) and <span id="inference-at-a-local-definition"></span>[local definitions](lexical-defaults.md#inference-at-a-local-definition) show how far an expected type reaches.
- <span id="numeric-literal-fallback"></span><span id="whole-number-fallback"></span>[Numeric literal fallback](lexical-defaults.md#numeric-literal-fallback) determines the carrier of unconstrained numerals.

## Block expressions

A block `{ ... }` opens a lexical scope. Like a compile-unit body, it contains local definitions followed by an optional final expression. The checker passes the block’s expected type, if any, to its final expression. That expression gives the block its value. Both `{}` and `{ x = 1; }` yield the [sole constructor of `Unit`](kernel-inductives.md#unit), including when no prelude is open.

An ordinary nonrecursive binding takes effect after its right-hand side. It can shadow an outer name for the rest of the block. After the closing brace, lookup resumes in the enclosing scope. Two definitions of the same name in one block are an error, including names introduced by `&{ ... } = r;`. Given negation dictionaries for signed 32-bit and 64-bit integers, this unit returns a record with one field of each type.

```sigmal
- = i32Neg.neg;
wide : I64 = {
    - = i64Neg.neg;
    -1
};
&{ wide = wide; narrow = -1; }
```

The inner `-1` uses `i64Neg.neg`. The `-1` in the record uses `i32Neg.neg`.

A block and a compile-unit body elaborate to the same local definitions around their result. For an ordinary definition, `{ x = v; e }` means “let `x` be `v` in `e`.” The checker can use `v` when checking dependent types in `e`. It substitutes local definitions into the result type as needed to express it in the enclosing scope, avoiding capture. For example, `{ T = Nat; x : T = 0; x }` has type `Nat` outside the block.

Every definition must typecheck, including unused ones. Local inductives and recursive functions obey the usual [positivity and structural recursion rules](type-system.md#structural-recursion-and-induction). A [locally defined type](../checked-interfaces.md#returning-a-locally-defined-type) can escape with its captured arguments and checked constructor interface. Returning an effect description leaves execution to its handler. Returning a closure or deferred action preserves the [borrow requirements on its captures](../machine-and-memory.md#borrows-in-deferred-computations).

**Parsing braces.** A record or wildcard pattern (`&`), inductive (`#`), universe (`$`), or symbol injection (`@`) consumes its own braces. A bare block can be an argument, so `f { x }` means `f ({ x })`. In a match scrutinee or motive, a bare `{` at the header’s delimiter depth opens the arms of the innermost pending match. Thus `^ f x { ... }` matches on `f x`, and `^ x : P { ... }` uses `P` as the motive. Parenthesize a block at that level, as in `^ f ({ x }) { ... }` or `^ x : ({ P }) { ... }`. An arm result can start directly with a block.

### Parsing a block or compile unit

A block ends at its matching `}`. A compile unit ends at the end of its input. Both use the same body grammar. In this grammar, `name` includes quoted and injected names, and `annotation` is an expression checked as a type.

```text
body        ::= definition* expression?
definition  ::= name (":" annotation)? "=" expression ";"
              | "_" "=" expression ";"
              | "_" "(" annotation ")" "=" expression ";"
              | "&" "{" "..." "}" "=" expression ";"
```

At a body boundary, a name followed by a single `:` or the binding token `=` starts a definition. For an injected name, inspect the token after its matching closing brace. Recognize the discard, default registration, and wildcard by their complete left sides. Otherwise parse the final expression up to the end of the body. Delimiters inside parentheses, braces, or literals belong to their own construct. The lexer has already distinguished `=` from an identifier such as `==`. For example, `{ f x }` returns an application. To check and discard that application, write `{ _ = f x; }`. An extra semicolon after a bare result has no production.

A definition annotation ends at its binding `=`. After a function binder list and `->`, read its result annotation up to the enclosing delimiter or an available function-body `=`. At the same delimiter depth, an `=` reserved by an enclosing annotation ends that annotation. Parentheses enclose a fresh expression, so a type may contain a parenthesized function value with its own `=`. After the function-body `=`, an expression can itself be a function value.

```sigmal
keep : Nat -> Nat -> Nat =
    \ (x : Nat) -> (Nat -> Nat) =
        \ (y : Nat) -> Nat = x;
keep 7 9
```

The first `=` starts the initializer. The next starts the outer function body, and the last starts the inner body. The unit returns `7`. In `f : \ (x : Nat) -> Nat = g;`, the same-depth `=` ends the definition annotation. The initializer is `g`.

## Records, inductives, and matching

| Form | Meaning |
| --- | --- |
| `&{ key : T; }` | Record type |
| `&{ key = v; }` | Record value |
| `#{ ... }` | Inductive type or family with the listed constructors |
| `^ x { ... }` | Exhaustive match with a non-dependent result |
| `^ x : Motive { ... }` | Match with an explicit result family |
| `$ { e }` | Universe at natural-number level `e` |
| `@{ e }` | Use the compile-time `Sym` value of `e` as a name or key |

Whitespace between `&` and `{` has no effect on the parse. For example, `& { ... } = r;` and `&{ ... } = r;` are the same wildcard binding. A library can return the record `r`. The wildcard binding in the caller introduces the field names through ordinary projections. [Wildcard expansion](../compile-units.md#bringing-record-fields-into-scope)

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

Inside an inductive definition, the shorthand declaration `True;` gives the same nullary constructor as `True : Bool;` in this example. For a constructor with fields, `Some(x : A);` abbreviates `Some : \ (x : A) -> Option A;` in a definition of `Option A`. Indexed constructors can give their result index explicitly, as in `Vec`. A match arm uses `=>` between its pattern and its result. An indexed match may omit an arm when its constructor is [impossible at the scrutinee’s indices](type-system.md#coverage-for-indexed-matches). With no explicit motive, a non-dependent match has one [common result type](type-system.md#checking-a-match-result).

### Referring to constructors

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

### Binding constructor fields

Write the key alone for a nullary constructor. For a constructor with fields, give its binders in field order inside parentheses, separated by commas. The count must match the constructor's field telescope. The pattern does not take the family's uniform parameters or the induction hypotheses generated by its recursor.

```sigmal
first = \ (n : Nat) (xs : Vec Nat (S n)) -> Nat = ^ xs {
    Cons(k, x, tail) => x;
};
```

Here `Cons` binds its stored length `k`, its head `x : Nat`, and its tail `tail : Vec Nat k`. Matching its result index `S k` with `S n` refines `k` to `n` in the arm. The `Nil` result index is zero, so that arm is impossible. Omitting the binder for `k` would give the wrong arity. In an equality match, `Refl` takes no pattern arguments because its type and fixed endpoint are family parameters.

Each bound name scopes over that arm's result. The same name may be used in another arm. A name bound twice in one pattern is an error. For a dependent constructor field, substitute the preceding field arguments into its type as the constructor signature requires. The [kernel branch rule](kernel-inductives.md#generating-the-branch-hypotheses) also supplies recursive hypotheses for the fields that have children. An ordinary case analysis can ignore them.

### Matching a field with a second match

Resolve each arm’s constructor key in the family of the scrutinee, before introducing that arm’s field binders. Two arms in the same match that resolve to the same key are an error, even if their results agree. For example, `Some(x)` and `` `Some`(y) `` both select the constructor named `Some`. An injected key that normalizes to that symbol also duplicates it. Reordering the arms cannot resolve the duplicate.

The names inside the parentheses bind the constructor’s fields. `Some(None)` binds the name `None` to whatever the field contains. To test which constructor that value has, match on it in the arm body. `Some(Some(x))` is outside the first profile’s pattern grammar.

Suppose `Option A` has constructors `None : Option A` and `Some : A -> Option A` once `A` is supplied. This function returns the stored number if both levels contain a value. Each level supplies its own fallback.

```sigmal
read = \ (v : Option (Option Nat)) -> Nat = ^ v {
    None => 0;
    Some(inner) => ^ inner {
        None => 1;
        Some(n) => n;
    };
};
```

`read (Option.None (Option Nat))` returns `0`. Wrapping `Option.None Nat` in an outer `Some` returns `1`. Wrapping `7` twice in `Some` returns `7`. Each `^` elaborates to the ordinary `Option` recursor at its own element type. On an outer `Some` with an unknown field, the outer match reduces to the inner match on that field.

Check coverage for each scrutinee in its own context, including any index refinements established by the enclosing arm. Deleting the inner `None` arm leaves `Some` of `None` uncovered, even though the outer match has a `None` arm. For a value of type `Option Empty`, where `Empty` has no constructors, write `None => 0;` and `Some(e) => ^ e {};`. The inner match checks at the expected type `Nat`. The outer family has no index that could discharge its `Some` arm. [Coverage for indexed matches](type-system.md#coverage-for-indexed-matches)

### Nominal type expressions

`&@ Id { ... }` evaluates to a nominal record type. `#@ Id { ... }` evaluates to a nominal inductive type. The operand after the marker supplies identity. Neither expression binds that operand as a type name or adds names to the enclosing scope. To name the result, use an ordinary binding. The binding's terminating semicolon belongs to that definition. A compile unit can also return a nominal type expression directly.

For a type that only needs its own identity, write `&@{} { fields }` or `#@{} { constructors }`. These abbreviate `&@ @{} { fields }` and `#@ @{} { constructors }`. The empty braces in the identity position introduce a single anonymous local symbol at that source site. The next brace group is the body. For example, `&@{} {}` returns a nominal type with an empty record payload. A body is required even when it has no fields.

Both spellings elaborate directly to the same branded family application with `(localSym s)` as its identity argument. The shorthand introduces no second site. For example, `X = &@{} {}; Y = &@ @{} {};` binds two distinct types. Each initializer contains its own site, even though both payloads are empty. To give the second name the first type, write `Y = X;`. Evaluating one occurrence twice, importing its result twice, or inlining its enclosing function preserves its site. Reformatting an initializer or replacing its shorthand with the explicit spelling preserves its [normalized introduction site](type-system.md#identity-of-a-local-symbol).

Supply an explicit identity when separately written expressions need to agree. For example, two units can import the same local key as `.keys.user` and each evaluate `&@ @{ .keys.user } { value : Nat; }`. Both then use the same key and the same payload type.

For an explicit identity, the position uses the existing key grammar. Bare `UserId` supplies the text symbol for that spelling, as in a field label. Quoting a name supplies the same text-derived key. To supply a symbol value computed by an expression, write `@{ e }` in the identity position and normalize `e : Sym`. The operand has no binding scope, even inside the body. A recursive self-reference, when present, belongs to the enclosing inductive definition.

| Inputs at two uses | Type comparison |
| --- | --- |
| `X = &@ Tag { v : Nat; }; Y = &@ Tag { v : Nat; };` | `X` and `Y` denote the same type. No prior binding of `Tag` is needed. |
| The same bare key, but field `v` has type `Bool` in the second expression | The payload types differ, so the record types differ. |
| `a = @{}; b = @{};` followed by `&@ @{ a } { v : Nat; }` and `&@ @{ b } { v : Nat; }` | The distinct sites give distinct types even though the fields agree. |
| Two aliases of the same exported local symbol used as the identity of the same shape | Both expressions denote the same type across units. |

With `Nat` in scope, the following unit uses two fresh sites and evaluates to `7`.

```sigmal
User = &@{} { value : Nat; };
Order = &@{} { value : Nat; };
u : User = &{ value = 7; };
o : Order = &{ value = u.value; };
o.value
```

Replacing the initializer of `o` with `u` fails. Writing `Alias = User;` followed by `a : Alias = u;` succeeds. A parameterized type constructor uses the ordinary function syntax. Its body can be a nominal type expression.

```sigmal
Box = \ (A : $ { 0 }) -> $ { 0 } = #@{} {
    Wrap : A -> Box A;
};
Box
```

Here the surrounding definition binds `Box`. The occurrence of `Box A` in the constructor result uses the inductive self-reference of that definition. The anonymous identity introduces no recursive binding. The exact symbolic runs `&@` and `#@` introduce the forms when followed by their identity operand and brace body. The [core expansion](kernel-inductives.md#nominal-type-expressions) returns a type value and installs no global registration.

### Destructuring nominal values

For a nominal record, project a public field with `u.value` or bind all its named fields with the existing record wildcard. The type of the right-hand side determines the interface. To require a particular identity, give the input its nominal type.

```sigmal
UserId = &@{} { value : Nat; };
readUser = \ (u : UserId) -> Nat = {
    &{ ... } = u;
    value
};
u : UserId = &{ value = 7; };
readUser u
```

The wildcard evaluates its right-hand side once and binds `value` to its field projection. In this example, the body could simply be `u.value`. To select a single field under another name, write `n = u.value;`. The [wildcard binding rules](../compile-units.md#bringing-record-fields-into-scope) also apply here. A nontext key requires an explicit projection such as `n = u.@{ key };`, and a field name that already has a binding in the same scope would make the wildcard fail. Given a separately branded `OrderId` with the same public field, a caller can also project its number. Passing an `OrderId` directly to `readUser` fails at the argument. An alias of `UserId` passes. Destructuring does not retag the input or introduce a name for its brand. A function over an arbitrary `T : $ { 0 }` needs an explicit interface to get a field out of `T`. For example, it can take `get : T -> Nat` and return `get x`. Each caller supplies the accessor for its own type. A compile unit can package both together. [Passing a nominal type through a record](../checked-interfaces.md#passing-a-nominal-type-through-a-record)

Dependent fields keep their types when opened. For `Package = &@{} { A : $ { 0 }; item : A; };` and `p : Package`, the body `{ &{ ... } = p; item }` has type `p.A`. The wildcard binds `A` to `p.A` and `item` to `p.item`. The extracted item can be returned at `Nat` only when the checker can establish the required type equality.

For a nominal inductive, match using the constructor keys in the scrutinee's family. With `Box` as defined above, this unit returns `7`.

```sigmal
unbox = \ (b : Box Nat) -> Nat = ^ b { Wrap(x) => x; };
unbox (Box.Wrap Nat 7)
```

The pattern binds `x : Nat`. The checked family supplies the brand and the parameter `Nat`. Neither appears as a pattern binder. A separately branded family can expose a constructor also named `Wrap`, but its value fails the argument check for `unbox`. Matching an indexed nominal family also uses its checked indices for coverage and branch refinement.

An owning field or constructor argument carries its usual usage obligations into the binding. The safe checker permits a move out of an independently owned field and requires a checked split when cleanup needs the intact value. [Core expansion](kernel-inductives.md#destructuring-at-a-fixed-brand) · [Partial moves](../ownership.md#moving-one-field-of-a-record) · [Cleanup after destructuring](../ownership.md#cleanup-after-destructuring)

### Empty record notation

The parser produces one empty-record expression for `&{}`. In a type position or when the expected type reduces to a universe, it elaborates to the empty record type `(RecT [])`, which lives in `$ { 0 }`. In a value position, including one with no expected type, it elaborates to the empty record value `(rec (RecT []) [])`. Check the resulting term against the surrounding expectation in the usual way. [Kernel record terms](kernel-records.md#terms-and-scope)

| Expression or definition | Outcome |
| --- | --- |
| `R : $ { 0 } = &{};` | Binds the empty record type to `R`. |
| `r : R = &{};` with the preceding binding | Binds the empty record value. |
| `&{}` as the unannotated final expression | Returns the empty record value. |
| `R : $ { 1 } = &{};` | Fails. The empty record type lives at level zero and crossing levels requires a lift. |
| `{}` | Returns the nullary inductive constructor of `Unit`. |

For a nonempty record, `:` introduces a field type and `=` introduces a field value. A single literal mixing field types and initializers has neither form and is rejected. A value can itself be a type, as in `&{ elementType = Nat; }`.

### Scope of record initializers

A value field binds its key as a name for later **initializers in source order**. Resolve its own initializer in the scope just before that field. A matching outer name is therefore visible in the field's own initializer and is shadowed for subsequent initializers. These binders end at the record's closing brace. A duplicate key, including a duplicate discovered by normalizing a computed label, is an error.

For example, suppose `A` outside the literal denotes `Bool`. In `&{ A = Nat; x = A; }`, the value of `x` is the type `Nat`. In `&{ x = A; A = Nat; }`, the value of `x` is the type `Bool`. Reordering the source can change which binding an initializer refers to. The [structural comparison of already elaborated records](kernel-records.md#structural-comparison) still matches their keys.

Elaborate references to earlier initializers through fresh local definitions. For example, for `&{ A = Nat; x = A; }` the value bindings are `a = Nat` followed by `v = a`, and the core literal selects `a` and `v` for its two fields. Each initializer has a single binding. The field type required by an expected record comes from that record's dependency order. It need not be known when names in the initializer are first resolved. In `d : HasDefault = &{ default = 0; A = U8; };`, the supplied `A = U8` fixes the expected type of `0` to `U8`. It does not put a later source name in scope earlier. A checker must finish with well-scoped, nonrecursive core lets and checked field terms. It cannot accept a cyclic type or value to satisfy those constraints.

Record compatibility requires exactly the expected set of keys and convertible corresponding field types. A function taking `&{ a : Nat; b : Nat; }` rejects a record with an additional field `c`. Given such a record `r`, the caller can explicitly pass `&{ a = r.a; b = r.b; }`. This also makes the selection visible to ownership checking when a field is noncopyable.

### Inferring a record value's type

When a literal has no expected record type, check its initializers in source order. Each new field has the type inferred for its initializer. Substitute the already bound field values into that type to express it in the enclosing context. Preserve dependencies on enclosing parameters, and introduce no dependency between public fields just because one initializer used another.

For example, in `&{ A = Nat; f = \ (x : A) -> A = x; }`, the lambda's annotations refer to the preceding field, whose value is `Nat`. The synthesized record type is `&{ A : $ { 0 }; f : Nat -> Nat; }`. If the expected record type is `&{ A : $ { 0 }; f : A -> A; }`, the same literal checks against that dependent interface. A value previously bound at the inferred concrete type keeps its type. A caller can construct the literal at the dependent expectation when its initializers justify the relationship. An arbitrary value of the concrete interface supplies no evidence that its `A` field equals `Nat`.

Similarly, the standalone literal `&{ A = Nat; x = 0; }` gives `x` its concrete type `Nat`. Against `&{ A : $ { 0 }; x : A; }`, supplying `A = U8` gives `0` the expected type `U8`. The field's type in the interface still refers to its record's own `A`.

## Comments

Comments count as whitespace between tokens. Documentation comments also supply text to documentation tools. [Comment delimiters](source-tokens.md#comments) · <span id="documentation-comments"></span>[Documentation comments](source-tokens.md#documentation-comments)

## Default formatter

The formatter preserves token boundaries, including where adjacent punctuation would change a binding or a comment fence. [Default formatter](source-tokens.md#default-formatter) · <span id="formatting-comments"></span>[Formatting comments](source-tokens.md#formatting-comments)
