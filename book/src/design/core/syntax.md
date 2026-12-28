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
| `\ (x : A) (y : B) -> C = e` | `(lam x A (Pi y B C) (lam y B C e))`, using the [same annotations](function-expressions.md#expanding-a-function-with-several-binders) in both places |
| `\ (x : A) ^ (down = cert) -> B = body` | A lambda calling the checked [accessibility recursor](well-founded-recursion.md#surface-shorthand) at `x` and `cert` |
| `f x y` | `(f x) y`, two applications |
| A bare key `k` | `@{ .std.core.TextSym "k" }` |
| `r.k` or `` r.`k` `` | `r.@{ .std.core.TextSym "k" }` |
| `r.a.b` | `(r.a).b`, with each key expanded as above |
| `.a.b` | The same two projections from the resolver-supplied root record |

Parentheses group expressions. `f (g x)` passes the result of `g x` to `f`. In `g f x` the first argument to `g` is `f`. A bare identifier in an expression refers to its lexical binding.

<span id="projection-and-application"></span>Projection binds more tightly than application. A bare lambda can supply the last argument of a call. [Projection and application](function-expressions.md#projection-and-application) · [A lambda as an argument](function-expressions.md#a-lambda-as-an-argument)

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

`=` binds a name and `:` introduces a type annotation. A definition ends with `;`. Two bindings in the same scope must have distinct names, including bindings introduced by desugaring. The final expression gives the value of the unit. Here the first line binds just `Nat` from the prelude.

```sigmal
&{ Nat; } = .std.core.prelude;
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
identity 0 Nat 3
```

The name `identity` alone denotes a function value. A generic caller can [forward a static level expression](kernel-records.md#forwarding-a-stored-level) and a carrier checked at that level. An application at a particular finite level requires conversion to the specified numeral. At level `0`, the call above returns `3`. At level `1`, `identity 1 ($ { 0 }) Nat` returns `Nat`, since `$ { 0 } : $ { 1 }` and `Nat : $ { 0 }`.

An abstraction without a body, such as `\ (x : A) -> B`, denotes a function type. Adding `= body` constructs a function of that type. Application places the argument after the function. Whitespace can be omitted when the tokens stay the same, as in `-1`. To pass the result of that application to `f`, write `f (-1)`.

<span id="expanding-a-function-with-several-binders"></span>A function with several parameters expands one binder at a time. The product and lambda share the resolved annotations. [Expanding a function with several binders](function-expressions.md#expanding-a-function-with-several-binders)

### Scope of an inductive self-reference

In `Bool = #{ … };`, the constructor signatures can refer to the family being checked as `Bool`. In `Vec = \ (A : $ { 0 }) (n : Nat) -> $ { 0 } = #{ … };`, they can refer to `Vec` at its declared family type. Grouped parameters and directly nested lambdas form one family header, including when a checked type ascription separates the lambdas. The innermost result annotation names the family's universe; each earlier annotation must match the type formed by the remaining parameters and that universe. A block ends this header. The same rule applies to a nominal family body. Check the header before introducing the self-reference, then check the constructor signatures under that reference. A later sibling definition is out of scope. Every recursive occurrence must pass [declaration checking](kernel-inductives.md#checking-a-directly-recursive-declaration).

An ordinary definition still takes effect after its initializer. With no outer `x`, `x = x;` fails. In a recursive function body, a self-call must elaborate to a [recursive result supplied to the current arm](type-system.md#a-recursive-call-in-a-match-arm).

### Declaring a local unique symbol

In a block or compile unit, a named definition whose whole initializer is `@{}` introduces a [local symbol site](symbols.md#identity-of-a-local-symbol). Write `key = @{};` or `key : Sym = @{};`. Whitespace, comments, and grouping parentheses do not change this rule. The elaborator binds the name to `(localSym s) : Sym`, where `s` is this declaration's identity. Each reference to the name uses that value.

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

At a definition boundary, `_ T = value;` registers a default of any type `T` in the current scope. Parentheses group the type expression, so `_ (T) = value;` has the same meaning. For example, with `inc : Nat -> Nat` in scope, `{ _ Nat = 3; inc _ }` calls `inc 3`. An explicit argument bypasses that lookup. [Lexical defaults](lexical-defaults.md)

`_ : T = value;` checks and discards a value of type `T`. The colon keeps this distinct from a default registration. Dropping it changes which form the checker reads.

- <span id="resolving-argument-holes"></span>[Resolving argument holes](lexical-defaults.md#resolving-argument-holes) gives the order of inference, lookup, and literal fallback.
- <span id="defaults-under-type-parameters"></span>[Defaults under type parameters](lexical-defaults.md#defaults-under-type-parameters) and <span id="when-a-match-arm-makes-defaults-ambiguous"></span>[defaults in a match arm](lexical-defaults.md#when-a-match-arm-makes-defaults-ambiguous) explain when registrations can share a type.
- <span id="nested-calls-and-expected-types"></span>[Nested calls](lexical-defaults.md#nested-calls-and-expected-types) and <span id="inference-at-a-local-definition"></span>[local definitions](lexical-defaults.md#inference-at-a-local-definition) show how far an expected type reaches.
- <span id="numeric-literal-fallback"></span><span id="whole-number-fallback"></span>[Numeric literal fallback](lexical-defaults.md#numeric-literal-fallback) determines the carrier of unconstrained numerals.

### Typed phrases

`e : T` checks the expression `e` against the type `T` and returns the value of `e`. Application binds more tightly than `->`, and `->` binds more tightly than `:`. Thus `f x : T` annotates the call, while `f (x : T)` annotates its argument. `x : A -> B` gives `x` the function type `A -> B`. A second colon at the same level is an error in every position; group an annotation that itself occurs inside a type, as in `x : (Nat : $ { 0 }) = 3;`.

The same typed phrase describes a name where a form expects a binder. `x : T = value;` annotates a definition, `\ (x : T) -> R = body` introduces a function parameter, and `Some (x : T) => body` annotates a constructor field binder. Parentheses group one phrase. They can be omitted when the next token already closes the type, as in a definition. They remain around function parameters and typed constructor field binders. A bare arrow binds no name; use the function binder form for a dependent product. [Grouping and annotations](function-expressions.md#checking-the-grouping-grammar)

At the start of a block or compile unit, `x : T` starts a definition and therefore needs an initializer. To return an ascribed reference as the final expression, write `(x : T)`. The grouping marks it as an expression before the body decides whether another binding follows.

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

Every definition must typecheck, including unused ones. Local inductives and recursive functions obey the usual [positivity and structural recursion rules](type-system.md#structural-recursion-and-induction). A [locally defined type](../checked-interfaces.md#returning-a-locally-defined-type) can escape with its captured arguments and checked constructor interface. Returning an effect description leaves execution to its handler. Returning a closure or deferred action preserves the [borrow requirements on its captures](../region-borrows.md#borrows-in-deferred-computations).

A bare block can be an argument, so `f { x }` means `f ({ x })`. In a match header, a bare opening brace at the header's delimiter depth starts the arms. Use `^ f ({ x }) { … }` to pass a block to `f` there. An arm result can start directly with a block. [Where a match header ends](matches.md#where-a-match-header-ends)

### Parsing a block or compile unit

A block ends at its matching `}`. A compile unit ends at the end of its input. Both use the same body grammar. In this grammar, `name` includes quoted and injected names but excludes bare `_`; `annotation` is an expression checked as a type.

```text
body        ::= definition* expression?
definition  ::= head "=" expression ";"
head        ::= name (":" annotation)?
              | "_" (":" annotation)?
              | "_" annotation
              | name binder+
              | "&" "{" ("..." | selection (";" selection)* ";"?) "}"
binder      ::= name | "_" | "(" (name | "_") ":" annotation ")"
selection   ::= name ("=" (name | "_"))? (":" annotation)?
```

At a body boundary, a name followed by a single `:` or the binding token `=` starts a definition. For an injected name, inspect the token after its matching closing brace. Recognize discards, default registrations, and destructuring bindings by their complete left sides, including the `=` after a selector or constructor binder list. Otherwise parse the final expression up to the end of the body. Delimiters inside parentheses, braces, or literals belong to their own construct. The lexer has already distinguished `=` from an identifier such as `==`.

In `_ : T = value;` the colon makes a typed discard; `_ T = value;` registers a default. A constructor binding has at least one binder, so `Only = value;` is an ordinary definition. `{ f x }` returns an application. To check and discard that application, write `{ _ = f x; }`. A bare result cannot have a trailing semicolon.

An injected name must reduce to a concrete symbol in the scope where the name occurs. For example, given `k = .std.core.TextSym "x";`, the definition `@{ k } = 7;` binds `x`. The reference `@{ k }` now returns 7, while `k` still returns the symbol. A second definition of `x` in that scope would repeat the name. Injecting `TextSym "_"` binds or refers to the [ordinary quoted underscore](source-tokens.md#quoted-identifiers). Only the bare token `_` can discard a value or request a default. [Checking a recursive example](../running-compiler.md#computing-a-local-name)

The first profile permits every concrete `Sym` kind as an explicit lexical name. In a binding head, resolve the key expression before introducing that binding; it cannot refer to its own name. Compare names by symbol identity when checking duplicates and shadowing. Only text-derived symbols have bare or quoted spellings. [Other symbol constructors](symbols.md#other-symbol-constructors)

The same tokens inside the brace group can describe a literal or a selection. Suppose an outer `v` is 9 and ``r = &{ `}` = 7; };``. The block ``{ &{ `}` = v; } }`` returns a record whose only field holds 9. The block ``{ &{ `}` = v; } = r; v }`` binds a new local `v` and returns 7. The quoted name contributes no closing delimiter in either block.

At the start of a definition, `_ ({ T = Nat; T }) = 3;` registers a default at the type returned by the inner block. The `=` after the closing `)` introduces the default’s initializer. Quoting the initial underscore changes the parse. The definition `` `_` = 3; `` binds an ordinary name, and `` `_` Nat = 3; `` parses as a constructor binding. It fails checking because the natural number has no constructor keyed by the text `_`. In a call, `f _ (T)` supplies a hole and a second argument. [Scope of the initializer](lexical-defaults.md#initializing-a-default-from-an-outer-scope)

The [grouping grammar](function-expressions.md#checking-the-grouping-grammar) recognizes the wildcard as part of a definition. For example, `&{ ... } = .bundle; picked` opens the fields of `.bundle` before resolving `picked`. The three dots form one token. In `` &{ `...` = 7; } ``, the quoted name is an ordinary field key, so the expression constructs a one-field record. A standalone `&{ ... }` is incomplete. [Wildcard expansion](../compile-units.md#bringing-record-fields-into-scope)

A definition annotation ends at its binding `=`. After a function binder list and `->`, read its result annotation up to the enclosing delimiter, an available function-body `=`, or an ungrouped `:`. The colon ascribes the whole product; group the result if it needs its own annotation. At the same delimiter depth, an `=` reserved by an enclosing annotation ends that annotation. A match used as the annotation must first [finish its own header and arms](matches.md#a-lambda-inside-the-header-of-an-annotated-definition). Parentheses enclose a fresh expression, so a type may contain a parenthesized function value with its own `=`. After the function-body `=`, an expression can itself be a function value.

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

Separate fields with `;` in a record type or value. The final `;` inside the braces is optional. For example, `&{ tag = 1; payload = b }` and `&{ tag = 1; payload = b; }` give the [same encoded value](../option-wire.md#running-the-callers-from-the-sigmal-source). The [type system](type-system.md) defines the rules for dependent fields and constructor types.

A [selection](#destructuring-bindings) follows the same separator rule. In the [three-unit example](../compile-units.md#reading-the-three-units-from-source), write `&{ Nat } = .std.core.prelude;` or `&{ Nat; } = .std.core.prelude;`. In both forms, the semicolon after `prelude` ends the definition and is required.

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

The `Bool` defined here is a local structural example. Standard `Bool` uses the [nominal declaration](kernel-inductives.md#standard-bool).

Inside an inductive definition, the shorthand declaration `True;` gives the same nullary constructor as `True : Bool;` in this example. For a constructor with fields, `Some (x : A);` abbreviates `Some : \ (x : A) -> Option A;` in a definition of `Option A`. A shorthand with several fields uses the same parenthesized binders as a function. In `Pair = #{ Make (x : Nat) (y : Nat); };`, the full signature is `Make : \ (x : Nat) (y : Nat) -> Pair;`. An omitted result preserves the [header's binders](kernel-inductives.md#when-a-constructor-field-shadows-a-header-parameter), even when a stored field has the same name. Indexed constructors can give their result index explicitly, as in `Vec`.

In an explicit signature, `K : (A -> B) -> D;` stores one function. `K : (A -> B -> D);` stores two fields, one of type `A` and one of type `B`.

A match arm uses `=>` between its pattern and its result. An indexed match may omit an arm when its constructor is [impossible at the scrutinee’s indices](type-system.md#coverage-for-indexed-matches). With no explicit motive, a non-dependent match has one [common result type](type-system.md#checking-a-match-result).

The [match grammar](matches.md#where-a-match-header-ends) specifies how to read a match used as another match’s scrutinee or motive.

- <span id="referring-to-constructors"></span>[Referring to constructors](matches.md#referring-to-constructors) covers qualified constructor values and pattern keys.
- <span id="binding-constructor-fields"></span>[Binding constructor fields](matches.md#binding-constructor-fields) gives the binder order and scope.
- <span id="matching-a-field-with-a-second-match"></span>[Matching a field with a second match](matches.md#matching-a-field-with-a-second-match) shows how to inspect a value inside a constructor.

### Nominal type expressions

`&@ Id { ... }` evaluates to a nominal record type. `#@ Id { ... }` evaluates to a nominal inductive type. The operand after the marker supplies identity. Neither expression binds that operand as a type name or adds names to the enclosing scope. To name the result, use an ordinary binding. The binding's terminating semicolon belongs to that definition. A compile unit can also return a nominal type expression directly.

For a type that only needs its own identity, write `&@{} { fields }` or `#@{} { constructors }`. These abbreviate `&@ @{} { fields }` and `#@ @{} { constructors }`. The empty braces in the identity position introduce a single anonymous local symbol at that source site. The next brace group is the body. For example, `&@{} {}` returns a nominal type with an empty record payload. A body is required even when it has no fields.

Both spellings elaborate directly to the same branded family application with `(localSym s)` as its identity argument. The shorthand introduces no second site. For example, `X = &@{} {}; Y = &@ @{} {};` binds two distinct types. Each initializer contains its own site, even though both payloads are empty. To give the second name the first type, write `Y = X;`. Evaluating one occurrence twice, importing its result twice, or inlining its enclosing function preserves its site. Reformatting an initializer or replacing its shorthand with the explicit spelling preserves its [normalized introduction site](symbols.md#identity-of-a-local-symbol).

Supply an explicit identity when separately written expressions need to agree. For example, two units can import the same local key as `.keys.user` and each evaluate `&@ @{ .keys.user } { value : Nat; }`. Both then use the same key and the same payload type.

For an explicit identity, the position uses the existing key grammar. Bare `UserId` supplies the text symbol for that spelling, as in a field label. Quoting a name supplies the same text-derived key. To supply a symbol value computed by an expression, write `@{ e }` in the identity position and normalize `e : Sym`. The operand has no binding scope, even inside the body. A recursive self-reference, when present, belongs to the enclosing inductive definition.

A local binding can give these two identity spellings different meanings. The following unit assumes `Nat` in scope and returns 7.

```sigmal
Tag = @{};
Named = &@ Tag { v : Nat; };
Local = &@ @{ Tag } { v : Nat; };
n : Named = &{ v = 7; };
same : &@ @{ .std.core.TextSym "Tag" } { v : Nat; } = n;
same.v
```

The identity of `Named` is the text key for `Tag`. The identity of `Local` is the symbol from the first line. Changing the annotation of `same` to `Local` fails conversion. Quoting `Tag` in the identity of `Named` preserves its text key.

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

Here the surrounding definition binds `Box`. The occurrence of `Box A` in the constructor result uses the inductive self-reference of that definition. The anonymous identity introduces no recursive binding. The [core expansion](kernel-inductives.md#nominal-type-expressions) returns a type value and installs no global registration.

A producer whose entire source is `#@{} { Ready; }` returns a type directly. The omitted result of `Ready` refers to that family through its internal self binder. Given the producer at `.status`, a consumer can write `S = .status; ready : S = S.Ready; ready`. The constructor key is available through `S` even though the producer introduced no lexical type or constructor name.

#### Nominal markers in operand and key positions

At the start of any operand, the exact unquoted token `&@` or `#@` starts a nominal type and requires its identity and body. This also applies to arguments and match headers. Thus `&@ x` is incomplete even if the current scope binds a function named `&@`. Quote the name to call that function. After a dot, either token supplies the field key directly.

```sigmal
{{#include ../../examples/marker-names.sigmal}}
```

The unit returns 7, 9, and 11 respectively. The two definitions and the field labels put the markers in name positions. The alias `identity` saves the outer function before the first field [shadows it](#scope-of-record-initializers). Writing `` #@ = `&@`; `` in the second field would instead copy the first field’s function and give 9 for both projections. A longer symbolic run such as `&@@` is an ordinary identifier even at the start of an operand. [Symbolic tokens](source-tokens.md#classifying-a-symbolic-run)

### Destructuring bindings

A block or compile unit can bind selected fields of a structural or branded record. The field key goes on the left of each entry. A name on its own binds the field under that name.

```sigmal
&{ x; value = n; } = point;
```

This expands to a fresh local `tmp = point;`, then `x = tmp.x;` and `n = tmp.value;`. Check the right-hand side once. Resolve all selector keys in the scope before the binding introduces any names. Emit the projected bindings in written order. A dependent field keeps its type as projected from that same record, even when the selection omits a field its type mentions. Use an explicit local name for a nontext key, as in `&{ @{ key } = n; } = table;`. Shorthand requires a text key with a binding spelling. Bare `_` as a local target binds nothing. The checker still resolves its key and requires the field to exist. It emits no projection for that entry, so the entry [copies, borrows, or moves nothing](../owned-fields.md#selecting-a-field-without-naming-it). A quoted underscore binds the ordinary name.

A selector can check its projected type with the same colon used for other binders: `&{ x : Nat; value = n : Nat; } = point;`. The first form binds `x` under its field name; the second binds `value` as `n`. The annotation is checked after projection, in written order, so it can use earlier selected names. A mismatched annotation fails. Parentheses add no meaning when the semicolon or closing brace already ends the type.

A selection contains at least one field. To open all immediate fields use the existing `&{ ... } = point;` form with the wildcard alone. An absent field or two bindings of the same local name fail checking. Selecting one field under two different names has the same copy, borrow, or move requirements as writing the two projections, even when a [computed key selects the same field](../owned-fields.md#selecting-the-same-field-twice). When the right-hand side names an existing place, the usage checker keeps that place as the origin of each projection. Selecting an independently owned field can leave its siblings available through the original binding. A whole-record obligation still requires a checked split. When the right-hand side produces an owner, the temporary keeps the unselected fields until they are transferred or cleaned up in the scope containing the binding. This applies even to a call that returns its input unchanged under an ownership transfer contract. [Opening records](../compile-units.md#bringing-record-fields-into-scope) · [Cleanup after destructuring](../owned-fields.md#cleanup-after-destructuring)

An enum constructor can bind its fields when the ordinary coverage checker establishes that it is the only possible constructor. Give the constructor key followed by one or more field binders, separated by whitespace. The spelling `Only = v;` remains an ordinary name definition; to eliminate a nullary constructor, use a match such as `^ v { Only => body; }`. The constructor key is looked up in the scrutinee’s family just as in a match. The brand and the family parameters are already supplied.

To check a field binder against a written type, group it as `Only (field : T) = value;`. The checker compares `T` with that constructor field's type after specializing the constructor. The annotation sees the outer scope and earlier fields, so it cannot refer to `field` itself or a later binder. A mismatched annotation is an error. The group has the same meaning in a match arm, `Only (field : T) => body;`. An unannotated binder needs no parentheses.

```sigmal
tailOf = \ (n : Nat) (xs : Vec Nat (S n)) -> Vec Nat n = {
    Cons _ _ rest = xs;
    rest
};
```

The binding places the rest of this block inside a single match arm. Here its expansion is `^ xs { Cons _ _ rest => rest; }`. The first two slots leave the stored length and the head unnamed. If the length is `k`, the constructor gives `rest : Vec Nat k`. Matching `S k` with `S n` refines `k` to `n`, so `rest` checks at the declared result type. At length `S n` the `Nil` constructor is impossible. At unknown length the same binding fails coverage. Likewise `Found n = r;` cannot bind a general `Reply` that also admits `Missing`. Use a match with both arms in that case. An ordinary single-constructor struct allows `Wrap row = u;` to bind its structural payload when `u` has that branded struct type.

Use the ordinary match’s branch refinements, ownership checks, and result-type rules. The selected arm must check at the given indices, its field count must agree, and every other constructor must be excluded by the existing coverage rules. Optimizing a known scrutinee to a constructor cannot discharge coverage by itself. A family with no constructors requires an empty match. No runtime failure case is generated for a binding. At a neutral scrutinee, its elaborated match can stay neutral. As in an ordinary match without a motive annotation, check the tail at a common result type in the enclosing scope. To give the branch a result type that varies with the scrutinee, write the match with its motive explicitly. Refinements and pattern-bound names stay inside the tail.

At compile-unit level the tail comprises the remaining definitions and final expression, with the usual implicit unit result when the final expression is absent. The compile unit returns that value. Both bindings preserve the original source scope. A following definition cannot bind the same name again. A constructor binding between two lexical default registrations does not create an inner scope in which the second registration could shadow the first. [Binding constructor fields](matches.md#binding-constructor-fields) · [Coverage for indexed matches](type-system.md#coverage-for-indexed-matches)

The [complete example](../../examples/destructuring-bindings.sigmal) opens a pair with `Wrap fields = pair;`, selects two fields, and passes them to indexed constructors. It returns 3, 7, and 0. `Reading Bool.True` admits only `On`, and `Reading Bool.False` admits only `Off`. The [checked coverage fixture](../../examples/DependentReductions.agda) exercises both eliminations. With the Boolean index left arbitrary, a reader with only the `On` arm fails coverage.

#### Returning a field whose type is stored in the same struct

Suppose a branded struct stores a small type and a value of that type. A selective binding can return the value even when it omits the type field.

```sigmal
Package = &@{} { Carrier : $ { 0 }; item : Carrier; };
carrier = \ (p : Package) -> $ { 0 } = p.Carrier;
selected = \ (p : Package) -> carrier p = { &{ item = x; } = p; x };
matched = \ (p : Package) -> carrier p = ^ p : carrier { Wrap r => r.item; };
```

In `selected`, the temporary for the receiver is a transparent local definition. The type of `x` therefore converts to `p.Carrier`. In `matched`, the branch has a fresh payload `r`. The result family `carrier` gives that branch the expected type `carrier (Package.Wrap r)`, which reduces to `r.Carrier`. The caller receives a value of type `carrier p`.

A standalone constructor binding can also return the stored **type**. Here its tail has the common result type `$ { 0 }` in the enclosing scope.

```sigmal
matchedCarrier = \ (p : Package) -> $ { 0 } = { Wrap r = p; r.Carrier };
readAtMatched = \ (p : Package) -> matchedCarrier p =
    ^ p : matchedCarrier { Wrap r => r.item; };
```

If `matched` instead uses the body `{ Wrap r = p; r.item }`, it fails. Its return annotation supplies the fixed result type `carrier p`. That would require `r.item : carrier p` for every payload `r` with the original `p` fixed. Inferring `r.Carrier` as the type of the whole block would leave `r` out of scope. The explicit motive in `matched` supplies the required connection. [Checking a match result](type-system.md#checking-a-match-result)

At `Package.Wrap r`, both carriers reduce to `r.Carrier`. For an unknown `p`, replacing the body of `readAtMatched` with `selected p` fails. Its expected type `matchedCarrier p` matches on the package. Its inferred type `carrier p` projects from the extracted payload. A caller can convert between them by matching on the package. [Passing a value between the two carriers](kernel-inductives.md#passing-a-value-between-projected-and-matched-carriers)

### Destructuring nominal values

For a branded struct, an expected type or its public `Wrap` constructor determines which struct to construct. For a branded enum, qualify the constructor with its family. A match reads the constructor keys from its scrutinee’s type. This unit exercises both forms and converts a local enum to standard `Bool`. [Source fixture](../../examples/standard-identities.sigmal)

```sigmal
{{#include ../../examples/standard-identities.sigmal}}
```

The result contains standard `Bool.True` and two sevens. Replacing `asBool Copy.True` with `Copy.True` gives that field type `Copy`. At an expected type of standard `Bool` the replacement fails. A caller holding `Reply.Missing` can use the same match and get zero.

A nominal record has one public constructor with the text key `Wrap`. For `Id = &@ Tag { value : Nat; };`, writing `Id.Wrap (&{ value = 7; })` constructs the same value as a literal checked at `Id`. On that value, both `^ x { Wrap r => r.value; }` and `x.value` reduce to 7. The pattern binds one structural record, even when that record has zero or several fields. [Core expansion and hand-written equivalent](kernel-inductives.md#the-same-wrapper-from-another-compile-unit)

A wildcard binds the payload’s named fields. The constructor itself adds no field. To require a particular identity, give the input its nominal type.

```sigmal
UserId = &@{} { value : Nat; };
readUser = \ (u : UserId) -> Nat = {
    &{ ... } = u;
    value
};
u : UserId = &{ value = 7; };
readUser u
```

The wildcard evaluates its right-hand side once and binds `value` to its field projection. In this example, the body could simply be `u.value`. To select a single field under another name, write `n = u.value;`. The [wildcard binding rules](../compile-units.md#bringing-record-fields-into-scope) also apply here. For a nontext key, write `n = u.@{ key };` or `&{ @{ key } = n; } = u;`. A field name already bound in the same scope makes the wildcard fail. Given a separately branded `OrderId` with the same public field, a caller can also project its number. Passing an `OrderId` directly to `readUser` fails at the argument. An alias of `UserId` passes. Destructuring does not retag the input or introduce a name for its brand. A function over an arbitrary `T : $ { 0 }` needs an explicit interface to get a field out of `T`. For example, it can take `get : T -> Nat` and return `get x`. Each caller supplies the accessor for its own type. A compile unit can package both together. [Passing a nominal type through a record](../checked-interfaces.md#passing-a-nominal-type-through-a-record)

Dependent fields keep their types when opened. For `Package = &@{} { A : $ { 0 }; item : A; };` and `p : Package`, the body `{ &{ ... } = p; item }` has type `p.A`. The wildcard binds `A` to `p.A` and `item` to `p.item`. The extracted item can be returned at `Nat` only when the checker can establish the required type equality.

For a nominal inductive, match using the constructor keys in the scrutinee's family. With `Box` as defined above, this unit returns `7`.

```sigmal
unbox = \ (b : Box Nat) -> Nat = ^ b { Wrap x => x; };
unbox (Box.Wrap Nat 7)
```

The pattern binds `x : Nat`. The checked family supplies the brand and the parameter `Nat`. Neither appears as a pattern binder. A separately branded family can expose a constructor also named `Wrap`, but its value fails the argument check for `unbox`. Matching an indexed nominal family also uses its checked indices for coverage and branch refinement.

An owning field or constructor argument carries its usual usage obligations into the binding. The safe checker permits a move out of an independently owned field and requires a checked split when cleanup needs the intact value. [Core expansion](kernel-inductives.md#destructuring-at-a-fixed-brand) · [Partial moves](../owned-fields.md#moving-one-field-of-a-record) · [Cleanup after destructuring](../owned-fields.md#cleanup-after-destructuring)

### Empty record notation

The parser produces one empty-record expression for `&{}`. In a type position or when the expected type reduces to a universe, it elaborates to the empty record type `(RecT [])`, which lives in `$ { 0 }`. In a value position, including one with no expected type, it elaborates to the empty record value `(rec (RecT []) [])`. Check the resulting term against the surrounding expectation in the usual way. [Kernel record terms](kernel-records.md#terms-and-scope)

| Expression or definition | Outcome |
| --- | --- |
| `R : $ { 0 } = &{};` | Binds the empty record type to `R`. |
| `r : R = &{};` with the preceding binding | Binds the empty record value. |
| `&{}` as the unannotated final expression | Returns the empty record value. |
| `R : $ { 1 } = &{};` | Fails. The empty record type lives at level zero and crossing levels requires a lift. |
| `{}` | Returns the nullary inductive constructor of `Unit`. |
| `r : R = {};` or `u : Unit = &{};` with the empty record type `R` above | Both fail. The inductive type `Unit` and the structural record type `R` have distinct type constructors. |

An annotation can name a universe indirectly, as in this [compile unit](../../examples/empty-record.sigmal).

```sigmal
{{#include ../../examples/empty-record.sigmal}}
```

`Small` reduces to `$ { 0 }`, so `R` names a type. In the next binding, `R` reduces to the empty record type, so `r` is its value. The [source replay](kernel-records.md#checking-an-empty-record) checks both bindings and the returned value.

Both sides of `->` are type positions. Parentheses around `&{}` leave its meaning unchanged. In this [example](../../examples/check-identity-source.sh), `keep` takes and returns the empty record value.

```sigmal
keep : ((&{}) -> &{}) = \ (x : (&{})) -> (&{}) = x;
keep (&{})
```

A call can supply both expectations in succession.

```sigmal
pass = \ (T : $ { 0 }) (x : T) -> T = x;
pass &{} &{}
```

The first argument must be a type in `$ { 0 }`. Substituting the empty record type for `T` makes that type the expectation for the second argument. The call returns the empty record value. [Checking the two arguments](kernel-records.md#checking-a-record-at-the-call-site)

For a nonempty record, `:` introduces a field type and `=` introduces a field value. A single literal mixing field types and initializers has neither form and is rejected. A value can itself be a type, as in `&{ elementType = Nat; }`.

### Scope of record initializers

Read the fields in source order. Resolve each label and its initializer in the scope just before that field. The field then binds its name in **both the labels and the initializers** of later fields. These bindings shadow outer names until the closing brace. A computed text key binds the same name as its quoted spelling.

```sigmal
&{ TextSym; } = .std.core.prelude;
k = TextSym "outer";
r = &{ k = TextSym "inner"; @{ k } = 7; copy = inner; };
r.copy
```

The label `@{ k }` uses `r`’s first field, so the second field is `inner` and the result is `7`. Adding `inner = 8;` would repeat a key. A [selection binding](#destructuring-bindings) such as `&{ k; @{ k } = n; } = r;` instead resolves both selectors before binding either local. Here it would look for the missing field `outer`.

The same scope rule applies to field declarations in a record type. An earlier field there stands for an arbitrary value of its declared type. In `&{ k : Sym; @{ k } : Nat; }`, the first field hides any outer `k`, and the second label fails to reduce to a concrete key. [Collisions between computed keys](kernel-records.md#collisions-between-computed-keys)

For example, suppose `A` outside the literal denotes `Bool`. In `&{ A = Nat; x = A; }`, the value of `x` is the type `Nat`. In `&{ x = A; A = Nat; }`, the value of `x` is the type `Bool`. Reordering the source can [change which binding an initializer refers to](kernel-records.md#from-a-source-literal-to-a-checked-call). The [structural comparison of already elaborated records](kernel-records.md#structural-comparison) still matches their keys. When two independent initializers each introduce a nominal type, an exchange preserves [the brand at each field key](symbols.md#exchanging-fields-that-introduce-nominal-types).

Elaborate references to earlier initializers through fresh local definitions. For example, for `&{ A = Nat; x = A; }` the value bindings are `a = Nat` followed by `v = a`, and the core literal selects `a` and `v` for its two fields. Each initializer has a single binding. The field type required by an expected record comes from that record's dependency order. It need not be known when names in the initializer are first resolved. In `d : HasDefault = &{ default = 0; A = U8; };`, the supplied `A = U8` fixes the expected type of `0` to `U8`. It does not put a later source name in scope earlier. A checker must finish with well-scoped, nonrecursive core lets and checked field terms. It cannot accept a cyclic type or value to satisfy those constraints. [Checking the resolved literal](kernel-records.md#checking-a-literal-before-projecting-from-it) A [handle moved by an initializer](../owned-fields.md#borrowing-in-a-record-initializer) becomes unavailable to later uses of its old binding.

A [nested literal](kernel-records.md#checking-a-nested-record-initializer) follows the same rule at each level. Its expected record type comes from the enclosing field. That type can depend on a [projection from a later literal](kernel-records.md#using-the-type-from-a-later-literal). If there is no expected type, infer the inner record’s type before binding it as a local name for the remaining outer fields.

Record compatibility requires exactly the expected set of keys and convertible corresponding field types. A function taking `&{ a : Nat; b : Nat; }` rejects a record with an additional field `c`. Given such a record `r`, the caller can explicitly pass `&{ a = r.a; b = r.b; }`. This also makes the selection visible to ownership checking when a field is noncopyable.

### When a later field determines an earlier field's type

Suppose a record expects `x : A` and `chooseByte : U8 -> $ { 0 }` always returns `U8` by reduction. The literal `&{ x = 7; A = chooseByte x; }` checks. The call requires its argument `x` to have type `U8`, so the checker can type the literal `7` before binding `x`. The expected field type reduces to `U8` as well. The two core bindings, in order, are `x₀ : U8 = 7` and `a₀ : $ { 0 } = chooseByte x₀`. Each right-hand side uses only names in scope at that point.

In `A = chooseByte (pass x)`, the parameter of `pass` constrains `x`. The parameter of `chooseByte` constrains the result of `pass`. The [source replay](kernel-records.md#when-a-later-call-needs-the-current-field) uses this distinction to choose between the empty record type and its value. In `f &{} x`, check `&{}` against the first parameter of `f`. The [resulting function](kernel-records.md#when-an-earlier-argument-is-an-empty-record) supplies the expected type of `x`.

Suppose the expected record also includes `copy : A`. In `&{ x = 7; copy = x; A = chooseByte copy; }`, the [reference to `x`](kernel-records.md#when-a-call-uses-an-alias) gives `copy` the same type as `x`. The call therefore requires `7` to check as a byte. The emitted term binds `x`, `copy` and `A` in that order.

The argument type alone cannot justify the record. If the function instead returns `Nat`, the expected field type reduces to `Nat` and the supplied byte fails the check. An opaque function with the same signature leaves the required conversion unproved. With the original `chooseByte`, replacing `7` with `300` fails the range check for `U8`.

Use the expected record's field constraints before choosing defaults for initializer holes. The following compile unit assumes `Nat` and `U8` are in scope. [Source fixture](../../examples/record-initializers.sigmal)

```sigmal
{{#include ../../examples/record-initializers.sigmal}}
```

In `checked`, the expected type of `item` reduces to the supplied `U8`. This settles the first hole of `identity 0 _ _`, and the second takes the byte default, 17. In `inferred`, the initializer has no expected field type. Its holes take the type default `Nat` and then the value default 37. In both records, `copy` refers to the preceding `item`. The fields `byte`, `count`, and `seven` return 17, 37, and 7 respectively.

In `byByte` and `byNat`, the first initializer is identical. To check `A = chooseByte item`, look up the type of `chooseByte` in the enclosing scope. Its domain gives `item` the expected type `U8`, so `identity 0 _ _` becomes `identity 0 U8` applied to the byte default. With `chooseNat`, the same initializer takes the natural-number default. The result fields `fromByte` and `fromNat` are 17 and 37. Both later references to `item` resolve to its first local binding.

After solving the holes, check the record against `Packet`. If a selector accepts a byte but returns the type `Nat`, its argument checks and the record fails because `item` must have the type stored in `A`. The fixture derives the selector’s domain with the ordinary function checker, resolves the default at that type, and rechecks the emitted local definitions in written order. A transparent alias of `U8` gives the same byte once conversion completes. Exhausting the conversion budget leaves the check unfinished. [Agda fixture](../../examples/RecordInitializers.agda)

### When several initializers share a type

When a literal checks against a known record, match fields by key and instantiate the expected field types with the supplied values in the record type’s dependency order. A reference to an earlier initializer uses the same local binding at each occurrence. Propagate the resulting type equations through all the affected initializers before choosing defaults or assigning a numeral its fallback type. Use [ordinary call inference](lexical-defaults.md#nested-calls-and-expected-types) for applications. A solution found in a later scope must reduce to a term that checks in the scope of the hole it fills. For example, if `f U i` requires `i : U` and the record binds `U` after `i`, [substituting the initializer of `U`](kernel-records.md#when-an-argument-names-a-later-field) can give a type that already checks before `i`. An ordinary definition inside an initializer block still [finishes when it is bound](lexical-defaults.md#inference-at-a-local-definition).

In `linked` above, `chooseByte copy` requires `copy : U8`. The type of `right` says its result and both value arguments have the same type. This fixes `T = U8`, so `item = 7` checks as a byte and the last hole in `right _ item _` takes the byte default, 17. The record stores 7 in `item` and 17 in `copy`. The checker must also verify that `chooseByte copy` reduces to `U8`, the type of both stored values.

Removing the `: Packet` annotation changes the outcome. Each initializer now finishes in source order. The numeral gives `item` type `Nat`, the last argument of `right` takes the natural default, 37, and `chooseByte copy` fails. With the annotation restored, replacing 7 with 300 fails at the byte literal even though `right` eventually discards its first value argument.

A field type can remain stuck until a value hole is filled. Suppose `chooseFlag : Bool -> $ { 0 }` returns `Bool` for `True` and `Nat` for `False`. Check `&{ item = Bool.True; copy = right _ item _; A = chooseFlag copy; }` against `Packet`. The arguments force `T = Bool`. If the default for `Bool` is `True`, the literal checks. With `False`, `copy` is false and the stored `A` reduces to `Nat`. The same two Boolean arguments still fit `right`, but the record fails. The checker must revisit the field-type equation after it fills the hole.

The Agda fixture derives the shared type equation for any function of type `T -> T -> T` whose result is passed to a selector. It also checks the emitted local definitions for `linked`, with an ordinary byte parameter standing for the checked literal 7. [Record initializer proof](../../examples/RecordInitializers.agda)

#### Which field supplies a shared default

After ordinary constraints stop making progress, visit eligible `_` holes across the checked literal in written order. Look up the first eligible hole in its own lexical scope. Insert the selected reference and propagate constraints again before looking up another hole. A missing registration leaves that hole ineligible. An ambiguous lookup reports an error at the hole. The [ordinary numeric fallback](lexical-defaults.md#resolving-argument-holes) applies only after no hole can supply a default.

In `paired`, both calls to `identity 0 _ 7` need the type stored in `A`. The initializer `identity 1 ($ { 0 }) _` returns its last argument, also a hole for that type. The first eligible hole is in `item`, whose block registers `U8`. The selected local reference unfolds to `U8`, which is in scope at the other two holes. Inference settles both without another lookup. Both sevens are bytes. Exchange the complete `item` and `copy` fields, keeping `A` last, and the first lookup uses the registration for `Nat` in `copy`. The result field `carrier` is then `Nat`. In either order, writing `A = U8;` fixes the shared type before any lookup. [Checked lookup in both orders](../../examples/RecordInitializers.agda)

### Inferring a record value's type

When a literal has no expected record type, check its initializers in source order. Each new field has the type inferred for its initializer. Substitute the already bound field values into that type to express it in the enclosing context. Preserve dependencies on enclosing parameters, and introduce no dependency between public fields just because one initializer used another.

In this [compile unit](../../examples/record-inference.sigmal), both occurrences of `A` in the function header refer to the first initializer.

```sigmal
{{#include ../../examples/record-inference.sigmal}}
```

The definition of `r` has no annotation. Substituting `Unary` for the local `A` gives `f` the type `Unary -> Unary`. Writing an annotation on **that binding** can instead tell the checker to retain a dependency between the public fields.

| Binding of `r` | Type of the returned record |
| --- | --- |
| `r = …;` | `&{ A : $ { 0 }; f : Unary -> Unary; }` |
| `r : &{ A : $ { 0 }; f : A -> A; } = …;` | `&{ A : $ { 0 }; f : A -> A; }` |

The [source replay](kernel-records.md#inferring-the-public-field-types) checks both rows. In each case the result fails at the other type. For example, the first interface permits a different record with `A = Bool` and the same function on `Unary`. A client of that interface cannot assume that `f` accepts values of the stored type. Binding `alias = r;` preserves the type already inferred for `r`.

The standalone literal `&{ A = Nat; x = 0; }` gives `x` its concrete type `Nat`. Against `&{ A : $ { 0 }; x : A; }`, supplying `A = U8` gives `0` the expected type `U8`. The field's type in the interface still refers to its record's own `A`.

## Comments

Comments count as whitespace between tokens. Documentation comments also supply text to documentation tools. [Comment delimiters](source-tokens.md#comments) · <span id="documentation-comments"></span>[Documentation comments](source-tokens.md#documentation-comments)

## Default formatter

The formatter preserves token boundaries, including where adjacent punctuation would change a binding or a comment fence. [Default formatter](source-tokens.md#default-formatter) · <span id="formatting-comments"></span>[Formatting comments](source-tokens.md#formatting-comments)
