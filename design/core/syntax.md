# Surface syntax

A compile unit is an expression with local bindings. Names are case-sensitive. A bare alphanumeric identifier starts with a letter or underscore and can continue with letters, digits, and underscores. Only the single, unquoted `_` has the special uses described below. Symbolic names such as `+` are identifiers too. Unquoted tokens such as `=` and `->` have reserved grammatical roles. There are no reserved alphanumeric keywords.

## Symbolic identifiers

A maximal run of ordinary symbol characters forms a single identifier token. The ordinary symbol alphabet includes `+`, `-`, `!`, `~`, `<`, `>`, `[`, and `]`. For example, `!`, `!!`, and `!~` are three distinct names. Likewise, `<<`, `>>`, and `<>` are each single identifiers. Tokenization is independent of which names are in scope.

Both `<` and `>` can be bound to any value. For example, `> = greater;` binds `>` to `greater`, and `> x y` applies that binding. In `A->B` the lexer reads `->` as one function arrow. Likewise, `True=>1` contains the single match-arm arrow `=>`.

Each square bracket can be bound on its own. `[]` is a third identifier with its own binding. In `[x]`, the lexer emits three identifiers (`[`, `x`, `]`), which the parser reads as ordinary application.

`+` can be bound to any value. This compile unit evaluates to `3`.

```sigmal
+ = 3;
+
```

When `+` is bound to a function, `+ x y` applies it by ordinary prefix application. Symbolic names have no infix precedence. With `! = Not;`, write `! (! x)` to apply `Not` twice. The expression `!! x` looks up `!!` and applies it once. If `!!` has no binding, the name lookup fails. A binding such as `~ = !!;` makes `~` refer to the same value as `!!`.

At the start of a token, `-` immediately followed by a digit forms a one-character identifier. The lexer reads `-1` as `-` followed by `1`, and the parser builds the same application as for `- 1`. The binding in scope determines the operation. For example, with `- = \ (n : Nat) -> Nat = n;`, `-1` evaluates to `1`. An unbound `-` is a name error. With `- = 3;`, the application is a type error. [Binding `-` to negation](../typeclasses.md#negation)

## Quoted identifiers

A name in backticks expands to `@{ .std.core.TextSym s }`, where `s` is a string literal containing the text between the backticks. For example, `` `...` `` expands to `@{ .std.core.TextSym "..." }`. The qualified constructor comes from the resolver root even when a local binding is named `TextSym`.

The surrounding syntax determines how the symbol is used. In a binding it names the variable, in an expression it refers to the binding in scope, and after `.` it selects a field. Thus `` `count` `` and `count` refer to the same binding. Bare letter names and symbolic names follow separate token rules. Use backticks to combine them in one name, as in `` `ready?` `` or `` `read-byte` ``.

In particular, `` `->` `` is an ordinary identifier that can be bound to any value. This compile unit evaluates to `3`.

```sigmal
`->` = 3;
id = \ (n : Nat) -> Nat = n;
id `->`
```

The first line expands to `@{ .std.core.TextSym "->" } = 3;` and the call to `id @{ .std.core.TextSym "->" }`. The bare `->` in the function definition introduces the result type.

## One form for each construct

Sigmal has no macro system. Libraries express abstractions as ordinary values, including functions, types, and proofs. Importing a compile unit supplies its value. Only the language specification defines syntax and binding forms.

When several surface forms express the same construct, they must desugar to one form. Type checking and evaluation use that common form. Each shorthand has a specified expansion, including which names it binds.

| Surface notation | Expansion or interpretation |
| --- | --- |
| `A -> B` | `\ (_ : A) -> B` with a fresh, unused binder |
| `\ (x : A) (y : B) -> C` | `\ (x : A) -> \ (y : B) -> C` |
| `\ (x : A) (y : B) -> C = e` | `\ (x : A) -> (\ (y : B) -> C) = (\ (y : B) -> C = e)` |
| `f x y` | `(f x) y`, two applications |
| A bare key `k` | `@{ .std.core.TextSym "k" }` |
| `r.k` or `` r.`k` `` | `r.@{ .std.core.TextSym "k" }` |
| `r.a.b` | `(r.a).b`, with each key expanded as above |
| `.a.b` | The same two projections from the resolver-supplied root record |

Parentheses group expressions. `f (g x)` passes the result of `g x` to `f`. In `g f x` the first argument to `g` is `f`. A bare identifier in an expression refers to its lexical binding.

## Literals

The parser reads decimal, binary (`0b`), octal (`0o`), and hexadecimal (`0x`) numerals as exact whole numbers. The base determines how to read the digits. For example, `0b11110000`, `0xf0`, and `240` have the same numeric value, as do `0o777` and `511`, or `0x10` and `16`. A prefix requires at least one digit, and every digit must belong to the base. Both `0b` and `0b102` are errors.

The checker uses the expected numeric type to interpret the numeral. In `$ { 0 }`, the level expression has expected type `Nat`. In `one : Int = 0b1;`, the expected type makes the numeral an unbounded signed integer. In `byte : U8 = 0;`, the numeral denotes an eight-bit unsigned zero. A target-sized integer can likewise supply the expected type. Where the grammar admits `0` for a floating-point type, it denotes floating-point zero (positive zero for a type with signed zeros). A standalone whole-number literal defaults to `Nat`, even in a scope with a registered default type. In a call, [whole-number fallback](#whole-number-fallback) runs after inference and lexical lookup for explicit `_` arguments.

Given an integer negation dictionary `intNeg : Neg Int`, the binding `- = intNeg.neg;` makes `-1` apply integer negation to `1 : Int`. The result has the [all-ones binary expansion](type-system.md#natural-and-signed-integers). The usual [lexical binding rule for `-`](../typeclasses.md#negation) applies.

A machine-integer literal must fit its expected type. For example, `byte : U8 = 0xff;` denotes `255`, and `byte : U8 = 0x100;` is a type error. A value already typed as `Nat` requires an [explicit conversion](type-system.md#integer-conversions) to `U8` even when the value is zero.

With `-` bound to `I8` negation, `-128` is a type error. The argument `128` must fit `I8` before the function can be applied. To obtain the minimum `I8`, bind `-` to `intNeg.neg`, evaluate `-128` at `Int`, and use the checked conversion to `I8`. Its `Ok` branch carries −128.

At the start of a token, `b"` and `c"` each introduce a single literal. Whitespace keeps the prefix separate, so `b "foo"` and `c "foo"` apply the ordinary bindings `b` and `c` to a text argument. In either literal, `\xHH` consumes exactly two hexadecimal digits and contributes one byte.

- A byte string (`b"…"`) denotes the sequence of bytes in its payload. Unescaped characters must be ASCII. For example, `b"A"` and `b"\x41"` denote the same one-byte value. `b"\x01\x02\xff"` contains exactly three bytes, and `b"\x00"` contains one zero byte.
- A C string (`c"…"`) encodes unescaped characters as UTF-8. After decoding escapes, the checker rejects any zero byte in the payload, including a final `\x00`, then appends one zero byte to form the checked C-string value. Thus `c"foo"` contains `66 6F 6F 00` in hexadecimal, and `c""` contains just `00`. Taking its address for a foreign call is an [explicit FFI operation](../ffi.md#abi-contract).

## Bindings and functions

`=` binds a name and `:` introduces a type annotation. A definition ends with `;`. Two bindings in the same scope must have distinct names, including bindings introduced by desugaring. The final expression gives the value of the unit.

```sigmal
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
identity 0 Nat 3
```

The name `identity` alone denotes a function value. Applying it to a level supplies a `u` that must normalize to a concrete natural number. At level `0`, the call above returns `3`. At level `1`, `identity 1 ($ { 0 }) Nat` returns `Nat`, since `$ { 0 } : $ { 1 }` and `Nat : $ { 0 }`.

An abstraction without a body, such as `\ (x : A) -> B`, denotes a function type. Adding `= body` constructs a function of that type. Application places the argument after the function. Whitespace can be omitted when the tokens stay the same, as in `-1`. To pass the result of that application to `f`, write `f (-1)`.

### Underscores in bindings and arguments

An identifier such as `_unused_param` binds an ordinary name. It can be referenced, and binding it twice in the same scope is an error. For any parameter or local name beginning with an underscore, the linter suppresses the unused-binding warning. A quoted underscore (`` `_` ``) also names an ordinary identifier.

In a parameter list, `(_ : A)` accepts an argument of type `A` and introduces no name for it. In a block or compile unit, `_ = (expr);` checks the expression and discards its value. The parentheses are optional. This form introduces no binding or default, so several discards can appear in the same scope. As with any other trailing definition, `{ _ = 1; }` yields the unit value. Discarding a value follows the ordinary ownership rules. Discarding an effect description leaves the described effect unexecuted.

As an argument, bare `_` asks the checker to fill that position. `f x _` requests a second argument. `f x` applies `f` only to `x`.

### Lexical defaults

At a definition boundary in a block or compile unit, `_ (T) = value;` registers a default for any type `T`. The parentheses around `T` are required. The checker verifies that `value` has type `T` using the defaults already in scope, then binds it once to a fresh internal name. The registration is visible after the declaration. An inner scope can shadow it. Two defaults for definitionally equal types in the same scope are an error, including registrations under different names for the same type. The word `default` remains an ordinary identifier.

#### Resolving argument holes

1. Run [ordinary inference](type-system.md#inferring-dependent-arguments) on the whole call using all arguments and the expected result type, if any. Leave a whole-number literal’s type open whenever those constraints do not yet determine it.
2. Among unresolved `_` arguments (holes) whose expected type is known and has a visible default, select the leftmost in source order. Insert a reference to the nearest lexical default for that type, matching by [definitional equality](type-system.md#conversion-and-proofs). Return to step 1 after each insertion.
3. When no hole is eligible for lexical lookup, assign `Nat` to any whole-number literal whose type is still unconstrained. If this fixes a type, return to step 1 so the new constraint can resolve a hole or make it eligible for lookup.

Once these steps make no further progress, any remaining hole is a compile-time error. The diagnostic identifies the unresolved argument and reports its expected type if known, or which type is still undetermined. Lookup never tries registrations to guess an unknown expected type.

For example, suppose `inc : Nat -> Nat` and `b : Bool` are in scope along with `identity` from the example above.

```sigmal
_ (Nat) = 3;
_ ($ { 0 }) = Nat;
&{
    next = inc _;
    idNat = identity 0 _;
    value = identity 0 _ _;
    flag = identity 0 _ b;
}
```

The first registration supplies `3` wherever a `Nat` argument needs a default, regardless of the parameter’s name. Thus `next` is `inc 3`. The second supplies a type, so `idNat` is `identity 0 Nat`. In `value`, the first hole takes `Nat` from the default for `$ { 0 }`. Rerunning inference gives the second hole expected type `Nat`, whose default is `3`. The call elaborates to `identity 0 Nat 3`. In `flag`, the supplied argument `b` determines the missing type as `Bool` during ordinary inference.

An expected result type can also settle a hole. With only the two defaults above, `flag : Bool = identity 0 _ _;` determines `A = Bool` before lookup. The remaining argument needs a `Bool` and has no default, so the checker reports the missing `Bool` argument. Adding `_ (Bool) = False;` before the call makes it elaborate to `identity 0 Bool False` and yield `False`.

The same rule covers functions, [typeclass dictionaries](../typeclasses.md#lexical-defaults), and proofs. A proof default must supply [checked evidence](type-system.md#host-supplied-evidence). Each inserted reference follows the ordinary [ownership rules](../machine-and-memory.md#unsafe-access-and-ownership), including the restrictions on repeated use of a noncopyable value. To use an imported value as a default, register it in the importing scope. Later shadowing preserves the bindings captured by an earlier call or partial application.

#### Whole-number fallback

With no defaults in scope, `identity 0 _ 1` leaves the type of `1` open after ordinary inference. The numeral takes type `Nat`, and the next inference pass fills the hole, giving `identity 0 Nat 1`.

With `_ ($ { 0 }) = U8;` in scope, the following cases distinguish a requested type default from numeral fallback.

| Source | Outcome |
| --- | --- |
| `identity 0 _ 1` | The type hole takes the lexical default `U8`. The result is `1 : U8`. |
| `n : Int = identity 0 _ 1;` | The result annotation fixes the hole as `Int` during ordinary inference. The binding holds `1 : Int`. |
| `identity 0 _ 300` | Compile-time range error. Once the hole selects `U8`, the literal must fit its range of 0 through 255. |
| `1` | The standalone literal has type `Nat`. Only an explicit hole requests a lexical default. |

## Block expressions

A block `{ ... }` opens a lexical scope. Like a compile-unit body, it contains local definitions followed by an optional final expression. The checker passes the block’s expected type, if any, to its final expression. That expression gives the block its value. Both `{}` and `{ x = 1; }` yield the unit value.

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

Every definition must typecheck, including unused ones. Local inductives and recursive functions obey the usual [positivity and structural recursion rules](type-system.md#structural-recursion-and-induction). Returning an effect description leaves execution to its handler. Returning a closure or deferred action preserves the [borrow requirements on its captures](../machine-and-memory.md#borrows-in-deferred-computations).

**Parsing braces.** A record or wildcard pattern (`&`), inductive (`#`), universe (`$`), or symbol injection (`@`) consumes its own braces. A bare block can be an argument, so `f { x }` means `f ({ x })`. In a match scrutinee or motive, a bare `{` at the header’s delimiter depth opens the arms of the innermost pending match. Thus `^ f x { ... }` matches on `f x`, and `^ x : P { ... }` uses `P` as the motive. Parenthesize a block at that level, as in `^ f ({ x }) { ... }` or `^ x : ({ P }) { ... }`. An arm result can start directly with a block.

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

Inside an inductive definition, the shorthand declaration `True;` gives the same nullary constructor as `True : Bool;` in this example. For a constructor with fields, `Some(x : A);` abbreviates `Some : \ (x : A) -> Option A;` in a definition of `Option A`. Indexed constructors can give their result index explicitly, as in `Vec`. A match arm uses `=>` between its pattern and its result. An indexed match may omit an arm when its constructor is [impossible at the scrutinee’s indices](type-system.md#coverage-for-indexed-matches). Omitting the motive in a non-dependent match uses the constant family returning the match's result type.

## Comments

Outside strings, quoted identifiers, and comments, the lexer reads a run of consecutive colons as a whole. A single `:` retains its grammatical role. A run of two or more starts a comment, even when it touches the preceding token. Each comment counts as whitespace between tokens.

- **Line comment.** Unless the run is immediately followed by `[`, the comment extends to the end of the line or the end of input. Exactly three colons introduce a documentation line. Other runs of two or more introduce ordinary line comments. Both `:::note` and `::: note` are doc comments. In `:: [note]`, the bracket belongs to the ordinary line comment’s text.
- **Block comment.** An immediate `[` opens a block. After exactly two colons, the lexer recognizes `::[[` before `::[`. The double bracket opens a documentation block. Every other block uses a single opening bracket, including `:::[` with its three-colon fence.
- **Closing fence.** An ordinary block ends at the first `]` immediately followed by a full run of exactly the opening number of colons. A documentation block ends at the first `]]` immediately followed by a full run of exactly two colons. Other text is literal, including apparent openers. Blocks can span lines, and reaching the end of input before the closing fence is a syntax error.

This three-colon block contains a two-colon closing fence.

```sigmal
:::[
    A two-colon block ends with ]::.
]:::
```

### Documentation comments

Documentation tools retain the text and source location of each doc comment. The parser treats it as whitespace, and it has no effect on type checking or evaluation. A doc block can quote the ordinary closing fence `]::` in its text.

```sigmal
::[[
    The read returns the byte at the given offset.
]]::
```

### Default formatter

Parsers accept compact comment spellings. The default formatter must put a space between code and an adjacent comment on the same line. It must put a space after the opening colons of a nonempty line comment. In a nonempty block comment, it must separate the text from both fences with a space or a line break. The formatter preserves the comment kind and keeps each block delimiter intact. In an ordinary block whose text begins with `[`, the space in `::[ [example] ]::` keeps that bracket in the text. Empty comments need no padding.

| Accepted input | Default formatter output |
| --- | --- |
| `port : Nat = 8080;::fallback port` | `port : Nat = 8080; :: fallback port` |
| `f::[note]::x` | `f ::[ note ]:: x` |
| `:: [already a line comment]` | `:: [already a line comment]` |
| `:::note` | `::: note` |
| `::[[note]]::` | `::[[ note ]]::` |
