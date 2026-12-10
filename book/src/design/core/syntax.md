# Surface syntax

A compile unit is an expression with local bindings. Names are case-sensitive. Bare alphanumeric identifiers follow the Unicode rule below. Only the single, unquoted `_` has the special uses described below. Symbolic names such as `+` are identifiers too. Unquoted tokens such as `=` and `->` have reserved grammatical roles. There are no reserved alphanumeric keywords.

## Source text and bare names

A source unit is a sequence of Unicode scalar values. The standard byte encoding is UTF-8, independent of the host locale and filesystem. A resolver may also supply decoded scalars. Reject malformed UTF-8 anywhere in the unit, including in a comment or quoted name. Ignore one U+FEFF if it is the first scalar of the unit (UTF-8 bytes `EF BB BF`). Apply this rule once per unit, including when the resolver supplies decoded text. [UTF-8 encoding](https://www.rfc-editor.org/rfc/rfc3629.html#section-4)

Chunk boundaries have no lexical meaning. In `f::[µ]::x`, a split between the bytes `C2 B5` of `µ` or between the two closing colons gives the same two name tokens `f` and `x`. An incomplete multibyte sequence at the end of the unit is an encoding error. So are the bytes `C0 AF` inside the comment.

Between tokens, whitespace is exactly the Unicode 17.0.0 `White_Space` property. For example, U+00A0 (no-break space) and U+2028 (line separator) both separate `f` from `x` in an application. CR, LF, and a CR LF pair are the line endings that terminate a line comment. The pair counts as one line ending even across chunks. U+0085, U+2028, and U+2029 inside a line comment belong to its text. [Unicode 17 whitespace data](https://www.unicode.org/Public/17.0.0/ucd/PropList.txt)

The grammar uses the resulting token stream for grouping and statement boundaries. Whitespace can separate two tokens, and a line ending can terminate a line comment. Indentation and newlines do not open scopes or insert semicolons. For example, the two tokens in `f x` still form one application when `x` starts on the next line.

A second initial U+FEFF, or one encountered between tokens, is a lexical error. A U+FEFF inside a text literal, quoted identifier, or comment is part of its contents.

The [standard library uses ASCII names](../compile-units.md#ascii-names-in-the-standard-library). The source language also admits Unicode identifiers.

The first source profile uses the Unicode 17.0.0 identifier properties. A bare alphanumeric name starts with an `XID_Start` scalar or U+005F (underscore). Subsequent scalars must have the `XID_Continue` property. Consume the longest such run and preserve its scalars exactly. The single unquoted `_` still has its contextual uses. The lexer can recognize both a precomposed `é` and `e` followed by U+0301 as names. They denote distinct keys. U+0301 alone cannot begin a bare alphanumeric identifier. [Unicode identifier properties](https://www.unicode.org/reports/tr31/tr31-43.html) · [Versioned property data](https://www.unicode.org/Public/17.0.0/ucd/DerivedCoreProperties.txt) · [Symbol identity](type-system.md#text-derived-symbol-identity)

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

### Classifying a symbolic run

The first profile's ASCII ordinary-symbol characters are shown below. A space in this display separates characters.

```text
! # $ % & ' * + - / < = > ? @ [ ] ^ | ~
```

Also admit scalars in the Unicode 17.0.0 general categories `Sm`, `Sc`, `Sk`, and `So`. Identifier characters and delimiters retain priority. A scalar in `XID_Continue` remains subject to the alphanumeric rule, and quote, punctuation, comment, and grouping delimiters keep their specified roles. For example, `≤`, `⊕`, and `→` are ordinary identifiers, and `⊕≤` is one ordinary run. The single scalar `→` is distinct from the ASCII function arrow. The standalone sigils `&`, `#`, `$`, and `@` introduce their specified brace forms when followed by a brace. [Unicode general categories](https://www.unicode.org/Public/17.0.0/ucd/extracted/DerivedGeneralCategory.txt)

For example, U+2118 (`℘`) is both a mathematical symbol and an `XID_Start` character. Thus `a℘b` is one alphanumeric name, while `+℘b` gives the symbolic name `+` followed by the alphanumeric name `℘b`. U+FE0F (variation selector-16) is an `XID_Continue` character. It can continue a name such as `x`, but it cannot start a token after the symbolic name U+2665 (`♥`). To name the two-scalar sequence U+2665 U+FE0F, quote the whole name. [Unicode 17 identifier data](https://www.unicode.org/Public/17.0.0/ucd/DerivedCoreProperties.txt) · [Unicode 17 general categories](https://www.unicode.org/Public/17.0.0/ucd/extracted/DerivedGeneralCategory.txt)

Scan the maximal run first. `=`, `->`, and `=>` are reserved only when the whole run has exactly that spelling. The ordinary symbol alphabet includes `=` as a constituent of longer names. The exact unquoted `^` starts a match in an expression. Use the quoted identifier to refer to a function named `^`. The name `^^` needs no quotation. A token following an alphanumeric identifier starts its own run.

| Input | Tokens |
| --- | --- |
| `x=1` | name `x`, binding `=`, numeral `1` |
| `a>=b` | name `a`, name `>=`, name `b` |
| `A->B` | name `A`, function arrow, name `B` |
| `A->>B` | name `A`, name `->>`, name `B` |
| `x==y` | name `x`, name `==`, name `y` |
| `x!-1` | name `x`, name `!-`, numeral `1` |
| `x=-1` | name `x`, name `=-`, numeral `1` |
| `x= -1` | name `x`, binding `=`, name `-`, numeral `1` |
| `-1` | name `-`, numeral `1` |
| `^^ x` | name `^^`, name `x` |

The ordinary characters also include `%`, `&`, `*`, and `/`. For `&`, the following brace in a record or binding pattern has its existing grammatical role. Thus writing `x=&{ a=1; }` produces the name `=&`. A definition whose initializer is a record needs a token boundary after `=`, as in `x= &{ a=1; }`. The default formatter can add spaces while preserving the tokens.

## Quoted identifiers

A name in backticks expands to `@{ .std.core.TextSym s }`, where `s` is the text value decoded from the quoted name. The expansion passes that value directly to `TextSym`. Read [escapes](#escapes-and-line-endings) once, while scanning the name. For example, `` `...` `` expands to `@{ .std.core.TextSym "..." }`. The qualified constructor comes from the resolver root even when a local binding is named `TextSym`.

The surrounding syntax determines how the symbol is used. In a binding it names the variable, in an expression it refers to the binding in scope, and after `.` it selects a field. Thus `` `count` `` and `count` refer to the same binding. Bare letter names and symbolic names follow separate token rules. Use backticks to combine them in one name, as in `` `ready?` `` or `` `read-byte` ``.

In particular, `` `->` `` is an ordinary identifier that can be bound to any value. This compile unit evaluates to `3`.

```sigmal
`->` = 3;
id = \ (n : Nat) -> Nat = n;
id `->`
```

The first line expands to `@{ .std.core.TextSym "->" } = 3;` and the call to `id @{ .std.core.TextSym "->" }`. The bare `->` in the function definition introduces the result type.

The following compile unit returns `7`. The field key contains five scalars. The double quote and the two colons are part of its name.

```sigmal
r = &{ `a"::b` = 7; };
r.`a"::b`
```

## One form for each construct

Sigmal has no macro system. Libraries express abstractions as ordinary values, including functions, types, and proofs. Importing a compile unit supplies its value. Only the language specification defines syntax and binding forms.

When several surface forms express the same construct, they must desugar to one form. Type checking and evaluation use that common form. Each shorthand has a specified expansion, including which names it binds.

| Surface notation | Expansion or interpretation |
| --- | --- |
| `A -> B` | `\ (_ : A) -> B` with a fresh, unused binder |
| `\ (x : A) (y : B) -> C` | `\ (x : A) -> \ (y : B) -> C` |
| `\ (x : A) (y : B) -> C = e` | `\ (x : A) -> (\ (y : B) -> C) = (\ (y : B) -> C = e)` |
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

### Numeral tokens

A numeral starts with an ASCII digit. The prefixes `0b`, `0o`, and `0x` select binary, octal, and hexadecimal. Every other numeral starts in decimal. A digit sequence contains at least one digit valid for its base. Hex digits include `a` through `f` and `A` through `F`. A single underscore may separate two digits in the same sequence. Ignore the underscores when computing the value. Leading zeros leave the base unchanged.

Reject a numeral if the next scalar has the `XID_Continue` property and the grammar cannot consume it. In `f 42ms`, the joined suffix makes the numeral malformed. In `f 42 ms`, the call has two arguments. An identifier that starts with a letter can contain digits, as in `x42`. [Identifier properties](#source-text-and-bare-names)

| Source | Interpretation |
| --- | --- |
| `0b1111_0000`, `0xF0`, `240` | Whole number 240. |
| `0o777`, `511` | Whole number 511. |
| `010`, `1_0` | Decimal ten. |
| `0xCA_FE` | Hexadecimal CAFE, or 51966. |
| `0b`, `0b102`, `0X10`, `0xfacez` | Malformed numeral. |
| `1__0`, `1_`, `0x_ff`, `0b1_2` | Misplaced separator or invalid digit. |

A decimal point belongs to a numeral only when it follows the decimal integer part and the next scalar is an ASCII digit. Thus `1.0` is a decimal literal. In `1.size` and `1._0`, the dot starts a projection, which then needs an operand with that field. In `1 . 0`, `0x1.0`, and `1.0.1`, the parser finds a bare numeral where the projection needs a key. All three are syntax errors. Use `r.@{ NatSym 0 }` for a [numeric field key](type-system.md#other-symbol-constructors). A formatter must preserve the dot inside `1.0`.

A decimal integer part or fractional part may be followed immediately by `e` or `E`, an optional ASCII `+` or `-`, and a decimal digit sequence. For example, `1e3`, `1.25E-2`, and `1e+1_0` are single tokens. `1e`, `1e+`, and `1e_3` are malformed. A radix-prefixed whole number takes no exponent. In `0x1e+3`, `e` is a hex digit and `+` starts a new token. A leading sign always remains outside the numeral, so `-1e-3` applies the ordinary binding `-` to `1e-3`.

### Exact decimals and floating-point rounding

A spelling with a decimal point or exponent is a decimal literal. Read its significand digits as one nonnegative integer *m*, omitting the point and underscores. Let *f* count the digits after the point and let *e* be the signed decimal exponent. Each defaults to zero when absent. The exact value is *m* × 10<sup>*e* − *f*</sup>. Thus `1.25`, `01.250`, and `125e-2` all denote 5/4. Read the significand and exponent independently of the host word size.

Without an expected type, a decimal literal gives an exact rational value. Write `Rat` here for the profile’s rational type. At `Rat`, all spellings elaborate to the rational with the reduced numerator and positive denominator, with `0/1` for zero. For example, `0.1` gives `1/10` and `1e3` gives `1000/1`. A whole-number literal checked at `Rat` gives its magnitude over one. These fractions describe values. `/` in source keeps its ordinary lexical binding.

At an expected integer type, check integrality before range. `n : Nat = 2.0;` binds two, and `$ { 1e3 }` denotes `$ { 1000 }`. `n : Nat = 2.5;` fails because the reduced denominator is two. `b : U8 = 256.0;` fails the range check. These rules interpret source literals. Once `q = 2.0;` has inferred `Rat`, using `q` as a `Nat` requires a separate conversion.

At an expected IEEE binary32 or binary64 type, round the exact value directly to that format, to nearest with ties to an even significand. Include subnormals. Exact zero and positive values rounded to zero give positive zero. If rounding would give infinity, report literal overflow at that type. The expected format fixes the result regardless of host precision or runtime rounding mode. These rules also apply to a whole-number literal checked at a floating-point type. [IEEE rounding in the WebAssembly specification](https://www.w3.org/TR/wasm-core-1/#rounding)

For `-0.0`, the binding of `-` determines how its argument checks. If it denotes IEEE binary32 negation, the literal checks at binary32 as positive zero and the call produces negative zero. If it denotes rational negation, the result is the single rational zero.

| Source | Expected format | Result (hexadecimal bits) |
| --- | --- | --- |
| `0.1` | binary32 | `3dcccccd` |
| `0.1` | binary64 | `3fb999999999999a` |
| `1.000000059604644775390625` | binary32 | `3f800000` (tie at 1 + 2⁻²⁴) |
| `1.000000059604644775390626` | binary32 | `3f800001` (just above the tie) |
| `1e-45` | binary32 | `00000001` (smallest positive subnormal) |
| `1e-46` | binary32 | `00000000` |
| `3.4028235e38` | binary32 | `7f7fffff` (largest finite value) |
| `3.4028236e38` | binary32 | Literal overflow. |

The two literals near 1 round to the same binary64 value. Narrowing that intermediate value to binary32 would give `3f800000` for both. A checker must preserve the distinction in the last decimal place when the expected format is binary32.

### Checking a whole number

The checker uses the expected numeric type to interpret the numeral. In `$ { 0 }`, the level expression has expected type `Nat`. In `one : Int = 0b1;`, the expected type makes the numeral an unbounded signed integer. In `byte : U8 = 0;`, the numeral denotes an eight-bit unsigned zero. A target-sized integer can likewise supply the expected type. At binary32 or binary64, `0` gives positive zero. A standalone whole-number literal defaults to `Nat`, even in a scope with a registered default type. In a call, [numeric fallback](#resolving-argument-holes) runs after inference and lexical lookup for explicit `_` arguments.

Given an integer negation dictionary `intNeg : Neg Int`, the binding `- = intNeg.neg;` makes `-1` apply integer negation to `1 : Int`. The result has the [all-ones binary expansion](type-system.md#natural-and-signed-integers). The usual [lexical binding rule for `-`](../typeclasses.md#negation) applies.

A machine-integer literal must fit its expected type. For example, `byte : U8 = 0xff;` denotes `255`, and `byte : U8 = 0x100;` is a type error. A value already typed as `Nat` requires an [explicit conversion](type-system.md#integer-conversions) to `U8` even when the value is zero.

Read the magnitude exactly before checking the expected type. `0x10000000000000000` and `18446744073709551616` denote the same `Nat` (2⁶⁴), including on a 32-bit target. Both fit `Int`. Both exceed the range of an unsigned 64-bit integer. A wrapping or saturating operation can act only on operands that have already passed this check. A checker that exhausts its resources can report an [incomplete check](kernel.md#conversion-in-this-fragment). Truncating the magnitude would change the judgment.

Universe levels use the same exact arithmetic. In this declaration the hexadecimal level is 2⁶⁴ − 1. Its successor in the type annotation is 2⁶⁴. [Finite universe rule](kernel.md#checking-rules)

```sigmal
u : $ { 18446744073709551616 } = $ { 0xffffffffffffffff };
u
```

With `-` bound to `I8` negation, `-128` is a type error. The argument `128` must fit `I8` before the function can be applied. To obtain the minimum `I8`, bind `-` to `intNeg.neg`, evaluate `-128` at `Int`, and use the checked conversion to `I8`. Its `Ok` branch carries −128.

### Recognizing the expected carrier

The elaborator compares the expected type with supported numeric types using kernel conversion. The local spelling of a type name cannot change a literal's meaning. For example, with the standard byte type in scope, `Octet = U8; n : Octet = 0xff;` binds `n` to 255. Setting `n : Octet = 0x100;` fails the range check. If a local binding called `U8` instead denotes `Bool`, a numeral checked against that binding needs a Boolean value and fails. No equality or arithmetic dictionary can give a numeric literal an unrelated type.

A literal checked at a rigid type parameter still needs a supported carrier. For example, `\ (A : $ { 0 }) -> A = 0.5` cannot return a value for every `A`. The caller can instead supply a conversion function whose result has type `A`.

At expected type `Nat`, the resulting core numeral obeys the [zero and successor equations](kernel-inductives.md#natural-numbers). At expected type `Int`, an unsigned source magnitude denotes the same nonnegative mathematical integer. A negative `Int` arises from an ordinary operation, such as the selected negation function. For canonical integer comparison, classify a nonnegative value by its magnitude and a negative value by the natural number one less than its absolute value. The latter payload is zero for −1. This finite comparison respects the [2-adic description](type-system.md#natural-and-signed-integers) and works without a machine word size.

### Literal contents

A text literal has type `Text`, a finite sequence of Unicode scalars. A byte literal has type `ByteString`, a finite immutable sequence of bytes. A C-string literal has type `CString`, whose byte sequence ends in a single NUL and has no earlier NUL. Length is part of the value. For example, `b"A"` and `b"AB"` both check at `ByteString`, and `c""` and `c"AB"` both check at `CString`. These are pure values on every target. Obtaining a length-indexed vector or a pointer into target memory requires an explicit operation. [Collection types](../collections.md)

At the start of a token, `b"` and `c"` each introduce a single literal. Whitespace keeps the prefix separate, so `b "foo"` and `c "foo"` apply the ordinary bindings `b` and `c` to a text argument. A comment also separates the tokens. In `b::[note]::"A"`, the name `b` is followed by the text argument `"A"`.

- A byte string (`b"…"`) denotes the sequence of bytes in its payload. Unescaped characters must be ASCII. For example, `b"A"` and `b"\x41"` denote the same one-byte value. `b"\x01\x02\xff"` contains exactly three bytes, and `b"\x00"` contains one zero byte.
- A C string (`c"…"`) encodes unescaped characters as UTF-8. After decoding escapes, the checker rejects any zero byte in the payload, including a final `\x00`, then appends one zero byte to form the checked C-string value. Thus `c"foo"` contains `66 6F 6F 00` in hexadecimal, and `c""` contains just `00`. Taking its address for a foreign call is an [explicit FFI operation](../ffi.md#abi-contract).

### Escapes and line endings

Double quotes delimit text, byte strings, and C strings. Backticks delimit quoted identifiers. Scan up to the next unescaped closing delimiter. A backslash starts an escape from the table. An unknown escape, a missing closing delimiter, or an escape cut short at the end of input is a lexical error.

| Spelling | Where it is accepted | Decoded value |
| --- | --- | --- |
| `\\` | All four forms | One backslash. |
| `\n`, `\r`, `\t`, `\0` | All four forms | LF, CR, tab, or NUL. A NUL in a C-string payload fails the subsequent check. |
| `\"` | Double-quoted forms | One double quote. |
| `` \` `` | Backtick names | One backtick. |
| `\xHH` | Byte and C strings | One byte from two ASCII hex digits. |
| `\u{H…}` | Text, backtick names, and C strings | One Unicode scalar. In a C string, append its UTF-8 bytes. |

In `\xHH` and `\u{…}`, a hex digit is an ASCII `0`–`9`, `a`–`f`, or `A`–`F`. A scalar escape requires one to six digits inside its braces. Leading zeros count toward the limit. Reject a value in `D800`–`DFFF` or above `10FFFF`. For example, `\u{000041}` denotes `A`. The spellings `\u{}`, `\u{0000041}`, `\u{d800}`, `\u{110000}`, and `\u{4_1}` are lexical errors. A pair of surrogate escapes cannot encode a supplementary scalar. Write that scalar directly or use one escape such as `\u{1f600}`. [Unicode scalar values](https://www.unicode.org/glossary/#unicode_scalar_value)

Decode each escape once. For example, `"\u{5c}n"` contains a backslash and the letter `n`. The produced backslash cannot introduce another escape. Similarly, `"\u{22}"` contains a double quote. It takes the closing quote in the source to end the literal.

Raw CR and LF are payload in all four forms. A raw CR LF pair occupies one source line ending and contributes two scalars, or bytes `0D 0A` in byte and C strings. Preserve this distinction when the resolver supplies decoded text or splits a chunk between CR and LF. A backslash followed by a physical line ending is an unknown escape. The formatter must preserve the decoded value of each string and the key of each quoted name.

| Source | Value |
| --- | --- |
| `""` | Empty text. |
| `b""` | Zero bytes. |
| `c""` | One byte, `00`. |
| `"é"` with U+00E9 in the source | One scalar, U+00E9. |
| `b"\x4142"` | Bytes `41 34 32`. Only `41` belongs to the escape. |
| `b"é"` | Lexical error because the unescaped scalar is outside ASCII. |
| `b"\u{41}"`, `"\x41"` | Lexical errors. Write `b"\x41"` for the byte or `"\u{41}"` for the scalar. |
| `c"é"` with U+00E9 in the source | Bytes `C3 A9 00`. |
| `c"\u{e9}"` | Bytes `C3 A9 00`. |
| `c"\xe9"` | Bytes `E9 00`. |
| `c"\xff"` | Bytes `FF 00`. The escape contributes its specified byte directly. |
| `c"\xc0\xaf"` | Bytes `C0 AF 00`. The source spelling is ASCII, and the two payload bytes need no UTF-8 decoding. |
| `c"\x00"` | Rejected because the decoded payload contains zero. |

Byte-array symbol construction preserves the complete payload, including a zero byte and the empty sequence. A C-string terminator belongs to the C-string value. Converting between those two values needs an explicit operation specifying whether it includes the terminator. [Symbol constructors](type-system.md#other-symbol-constructors)

## Bindings and functions

`=` binds a name and `:` introduces a type annotation. A definition ends with `;`. Two bindings in the same scope must have distinct names, including bindings introduced by desugaring. The final expression gives the value of the unit.

```sigmal
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
identity 0 Nat 3
```

The name `identity` alone denotes a function value. A generic caller can [forward a static level expression](kernel-records.md#forwarding-a-stored-level) and a carrier checked at that level. An application at a particular finite level requires conversion to the specified numeral. At level `0`, the call above returns `3`. At level `1`, `identity 1 ($ { 0 }) Nat` returns `Nat`, since `$ { 0 } : $ { 1 }` and `Nat : $ { 0 }`.

An abstraction without a body, such as `\ (x : A) -> B`, denotes a function type. Adding `= body` constructs a function of that type. Application places the argument after the function. Whitespace can be omitted when the tokens stay the same, as in `-1`. To pass the result of that application to `f`, write `f (-1)`.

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

At a definition boundary in a block or compile unit, `_ (T) = value;` registers a default for any type `T`. The parentheses around `T` are required. The checker verifies that `value` has type `T` using the defaults already in scope, then binds it once to a fresh internal name. The registration is visible after the declaration. An inner scope can shadow it. Reject a new registration if its type is definitionally equal, at that declaration, to one already registered in the same scope. This includes two names for the same type. The word `default` remains an ordinary identifier.

#### Resolving argument holes

1. Run [ordinary inference](type-system.md#inferring-dependent-arguments) on the whole call using all arguments and the expected result type, if any. Leave a numeric literal’s type open whenever those constraints do not yet determine it.
2. Among unresolved `_` arguments whose expected type is known and has at least one matching registration, select the leftmost hole in source order. Match by [definitional equality](type-system.md#conversion-and-proofs) at the hole. Search scopes from inner to outer and stop at the first scope with a match. If exactly one registration matches there, insert a reference to it and return to step 1. If several match there, report an ambiguity at the hole and identify the matching declarations.
3. When no hole is eligible for lexical lookup, group literals whose carrier is the same unresolved type variable after ordinary inference. Choose `Rat` for a group containing any decimal-point or exponent spelling, and `Nat` for a group containing only whole-number spellings. Apply this rule to each unconstrained group independently. Return to step 1 after filling the carrier types so that the new constraints reach any remaining holes.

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

An expected result type can also settle a hole. With only the two defaults above, `flag : Bool = identity 0 _ _;` determines `A = Bool` before lookup. The remaining argument needs a `Bool` and has no default, so the checker reports the missing `Bool` argument. Adding `_ (Bool) = Bool.False;` before the call makes it elaborate to `identity 0 Bool Bool.False` and return the `False` constructor.

The same rule covers functions, [typeclass dictionaries](../typeclasses.md#lexical-defaults), and proofs. A proof default must supply [checked evidence](type-system.md#host-supplied-evidence). Each inserted reference follows the ordinary [ownership rules](../ownership.md#what-a-safe-interface-must-preserve), including the restrictions on repeated use of a noncopyable value. To use an imported value as a default, register it in the importing scope. Later shadowing preserves the bindings captured by an earlier call or partial application.

#### Defaults under type parameters

Check registrations and holes in a generic function with its parameters in scope. A bound type parameter is a known, rigid type. A registration for `A` can fill a hole of type `A` there. A registration for `Nat` alone cannot fill it, even if a later caller supplies `Nat` for `A`. Use a registration only when conversion establishes a match without assigning an inference variable. A variable discarded by reduction does not prevent a match.

```sigmal
pickBoth = \ (A : $ { 0 }) (B : $ { 0 }) (a : A) (b : B)
             -> &{ first : A; second : B; } = {
    _ (A) = a;
    _ (B) = b;
    &{ first = identity 0 A _; second = identity 0 B _; }
};
pickBoth Nat Nat 11 22
```

The two registration types are distinct while checking the body. The first hole selects the binding for `a` and the second selects the binding for `b`. Specialization substitutes into these checked references. The call returns `&{ first = 11; second = 22; }`. Repeating the duplicate-registration check after substitution would reject this valid call. If a consumer instead writes `pickBoth Nat Nat _ 22` with `_ (Nat) = 99;` in scope, its own hole supplies 99 for `a`, so the first field is 99.

Duplicate detection still uses conversion. For example, if `Marker = \ (T : $ { 0 }) -> $ { 0 } = Nat;`, then `Marker A` and `Marker B` both reduce to `Nat` in the generic body. Registering defaults for both in one scope is a duplicate at the second declaration. Merely having a proof of equality in scope does not add a conversion rule.

#### When a match arm makes defaults ambiguous

Suppose a function takes `n, m : Nat`, freely reusable vectors `xs : Vec Nat n` and `ys : Vec Nat m`, and a proof `p : Eq Nat n m`. It registers `_ (Vec Nat n) = xs;` and `_ (Vec Nat m) = ys;` in the same scope. Both registrations check there. In the `Refl` arm of a match on `p`, the length `m` refines to `n`. A new hole sees both registrations at the same type.

| Expression in the `Refl` arm | Outcome |
| --- | --- |
| `identity 0 (Vec Nat n) _` | Report ambiguity at `_` and point to both registrations. |
| `identity 0 (Vec Nat n) xs` | Return `xs`. The argument is explicit. |
| `{ _ (Vec Nat n) = ys; identity 0 (Vec Nat n) _ }` | Return `ys`. The inner scope supplies the only match consulted. |

At length one, `xs` might contain 11 and `ys` might contain 22. Source order would silently choose between different results. An arm that makes no such lookup remains valid, and entering it preserves references already resolved outside the arm.

#### Nested calls and expected types

Parentheses in an argument group its expression. They do not commit its holes or numerals before a known parameter type from the surrounding call has been applied. Propagate ordinary constraints in both directions through the application tree before looking up an eligible default. Apply each lookup at the lexical position of its hole. The leftmost rule uses the source positions of the holes, and checking restarts after an insertion. A partial application has only the arguments actually supplied.

For example, assume the universe-generic `identity` above and the bindings below.

```sigmal
takeByte = \ (x : U8) -> U8 = x;
_ ($ { 0 }) = Int;
takeByte (identity 0 _ 7)
```

The parameter of `takeByte` requires the inner result to have type `U8`. That fixes the missing type to `U8` before the default for `$ { 0 }` can be used. The argument becomes `identity 0 U8 7` and the unit returns `7 : U8`. Replacing 7 with 300 fails the range check at `U8`. With an explicitly typed binding `n : Int = identity 0 _ 7;`, the later call `takeByte n` fails because a typed integer requires an explicit conversion.

An inference variable may be solved only by a term well typed in the scope where the hole was created. After reduction, assigning a variable to itself supplies no new constraint. Assigning it to a term that still contains that variable would create a cyclic substitution and is forbidden. If the occurrence lies inside a stuck computation, retain the equation when another argument could make it reduce. A solution also cannot refer to an inner binder that would escape its scope. When both sides are rigid constructor forms, incompatible constructors fail the comparison. A stuck computation may need another argument before comparison can proceed.

For example, let `same` take a type `A : $ { 0 }` followed by two values of type `A`. In `same _ flag count` with `flag : Bool` and `count : Nat`, the argument types already conflict. No choice of a lexical default can repair them. If a necessary constraint is still stuck when inference, eligible defaults, and numeral fallback have all stopped, the call fails checking.

#### Inference at a local definition

Finish checking an ordinary local initializer before introducing its name. An annotation on the definition gives the initializer its expected type. Without an annotation, infer the initializer's type using the arguments, holes, and defaults at that definition. Later callers see that checked type. Checking the final expression of a block against an expected type can constrain a call in that expression.

For example, with no defaults in scope, `n = identity 0 _ 7;` binds `n : Nat`. A later `takeByte n` fails. Writing `n : U8 = identity 0 _ 7;` fixes the type at the definition and the call succeeds. Writing `takeByte { identity 0 _ 7 }` also succeeds because the call inside the block is its final expression. In `takeByte { n = identity 0 _ 7; n }` the initializer has already fixed `n : Nat`.

<a id="whole-number-fallback"></a>

#### Numeric literal fallback

With no defaults in scope, `identity 0 _ 1` leaves the type of `1` open after ordinary inference. The numeral takes type `Nat`, and the next inference pass fills the hole, giving `identity 0 Nat 1`.

For a function `same` taking a type and two arguments of that type, `same _ 1 0.5` and `same _ 0.5 1` both choose `Rat` when the shared type is otherwise unconstrained. `same _ 1 2` chooses `Nat`. With `_ ($ { 0 }) = U8;` in scope, `same _ 1 0.5` selects `U8` first and fails at `0.5`. Fallback cannot retry a call whose selected type rejected an argument.

With `_ ($ { 0 }) = U8;` in scope, the following cases distinguish a requested type default from numeral fallback.

| Source | Outcome |
| --- | --- |
| `identity 0 _ 1` | The type hole takes the lexical default `U8`. The result is `1 : U8`. |
| `n : Int = identity 0 _ 1;` | The result annotation fixes the hole as `Int` during ordinary inference. The binding holds `1 : Int`. |
| `identity 0 _ 300` | Compile-time range error. Once the hole selects `U8`, the literal must fit its range of 0 through 255. |
| `1` | The standalone literal has type `Nat`. Only an explicit hole requests a lexical default. |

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

Every definition must typecheck, including unused ones. Local inductives and recursive functions obey the usual [positivity and structural recursion rules](type-system.md#structural-recursion-and-induction). A [locally defined type](../compile-units.md#returning-a-locally-defined-type) can escape with its captured arguments and checked constructor interface. Returning an effect description leaves execution to its handler. Returning a closure or deferred action preserves the [borrow requirements on its captures](../machine-and-memory.md#borrows-in-deferred-computations).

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

Write the key alone for a nullary constructor. For a constructor with fields, give its patterns in field order inside parentheses, separated by commas. The count must match the constructor's field telescope. The pattern does not take the family's uniform parameters or the induction hypotheses generated by its recursor.

```sigmal
first = \ (n : Nat) (xs : Vec Nat (S n)) -> Nat = ^ xs {
    Cons(k, x, tail) => x;
};
```

Here `Cons` binds its stored length `k`, its head `x : Nat`, and its tail `tail : Vec Nat k`. Matching its result index `S k` with `S n` refines `k` to `n` in the arm. The `Nil` result index is zero, so that arm is impossible. Omitting the binder for `k` would give the wrong arity. In an equality match, `Refl` takes no pattern arguments because its type and fixed endpoint are family parameters.

Each bound name scopes over that arm's result. The same name may be used in another arm. A name bound twice in one pattern is an error. For a dependent constructor field, substitute the preceding field arguments into its type as the constructor signature requires. The [kernel branch rule](kernel-inductives.md#generating-the-branch-hypotheses) also supplies recursive hypotheses for the fields that have children. An ordinary case analysis can ignore them.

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

The wildcard evaluates its right-hand side once and binds `value` to its field projection. In this example, the body could simply be `u.value`. To select a single field under another name, write `n = u.value;`. The [wildcard binding rules](../compile-units.md#bringing-record-fields-into-scope) also apply here. A nontext key requires an explicit projection such as `n = u.@{ key };`, and a field name that already has a binding in the same scope would make the wildcard fail. Given a separately branded `OrderId` with the same public field, a caller can also project its number. Passing an `OrderId` directly to `readUser` fails at the argument. An alias of `UserId` passes. Destructuring does not retag the input or introduce a name for its brand. A function over an arbitrary `T : $ { 0 }` needs an explicit interface to get a field out of `T`. For example, it can take `get : T -> Nat` and return `get x`. Each caller supplies the accessor for its own type. A compile unit can package both together. [Passing a nominal type through a record](../compile-units.md#passing-a-nominal-type-through-a-record)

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

Outside strings, quoted identifiers, and comments, the lexer reads a run of consecutive colons as a whole. A single `:` retains its grammatical role. A run of two or more starts a comment, even when it touches the preceding token. Each comment counts as whitespace between tokens.

- **Line comment.** Unless the run is immediately followed by `[`, the comment extends up to the next CR, LF, or end of input. Exactly three colons introduce a documentation line. Other runs of two or more introduce ordinary line comments. Both `:::note` and `::: note` are doc comments. In `:: [note]`, the bracket belongs to the ordinary line comment’s text.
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

A formatter must also preserve the end of a colon run. In `x::[c]:: : T`, the run of two colons closes the block, and the next colon annotates `x`. The formatted spelling is `x ::[ c ]:: : T`. In `x::[c]:::T`, the run of three colons leaves the block unclosed at end of input. Similarly, `::[x]::::[y]::` is one block with `]::::[` in its text. A space between the two fences in `::[x]:: ::[y]::` gives two separate blocks.

In a line comment, replacing U+2028 with LF can turn the rest of the comment into code. The formatter must keep that text inside the comment.
