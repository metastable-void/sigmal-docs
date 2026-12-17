# Source literals

A numeral’s spelling determines its exact magnitude. Its expected type determines how the checker represents that value. A text, byte, or C-string literal instead selects its carrier by its opening delimiter and prefix. These rules also specify how to decode escapes in backtick names. [Quoted identifiers](source-tokens.md#quoted-identifiers) · [Checking literals in a compiled interface](kernel-literals.md)

## Numeral tokens

A numeral starts with an ASCII digit. The prefixes `0b`, `0o`, and `0x` select binary, octal, and hexadecimal. Every other numeral starts in decimal. A digit sequence contains at least one digit valid for its base. Hex digits include `a` through `f` and `A` through `F`. A single underscore may separate two digits in the same sequence. Ignore the underscores when computing the value. Leading zeros leave the base unchanged.

Reject a numeral if the next scalar has the `XID_Continue` property and the grammar cannot consume it. In `f 42ms`, the joined suffix makes the numeral malformed. In `f 42 ms`, the call has two arguments. The same test applies to [Unicode symbols that can continue a name](source-tokens.md#classifying-a-symbolic-run). Reject `42℮` as one malformed numeral. In `42⊕`, the numeral ends before `⊕`. An identifier that starts with a letter can contain digits, as in `x42`. [Identifier properties](source-tokens.md#source-text-and-bare-names)

| Source | Interpretation |
| --- | --- |
| `0b1111_0000`, `0xF0`, `240` | Whole number 240. |
| `0o777`, `511` | Whole number 511. |
| `010`, `1_0` | Decimal ten. |
| `0xCA_FE` | Hexadecimal CAFE, or 51966. |
| `0b`, `0b102`, `0X10`, `0xfacez` | Malformed numeral. |
| `1__0`, `1_`, `0x_ff`, `0b1_2` | Misplaced separator or invalid digit. |

A decimal point belongs to a numeral only when it follows the decimal integer part and the next scalar is an ASCII digit. Thus `1.0` is a decimal literal. In `1.size` and `1._0`, the dot starts a projection, which then needs an operand with that field. In `1 . 0`, `0x1.0`, and `1.0.1`, the parser finds a bare numeral where the projection needs a key. All three are syntax errors. Use `r.@{ NatSym 0 }` for a [numeric field key](symbols.md#other-symbol-constructors). A formatter must preserve the dot inside `1.0`.

A decimal integer part or fractional part may be followed immediately by `e` or `E`, an optional ASCII `+` or `-`, and a decimal digit sequence. For example, `1e3`, `1.25E-2`, and `1e+1_0` are single tokens. `1e`, `1e+`, and `1e_3` are malformed. A radix-prefixed whole number takes no exponent. In `0x1e+3`, `e` is a hex digit and `+` starts a new token. A leading sign always remains outside the numeral, so `-1e-3` applies the ordinary binding `-` to `1e-3`.

## Exact decimals and floating-point rounding

A spelling with a decimal point or exponent is a decimal literal. Read its significand digits as one nonnegative integer *m*, omitting the point and underscores. Let *f* count the digits after the point and let *e* be the signed decimal exponent. Each defaults to zero when absent. The exact value is *m* × 10<sup>*e* − *f*</sup>. Thus `1.25`, `01.250`, and `125e-2` all denote 5/4. Read the significand and exponent independently of the host word size.

Without an expected type, a decimal literal gives an exact rational value. Write `Rat` here for the profile’s rational type. At `Rat`, all spellings elaborate to the rational with the reduced numerator and positive denominator, with `0/1` for zero. For example, `0.1` gives `1/10` and `1e3` gives `1000/1`. A whole-number literal checked at `Rat` gives its magnitude over one. These fractions describe values. `/` in source keeps its ordinary lexical binding.

At an expected integer type, check integrality before range. `n : Nat = 2.0;` binds two, and `$ { 1e3 }` denotes `$ { 1000 }`. `n : Nat = 2.5;` fails because the reduced denominator is two. `b : U8 = 256.0;` fails the range check. These rules interpret source literals. Once `q = 2.0;` has inferred `Rat`, using `q` as a `Nat` requires a separate conversion.

At an expected IEEE binary32 or binary64 type, round the exact value directly to that format, to nearest with ties to an even significand. Include subnormals. Exact zero and positive values rounded to zero give positive zero. If rounding would give infinity, report literal overflow at that type. The expected format fixes the result regardless of host precision or runtime rounding mode. These rules also apply to a whole-number literal checked at a floating-point type. [IEEE rounding in the WebAssembly specification](https://www.w3.org/TR/wasm-core-1/#rounding) The [binary32 interface example](kernel-literals.md#floating-point-conversion) compares rounding a hexadecimal source numeral with reinterpreting the same digits as bits.

For `-0.0`, the binding of `-` determines how its argument checks. If it denotes IEEE binary32 negation, the literal checks at binary32 as positive zero and the call produces negative zero. If it denotes [ordinary rational negation](kernel-literals.md#negating-a-checked-rational), the result is the single rational zero.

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

An implementation can <span id="rounding-by-integer-comparison"></span>[round by comparing integers](decimal-rounding.md#rounding-by-integer-comparison). The <span id="rounding-at-the-limits-of-a-format"></span>[boundary cases](decimal-rounding.md#rounding-at-the-limits-of-a-format) cover zero, subnormals, and overflow. For a long input, the reader can <span id="exponents-beyond-a-machine-word"></span>[cap the exponent after locating the first nonzero digit](decimal-rounding.md#exponents-beyond-a-machine-word) and <span id="how-many-decimal-digits-must-rounding-retain"></span>[retain a bounded prefix](decimal-rounding.md#how-many-decimal-digits-must-rounding-retain) for a known floating-point format.

### Why equivalent decimals give the same rational

At expected type `Rat`, the spellings `0.2`, `0.20`, and `2e-1` all yield numerator 1 and denominator 5. Once the digits and exponent have been read, each spelling gives a nonnegative numerator `a` and a positive denominator `b`. For significand `m`, fractional digit count `f`, and signed exponent `e`, one such pair is `a = m × 10^max(e, 0)` and `b = 10^(f + max(−e, 0))`. An implementation can cancel powers of ten earlier. Compute the greatest common divisor `g` of the pair. Since `b` is positive and `g` divides it, `g` is positive. Divide both numbers by `g` to obtain `u, v`. Then `a = g × u`, `b = g × v`, and `v` is positive. If `d` divides both quotients, `g × d` divides both original numbers and hence divides `g`. Cancelling the positive factor `g` shows that `d` divides 1. The pair therefore passes the interface’s [coprimality check](kernel-literals.md#rational-examples).

For two reduced pairs `u/v` and `x/y` with equal cross products, `v` divides both `y × u` and `y × v`. Their greatest common divisor is `y` because `u, v` are coprime. Hence `v` divides `y`. Exchanging the pairs gives the reverse divisibility. The positive denominators are equal, and cancelling them gives equal numerators. This argument also applies to a zero numerator.

The [Agda fixture](../../examples/RationalReduction.agda) constructs both quotients and proves that any two pairs with equal cross products and positive denominators reduce to the same pair. Applying the ordinary decoder to those equal inputs gives the same checked rational, including its canonicality witness. Appending a zero to a decimal’s fractional part multiplies both raw numbers by ten and preserves this result. The [rational client](kernel-literals.md#reading-the-rational-client-from-source) uses this calculation to pass both `0.5` and `0.50` to a function expecting `p.Rat`. A leading `-` still applies the lexical binding to the resulting literal.

## Checking a whole number

The checker uses the expected numeric type to interpret the numeral. In `$ { 0 }`, the level expression has expected type `Nat`. In `one : Int = 0b1;`, the expected type makes the numeral an unbounded signed integer. In `byte : U8 = 0;`, the numeral denotes an eight-bit unsigned zero. A target-sized integer can likewise supply the expected type. At binary32 or binary64, `0` gives positive zero. A standalone whole-number literal defaults to `Nat`, even in a scope with a registered default type. In a call, [numeric fallback](lexical-defaults.md#resolving-argument-holes) runs after inference and lexical lookup for explicit `_` arguments.

Given an integer negation dictionary `intNeg : Neg Int`, the binding `- = intNeg.neg;` makes `-1` apply integer negation to `1 : Int`. The result has the [all-ones binary expansion](numbers.md#natural-and-signed-integers). The usual [lexical binding rule for `-`](../typeclasses.md#negation) applies.

A machine-integer literal must fit its expected type. For example, `byte : U8 = 0xff;` denotes `255`, and `byte : U8 = 0x100;` is a type error. A value already typed as `Nat` requires an [explicit conversion](numbers.md#integer-conversions) to `U8` even when the value is zero.

Read the magnitude exactly before checking the expected type. `0x10000000000000000` and `18446744073709551616` denote the same `Nat` (2⁶⁴), including on a 32-bit target. Both fit `Int`. Both exceed the range of an unsigned 64-bit integer. A wrapping or saturating operation can act only on operands that have already passed this check. A checker that exhausts its resources can report an [incomplete check](kernel.md#conversion-in-this-fragment). Truncating the magnitude would change the judgment.

Universe levels use the same exact arithmetic. In this declaration the hexadecimal level is 2⁶⁴ − 1. Its successor in the type annotation is 2⁶⁴. [Finite universe rule](kernel.md#checking-rules)

```sigmal
{{#include ../../examples/wide-universe.sigmal}}
```

The [Rust checker](kernel.md#checking-the-identity-proof-in-rust) reads this [unit](../../examples/wide-universe.sigmal) and checks its result against `$ { 0x10000000000000000 }`. The [Agda replay](../../examples/check-identity-source.sh) applies the typing rules for a local definition, universes and variables directly to the resolved term. The [bare Wasm test](../embedded-backend-tests.md#checking-a-proof-without-a-backend) also checks the binding on a 32-bit target.

With `-` bound to `I8` negation, `-128` is a type error. The argument `128` must fit `I8` before the function can be applied. To obtain the minimum `I8`, bind `-` to `intNeg.neg`, evaluate `-128` at `Int`, and use the checked conversion to `I8`. Its `Ok` branch carries −128. If you already have the bits, the [prototype](../running-compiler.md#adding-signed-bytes) also accepts `.machine.fromBitsI8 0x80`.

<a id="whole-numerals-in-the-source-readers"></a>

### Reading a numeral at an expected integer type

The [shared scanner](../../examples/reader-tokens.rs) finds the end of each numeral and checks the spelling before any example applies a size limit. In `0x1_0000_0000z`, the final `z` makes the whole token malformed. Removing it gives a valid numeral that exceeds `U32`. The scanner recognizes the ASCII subset of the identifier rules.

For an expected integer type, the reader can test integrality without building a large power of ten. Take `42949672950e-1` as a [checksum seed](../compilation.md#running-the-checksum-from-sigmal-source). The coefficient on its own exceeds `U32`. Removing one trailing zero cancels the negative exponent and leaves 4294967295, which fits exactly.

For any nonzero decimal coefficient, let `t` count its trailing zeros. Removing those zeros leaves a coefficient whose last digit is nonzero. If `e` is the written exponent and `f` counts the fractional digits, the adjusted exponent is `e − f + t`. A negative result means the number has a fractional part. If the exponent is ten or more, the value exceeds `U32`. For exponents zero through nine, the `U32` reader checks the remaining coefficient and the multiplication by the power of ten against its limit. The all-zero coefficient gives zero at every exponent.

These readers can stop accumulating the exponent once its magnitude reaches the largest signed 128-bit integer. For any input whose length fits in 64 bits, the adjustment `t − f` cannot bring such an exponent back into range. This shortcut applies only to the bounded integer checks below.

- The checksum checks an argument of `widen` at `U8` and the seed at `U32`. Thus `widen 2.55e2` works, but `widen 2.56e2` fails before the call.
- The [codec](../option-wire.md#running-the-callers-from-the-sigmal-source) accepts only level zero. Writing `$ { 0.0e200 }` gives the same output as `$ { 0 }`. The [level client](../compile-units.md#reading-the-three-units-from-source) handles literal levels through 255.
- The [proof reader](kernel.md#reading-the-proof-from-sigmal-source) accepts literal levels with up to 640 decimal digits after conversion. For example, `1e639` fits and `1e640` exceeds the fixture limit. The checker keeps the full successor even when it needs another digit.
- The [codec checks decimal tags](../option-wire.md#when-a-numeral-gets-its-type) at `U8`. It rejects a separate binding like `one = 1.0;` because it cannot store a `Rat`. The [three-unit client](../compile-units.md#when-an-imported-type-determines-a-decimals-meaning) also checks exact decimals in calls and annotated bindings where the expected type converts to `Nat`.

## Recognizing the expected carrier

The elaborator compares the expected type with supported numeric types using kernel conversion. The local spelling of a type name cannot change a literal's meaning. For example, with the standard byte type in scope, `Octet = U8; n : Octet = 0xff;` binds `n` to 255. Setting `n : Octet = 0x100;` fails the range check. If a local binding called `U8` instead denotes `Bool`, a numeral checked against that binding needs a Boolean value and fails. No equality or arithmetic dictionary can give a numeric literal an unrelated type.

In a profile that supplies `I8` and `U8`, the two carriers have distinct checked identities even on a target that stores each in one machine byte. The literal `255` checks at `U8` and fails at `I8`. A consumer importing `Octet = U8;` gets the unsigned range because the alias preserves that type. If the standard library defines the two carriers as structs or enums, each has its own brand. [Standard type identities](../compile-units.md#identity-of-standard-structs-and-enums) · [Integer conversions](numbers.md#integer-conversions)

Likewise, an application can introduce its own wrapper and construct it explicitly.

```sigmal
Port = &@{} { value : U8; };
p : Port = &{ value = 255; };
p.value
```

The literal checks at the field’s expected type `U8`, and the unit returns `255 : U8`. Replacing the initializer with `p : Port = 255;` fails. A public byte field does not make `Port` a numeric literal carrier.

A literal checked at a rigid type parameter still needs a supported carrier. For example, `\ (A : $ { 0 }) -> A = 0.5` cannot return a value for every `A`. The caller can instead supply a conversion function whose result has type `A`.

At expected type `Nat`, the resulting core numeral obeys the [zero and successor equations](kernel-inductives.md#natural-numbers). At expected type `Int`, an unsigned source magnitude denotes the same nonnegative mathematical integer. A negative `Int` arises from an ordinary operation, such as the selected negation function. For canonical integer comparison, classify a nonnegative value by its magnitude and a negative value by the natural number one less than its absolute value. The latter payload is zero for −1. This finite comparison respects the [2-adic description](numbers.md#natural-and-signed-integers) and works without a machine word size.

## Literal contents

A text literal has type `Text`, a finite sequence of Unicode scalars. A byte literal has type `ByteString`, a finite immutable sequence of bytes. A C-string literal has type `CString`, whose byte sequence ends in a single NUL and has no earlier NUL. Length is part of the value. For example, `b"A"` and `b"AB"` both check at `ByteString`, and `c""` and `c"AB"` both check at `CString`. These are pure values on every target. Call [`.std.core.bytes.toVec`](../collections.md#converting-a-byte-string-to-a-vector) to obtain a length-indexed vector from a byte string in the reference compiler. Obtaining a pointer into target memory separately requires an explicit operation. [Checked text and byte expansions](kernel-literals.md#replaying-text-and-byte-strings) · [Replaying the terminator](kernel-literals.md#the-terminator-in-a-c-string)

At the start of a token, `b"` and `c"` each introduce a single literal. Whitespace keeps the prefix separate, so `b "foo"` and `c "foo"` apply the ordinary bindings `b` and `c` to a text argument. A comment also separates the tokens. In `b::[note]::"A"`, the name `b` is followed by the text argument `"A"`.

- A byte string (`b"…"`) denotes the sequence of bytes in its payload. Unescaped characters must be ASCII. For example, `b"A"` and `b"\x41"` denote the same one-byte value. `b"\x01\x02\xff"` contains exactly three bytes, and `b"\x00"` contains one zero byte.
- A C string (`c"…"`) encodes unescaped characters as UTF-8. After decoding escapes, the checker rejects any zero byte in the payload, including a final `\x00`, then appends one zero byte to form the checked C-string value. Thus `c"foo"` contains `66 6F 6F 00` in hexadecimal, and `c""` contains just `00`. Taking its address for a foreign call is an [explicit FFI operation](../ffi.md#abi-contract).

## Escapes and line endings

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

Byte-array symbol construction preserves the complete payload, including a zero byte and the empty sequence. A C-string terminator belongs to the C-string value. Converting between those two values needs an explicit operation specifying whether it includes the terminator. [Symbol constructors](symbols.md#other-symbol-constructors)

### Looking up a field whose name contains a delimiter

The first name below contains a backtick, two colons, CR and LF after the letter `a`. The backtick comes from a scalar escape. The second name uses an escaped backtick and contains only LF after its colons. [Source fixture](../../examples/quoted-keys.sigmal)

```sigmal
{{#include ../../examples/quoted-keys.sigmal}}
```

The projections return 17 and 42. Replacing the first name’s `\r\n` with a physical CR LF pair preserves the first key. Replacing it with LF alone makes the record repeat a key, so the unit fails before either projection runs. The `::` inside each name belongs to the key. Scanning for comments before recognizing quoted names would lose the rest of the definition. The C strings contain `E9 00` and `C3 A9 00` respectively.

The [Rust fixture](../../examples/comment-fences.rs) checks the exact decoded contents and the source left after a closing delimiter. It tries a split at every byte, one-byte chunks, and decoded scalars for valid UTF-8. At the prefix `c"\x4`, a confirmed end of input makes the escape incomplete. Receiving `1"` completes the literal with bytes `41 00`. A provider failure leaves the remaining source unknown. [Chunked input](source-tokens.md#checking-a-source-delivered-in-pieces)
