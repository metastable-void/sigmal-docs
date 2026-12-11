# Source literals

A numeral’s spelling determines its exact magnitude. Its expected type determines how the checker represents that value. A text, byte, or C-string literal instead selects its carrier by its opening delimiter and prefix. These rules also specify how to decode escapes in backtick names. [Quoted identifiers](source-tokens.md#quoted-identifiers) · [Checking literals in a compiled interface](kernel-literals.md)

## Numeral tokens

A numeral starts with an ASCII digit. The prefixes `0b`, `0o`, and `0x` select binary, octal, and hexadecimal. Every other numeral starts in decimal. A digit sequence contains at least one digit valid for its base. Hex digits include `a` through `f` and `A` through `F`. A single underscore may separate two digits in the same sequence. Ignore the underscores when computing the value. Leading zeros leave the base unchanged.

Reject a numeral if the next scalar has the `XID_Continue` property and the grammar cannot consume it. In `f 42ms`, the joined suffix makes the numeral malformed. In `f 42 ms`, the call has two arguments. An identifier that starts with a letter can contain digits, as in `x42`. [Identifier properties](source-tokens.md#source-text-and-bare-names)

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

### Exponents beyond a machine word

The exponent in `1e18446744073709551616` is 2⁶⁴. It fits the source grammar on a 32-bit or 64-bit host. At expected binary32 or binary64, this literal overflows. The spelling `1e-18446744073709551616` rounds to positive zero at either format. At `Nat` the positive-exponent spelling denotes an integer, and the negative-exponent spelling fails the integrality check. At `Rat` both denote positive, nonzero rationals. Materializing an enormous exact value can exhaust a checker's resources. That outcome is an incomplete check. [Checking a whole number](#checking-a-whole-number)

With a zero significand, the exponent cannot change the value. At `Rat`, `0e18446744073709551616` gives `0/1`, and at binary32 or binary64 it gives positive zero. The lexer must still finish checking the numeral. The joined suffix in `0e18446744073709551616x` makes it malformed.

For a nonzero significand, let `n` count its decimal digits after dropping leading zeros. With fractional digit count `f` and signed exponent `e`, let `D = n − 1 + e − f`. The exact value is at least `10^D` and less than `10^(D+1)`. For example, write `0.`, then 400 zeros, then `1e401`. Its value is exactly one. Testing the raw exponent against 308 before accounting for all 401 fractional digits would incorrectly report binary64 overflow.

For binary32, `D > 38` guarantees overflow and `D < −46` guarantees positive zero. For binary64, the corresponding bounds are `D > 308` and `D < −324`. The boundary magnitudes still need rounding. At binary32, `1e-46` rounds to zero and `9e-46` to the smallest subnormal. At binary64, `1e-324` and `3e-324` give the same two outcomes.

A reader can get the order before the exponent, `D₀ = n − 1 − f`, from the position of the first nonzero digit. If that digit precedes the decimal point, count the whole-number digits after it. If it occurs at the *j*th fractional digit, `D₀ = −j`. Later fractional digits can affect rounding while leaving this order fixed. Underscores occupy no digit position.

For either format, cap the exponent magnitude at `C = |D₀| + 325`. Starting at zero, update the magnitude to `min(C, 10m + d)` for each exponent digit *d*, using overflow-safe arithmetic. Below the cap this reads the exponent exactly. At or above the cap, adding the positive magnitude to `D₀` gives an order of at least 325. Subtracting it gives at most −325. Both are beyond every rounding midpoint of either format, so the exponent sign settles overflow or positive zero. Zero significands still give positive zero after lexical validation.

This cap depends on the significand. The integer digit `1` followed by 4,000 zeros and `E-4_000` gives exactly one. Capping the exponent at 325 regardless of `D₀` would report overflow. The margin of 325 also matters. At binary64, `3e-325` rounds to zero. Substituting a margin of 324 would compare the midpoint with `3e-324`, which rounds to the smallest subnormal. The [rounding fixture](../../examples/decimal-boundaries.rs) checks cancellation in both directions, exponents longer than a machine word, and inputs at the boundary orders. Its integer comparison and Rust’s parser agree on the result bits or overflow. The [digit bound](#how-many-decimal-digits-must-rounding-retain) covers the significand comparison once the order is known.

### Why equivalent decimals give the same rational

At expected type `Rat`, the spellings `0.2`, `0.20`, and `2e-1` all yield numerator 1 and denominator 5. Once the digits and exponent have been read, each spelling gives a nonnegative numerator `a` and a positive denominator `b`. For significand `m`, fractional digit count `f`, and signed exponent `e`, one such pair is `a = m × 10^max(e, 0)` and `b = 10^(f + max(−e, 0))`. An implementation can cancel powers of ten earlier. Compute the greatest common divisor `g` of the pair. Since `b` is positive and `g` divides it, `g` is positive. Divide both numbers by `g` to obtain `u, v`. Then `a = g × u`, `b = g × v`, and `v` is positive. If `d` divides both quotients, `g × d` divides both original numbers and hence divides `g`. Cancelling the positive factor `g` shows that `d` divides 1. The pair therefore passes the interface’s [coprimality check](kernel-literals.md#rational-examples).

For two reduced pairs `u/v` and `x/y` with equal cross products, `v` divides both `y × u` and `y × v`. Their greatest common divisor is `y` because `u, v` are coprime. Hence `v` divides `y`. Exchanging the pairs gives the reverse divisibility. The positive denominators are equal, and cancelling them gives equal numerators. This argument also applies to a zero numerator.

The [Agda fixture](../../examples/RationalReduction.agda) constructs both quotients and proves that any two pairs with equal cross products and positive denominators reduce to the same pair. Applying the ordinary decoder to those equal inputs gives the same checked rational, including its canonicality witness. Appending a zero to a decimal’s fractional part multiplies both raw numbers by ten and preserves this result. In source a leading `-` still applies the lexical binding to the resulting literal.

### Rounding at the limits of a format

The midpoints in this table are exact mathematical values. Each row gives three conformance cases for each format. For the first two rows, write the midpoint with 150 decimal places for binary32 or 1075 for binary64. Decrease or increase its last digit by one to get the neighboring inputs. For the last row, the midpoint is an integer. Subtract or add one.

| Boundary | Midpoint for binary32 | Midpoint for binary64 | Just below / at / just above |
| --- | --- | --- | --- |
| Zero and the smallest positive subnormal | 2⁻¹⁵⁰ | 2⁻¹⁰⁷⁵ | Positive zero / positive zero / smallest positive subnormal |
| Largest subnormal and smallest positive normal | (2²⁴ − 1) × 2⁻¹⁵⁰ | (2⁵³ − 1) × 2⁻¹⁰⁷⁵ | Largest subnormal / smallest positive normal / smallest positive normal |
| Largest finite value and overflow | 2¹²⁸ − 2¹⁰³ | 2¹⁰²⁴ − 2⁹⁷⁰ | Largest finite value / literal overflow / literal overflow |

To generate an exact decimal spelling of *a* × 2<sup>−*k*</sup>, write the integer *a* × 5<sup>*k*</sup> followed by `e-` and the decimal digits of *k*. This works even for the binary64 cases. The last row catches a different mistake. For example, `340282356779733661637539395458142568447` exceeds the largest finite binary32 value but still rounds to it. Increasing that literal by one reaches the midpoint and must report overflow.

The [boundary-case generator](../../examples/decimal-boundaries.rs) writes these 18 inputs in full, including the 1,075-place cases. It constructs each decimal coefficient with integer arithmetic. From a copy of the fixture, run

```sh
rustc --edition=2024 -O decimal-boundaries.rs -o decimal-boundaries
./decimal-boundaries > cases.tsv
```

Each row gives the format, expected bits or `overflow`, and one Sigmal numeral, separated by tabs. Check each numeral with an explicit expected floating-point type. The subnormal cases use decimal exponents. The overflow cases use whole-number spellings, which would infer `Nat` if checked alone. Of the 18 rows, four must produce literal-overflow diagnostics. On a host with binary32 and binary64, parsing first into binary64 and narrowing gave three wrong binary32 answers. The input just above the first midpoint rounded to zero. The input just below the second rounded to the smallest normal. The input just below the third rounded to infinity.

### Rounding by integer comparison

A compiler can produce the target bits using integer arithmetic. For the nonnegative literal, take the finite positive encodings and positive zero in increasing bit order. Add one final candidate at the first power of two above the format’s range, 2¹²⁸ for binary32 or 2¹⁰²⁴ for binary64. Give that candidate the code immediately after the largest finite encoding. Selecting it reports literal overflow. [WebAssembly’s rounding candidates](https://www.w3.org/TR/wasm-core-1/#rounding)

For a finite lower candidate with exact value `M × 2^s`, let `M` be its integer significand, including the leading bit on a normal value. At zero and for subnormals, use the spacing of the smallest normal numbers. The next candidate has value `(M + 1) × 2^s`, even when it starts the next exponent range. Their midpoint is therefore `(2M + 1) × 2^(s − 1)`. That value has an exact finite decimal expansion. Compare against it by bringing the two decimal coefficients to a common scale. A formatting or storage choice can leave the trailing zeros implicit.

Binary-search the candidate codes. At each midpoint go to the upper half if the input is greater, or if it is equal and the lower significand is odd. Otherwise retain the lower candidate and everything below it. The low bit of the lower code gives the required parity. At zero the tie stays at zero. At the last midpoint the largest finite significand is odd, so the tie goes to the overflow candidate. This takes at most 31 midpoint comparisons for binary32 or 63 for binary64, regardless of the number of digits in the input. Reading and comparing those digits still takes work.

At 1 the spacing changes. The predecessor is `1 − 2^(−p)` and the successor is `1 + 2^(1−p)`, where `p` is 24 or 53. Let `W` be the representation of 1, `3f800000` or `3ff0000000000000`. The table gives bit codes as offsets from `W`. For each exact midpoint, add or subtract one in the last decimal place used by the generator.

| Midpoint | Just below | At the tie | Just above |
| --- | --- | --- | --- |
| `1 − 2^(−p−1)` | `W − 1` | `W` | `W` |
| `1 + 2^(−p)` | `W` | `W` | `W + 1` |
| `1 + 3 × 2^(−p)` | `W + 1` | `W + 2` | `W + 2` |

Run `./decimal-boundaries --around-one` to write these 18 additional cases in the same tab-separated format. The fixture checks both groups with the integer search and Rust’s direct parser for the selected floating-point type. Its unit test also visits every finite encoding and every rounding boundary of a small format with three significand bits and three exponent bits. Run it with `rustc --edition=2024 --test decimal-boundaries.rs -o test-rounding` followed by `./test-rounding`. The small format belongs to the fixture. [Rounding fixture](../../examples/decimal-boundaries.rs)

### How many decimal digits must rounding retain?

When the expected type is already binary32, a reader can keep the first **113 significant decimal digits** and one bit recording whether any later digit was nonzero. For binary64 the corresponding count is **768**. The reader must still scan the entire token and determine its [decimal order](#exponents-beyond-a-machine-word) from all the digits, the point, and the exponent. If the expected type is still unknown, the frontend also needs a way to recover the exact digits. For example, take `1.`, then 800 zeros, then either `1` or `2`. Both inputs round to 1 in either floating-point format. Their prefixes and tail bits agree, but literal fallback at `Rat` gives two distinct rationals. A frontend can retain the digits or replay the token from the same [resolver snapshot](../compilation.md#comparing-build-inputs).

The limit comes from the midpoints used in the search. At precision *p*, a midpoint has the form `(2M + 1) × 2^j` with `M < 2^p`. For negative *j*, its decimal coefficient is `(2M + 1) × 5^(−j)`. The largest coefficient occurs at the last normal value with the smallest spacing. Its *j* is −150 for binary32 and −1075 for binary64. The integers `(2^25 − 1) × 5^150` and `(2^54 − 1) × 5^1075` have 113 and 768 digits respectively. For nonnegative *j* the midpoint is an integer below the overflow candidate, so it has at most 39 or 309 digits.

First compare the decimal orders of the nonzero input and the midpoint. At equal orders, align their leading digits and pad the shorter coefficient with trailing zeros. Every midpoint fits in the retained prefix. A difference within that prefix decides the comparison. If the digits agree, a nonzero tail puts the input above the midpoint, while an all-zero tail leaves an exact tie.

The fixture tests two adjacent midpoints of maximum decimal length, one with an even lower encoding and one with an odd lower encoding. Appending 4,096 zeros to the coefficient and adjusting the exponent preserves the tie. Changing the last zero to one selects the upper encoding. Decreasing the original coefficient by one and appending 4,096 nines selects the lower encoding. Those last two inputs have the same decimal order, the same first 112 or 767 digits, and both have a nonzero tail beyond that shorter prefix. Keeping one fewer digit with the same tail bit would lose the distinction. [Rust rounding fixture](../../examples/decimal-boundaries.rs)

## Checking a whole number

The checker uses the expected numeric type to interpret the numeral. In `$ { 0 }`, the level expression has expected type `Nat`. In `one : Int = 0b1;`, the expected type makes the numeral an unbounded signed integer. In `byte : U8 = 0;`, the numeral denotes an eight-bit unsigned zero. A target-sized integer can likewise supply the expected type. At binary32 or binary64, `0` gives positive zero. A standalone whole-number literal defaults to `Nat`, even in a scope with a registered default type. In a call, [numeric fallback](lexical-defaults.md#resolving-argument-holes) runs after inference and lexical lookup for explicit `_` arguments.

Given an integer negation dictionary `intNeg : Neg Int`, the binding `- = intNeg.neg;` makes `-1` apply integer negation to `1 : Int`. The result has the [all-ones binary expansion](numbers.md#natural-and-signed-integers). The usual [lexical binding rule for `-`](../typeclasses.md#negation) applies.

A machine-integer literal must fit its expected type. For example, `byte : U8 = 0xff;` denotes `255`, and `byte : U8 = 0x100;` is a type error. A value already typed as `Nat` requires an [explicit conversion](numbers.md#integer-conversions) to `U8` even when the value is zero.

Read the magnitude exactly before checking the expected type. `0x10000000000000000` and `18446744073709551616` denote the same `Nat` (2⁶⁴), including on a 32-bit target. Both fit `Int`. Both exceed the range of an unsigned 64-bit integer. A wrapping or saturating operation can act only on operands that have already passed this check. A checker that exhausts its resources can report an [incomplete check](kernel.md#conversion-in-this-fragment). Truncating the magnitude would change the judgment.

Universe levels use the same exact arithmetic. In this declaration the hexadecimal level is 2⁶⁴ − 1. Its successor in the type annotation is 2⁶⁴. [Finite universe rule](kernel.md#checking-rules)

```sigmal
u : $ { 18446744073709551616 } = $ { 0xffffffffffffffff };
u
```

With `-` bound to `I8` negation, `-128` is a type error. The argument `128` must fit `I8` before the function can be applied. To obtain the minimum `I8`, bind `-` to `intNeg.neg`, evaluate `-128` at `Int`, and use the checked conversion to `I8`. Its `Ok` branch carries −128.

## Recognizing the expected carrier

The elaborator compares the expected type with supported numeric types using kernel conversion. The local spelling of a type name cannot change a literal's meaning. For example, with the standard byte type in scope, `Octet = U8; n : Octet = 0xff;` binds `n` to 255. Setting `n : Octet = 0x100;` fails the range check. If a local binding called `U8` instead denotes `Bool`, a numeral checked against that binding needs a Boolean value and fails. No equality or arithmetic dictionary can give a numeric literal an unrelated type.

This comparison constrains the profile’s own definitions. Suppose it represents both `I8` and `U8` with one machine byte. The expected type must still distinguish them. The literal `255` checks at `U8` and fails at `I8`. Defining both as the same structural record and choosing the range by the last type name seen would make `Octet = U8;` unreliable across an import. A profile can use distinct checked identities or distinct structural definitions. The target can keep the same storage layout for both. [Nominal type expressions](kernel-inductives.md#nominal-type-expressions) · [Integer conversions](numbers.md#integer-conversions)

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

A text literal has type `Text`, a finite sequence of Unicode scalars. A byte literal has type `ByteString`, a finite immutable sequence of bytes. A C-string literal has type `CString`, whose byte sequence ends in a single NUL and has no earlier NUL. Length is part of the value. For example, `b"A"` and `b"AB"` both check at `ByteString`, and `c""` and `c"AB"` both check at `CString`. These are pure values on every target. Obtaining a length-indexed vector or a pointer into target memory requires an explicit operation. [Collection types](../collections.md) [Checked text and byte expansions](kernel-literals.md#replaying-text-and-byte-strings) · [Replaying the terminator](kernel-literals.md#the-terminator-in-a-c-string)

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
