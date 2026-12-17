# Rounding decimal literals

When a Sigmal literal has an expected binary32 or binary64 type, the frontend must round its exact value once. For example, the exact midpoint `1.000000059604644775390625` rounds to 1 at binary32. Increasing its last digit by one selects the next binary32 value. A frontend can choose the result bits using only integer arithmetic. [Source literal rules](source-literals.md#exact-decimals-and-floating-point-rounding)

The [reference compiler](../running-compiler.md#rounding-a-literal-to-a-floating-point-format) searches the target encodings by comparing integers. For a retained prefix with value *n/d* and a midpoint *m* × 2<sup>*e*</sup>, it compares *n* with *d* × *m* × 2<sup>*e*</sup>. When *e* is negative it shifts *n* left by −*e* instead. The same code runs in the [freestanding Rust kernel](../running-compiler.md#booting-a-rust-kernel-in-qemu).

## Exponents beyond a machine word

The exponent in `1e18446744073709551616` is 2⁶⁴. It fits the source grammar on a 32-bit or 64-bit host. At expected binary32 or binary64, this literal overflows. The spelling `1e-18446744073709551616` rounds to positive zero at either format. At `Nat` the positive-exponent spelling denotes an integer, and the negative-exponent spelling fails the integrality check. At `Rat` both denote positive, nonzero rationals. Materializing an enormous exact value can exhaust a checker's resources. That outcome is an incomplete check. [Checking a whole number](source-literals.md#checking-a-whole-number)

With a zero significand, the exponent cannot change the value. At `Rat`, `0e18446744073709551616` gives `0/1`, and at binary32 or binary64 it gives positive zero. The lexer must still finish checking the numeral. The joined suffix in `0e18446744073709551616x` makes it malformed.

For a nonzero significand, let `n` count its decimal digits after dropping leading zeros. With fractional digit count `f` and signed exponent `e`, let `D = n − 1 + e − f`. The exact value is at least `10^D` and less than `10^(D+1)`. For example, write `0.`, then 400 zeros, then `1e401`. Its value is exactly one. Testing the raw exponent against 308 before accounting for all 401 fractional digits would incorrectly report binary64 overflow.

For binary32, `D > 38` guarantees overflow and `D < −46` guarantees positive zero. For binary64, the corresponding bounds are `D > 308` and `D < −324`. The boundary magnitudes still need rounding. At binary32, `1e-46` rounds to zero and `9e-46` to the smallest subnormal. At binary64, `1e-324` and `3e-324` give the same two outcomes.

A reader can get the order before the exponent, `D₀ = n − 1 − f`, from the position of the first nonzero digit. If that digit precedes the decimal point, count the whole-number digits after it. If it occurs at the *j*th fractional digit, `D₀ = −j`. Later fractional digits can affect rounding while leaving this order fixed. Underscores occupy no digit position.

For either format, cap the exponent magnitude at `C = |D₀| + 325`. Starting at zero, update the magnitude to `min(C, 10m + d)` for each exponent digit *d*, using overflow-safe arithmetic. Below the cap this reads the exponent exactly. At or above the cap, adding the positive magnitude to `D₀` gives an order of at least 325. Subtracting it gives at most −325. Both are beyond every rounding midpoint of either format, so the exponent sign settles overflow or positive zero. Zero significands still give positive zero after lexical validation.

This cap depends on the significand. The integer digit `1` followed by 4,000 zeros and `E-4_000` gives exactly one. Capping the exponent at 325 regardless of `D₀` would report overflow. The margin of 325 also matters. At binary64, `3e-325` rounds to zero. Substituting a margin of 324 would compare the midpoint with `3e-324`, which rounds to the smallest subnormal. The [rounding fixture](../../examples/decimal-boundaries.rs) checks cancellation in both directions, exponents longer than a machine word, and inputs at the boundary orders. Its integer comparison and Rust’s parser agree on the result bits or overflow. The [digit bound](#how-many-decimal-digits-must-rounding-retain) covers the significand comparison once the order is known.

## Rounding at the limits of a format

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

## Rounding by integer comparison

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

From the repository root, run `cargo test --locked -p sigmal --test floats` to check all 36 generated cases through the compiler. The test supplies a Sigmal type annotation for each numeral and checks the resulting bits or the overflow diagnostic and its source span.

## How many decimal digits must rounding retain?

When the expected type is already binary32, a reader can keep the first **113 significant decimal digits** and one bit recording whether any later digit was nonzero. For binary64 the corresponding count is **768**. The reader must still scan the entire token and determine its [decimal order](#exponents-beyond-a-machine-word) from all the digits, the point, and the exponent. If the expected type is still unknown, the frontend also needs a way to recover the exact digits. For example, take `1.`, then 800 zeros, then either `1` or `2`. Both inputs round to 1 in either floating-point format. Their prefixes and tail bits agree, but literal fallback at `Rat` gives two distinct rationals. A frontend can retain the digits or replay the token from the same [resolver snapshot](../compilation.md#comparing-build-inputs).

The limit comes from the midpoints used in the search. At precision *p*, a midpoint has the form `(2M + 1) × 2^j` with `M < 2^p`. For negative *j*, its decimal coefficient is `(2M + 1) × 5^(−j)`. The largest coefficient occurs at the last normal value with the smallest spacing. Its *j* is −150 for binary32 and −1075 for binary64. The integers `(2^25 − 1) × 5^150` and `(2^54 − 1) × 5^1075` have 113 and 768 digits respectively. For nonnegative *j* the midpoint is an integer below the overflow candidate, so it has at most 39 or 309 digits.

First compare the decimal orders of the nonzero input and the midpoint. At equal orders, align their leading digits and pad the shorter coefficient with trailing zeros. Every midpoint fits in the retained prefix. A difference within that prefix decides the comparison. If the digits agree, a nonzero tail puts the input above the midpoint, while an all-zero tail leaves an exact tie.

The fixture tests two adjacent midpoints of maximum decimal length, one with an even lower encoding and one with an odd lower encoding. Appending 4,096 zeros to the coefficient and adjusting the exponent preserves the tie. Changing the last zero to one selects the upper encoding. Decreasing the original coefficient by one and appending 4,096 nines selects the lower encoding. Those last two inputs have the same decimal order, the same first 112 or 767 digits, and both have a nonzero tail beyond that shorter prefix. Keeping one fewer digit with the same tail bit would lose the distinction. [Rust rounding fixture](../../examples/decimal-boundaries.rs)
