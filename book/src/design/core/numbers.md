# Numbers and arithmetic

## Natural and signed integers

`Nat` is the type of nonnegative integers. `Int` is its signed counterpart and contains every mathematical integer. Both types live in `$ { 0 }` and have unbounded range. In particular, addition and multiplication on `Int` give exact integer results at every target word size.

An `Int` match exposes a natural payload in either case. The nonnegative case contains its value directly. The negative case with payload *n* represents −(*n* + 1), so its payload is 0 at −1, 1 at −2, and so on. [Standard constructors and literal replay](kernel-literals.md#the-two-signed-integer-constructors)

Their binary expansions describe which 2-adic integers belong to each type. Read the least significant bit on the right. A `Nat` has all zeros sufficiently far to the left. An `Int` has either all zeros there (zero or positive) or all ones (negative). For every positive bit count *k*, the rightmost *k* bits of an integer *x* encode the least nonnegative residue of *x* modulo 2ᵏ. For −1 that residue is 2ᵏ − 1, so every bit is one. [Keith Conrad, *The p-adic Expansion of Rational Numbers*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf#page=1)

| Integer | Binary expansion |
| --- | --- |
| 1 | `...0000000001` |
| 0 | `...0000000000` |
| −1 | `...1111111111` |
| −2 | `...1111111110` |

The ellipsis is mathematical notation for sign extension. An expansion such as `...01010101` whose high bits alternate forever lies outside both types. The constructor and its natural payload give every `Int` a finite description. The implementation chooses its storage layout. A [freestanding successor](../llvm-lowering.md#computing-an-exact-successor-in-caller-supplied-storage) exercises these two cases on a 256-bit input.

### Reconstructing an integer from its bits

Keep the low *w* bits as a number *r* in `Fin (2ʷ)` and specify which bit repeats above them. A tail of zeros gives the integer *r*. A tail of ones gives *r* − 2ʷ. In the [signed literal representation](kernel-literals.md#the-two-signed-integer-constructors), the latter has negative tag and natural payload (2ʷ − 1) − *r*. For example, a single low bit `0` can belong to either 0 or −2. [Negative integers in base *p*, §3](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf#page=4)

| Low bits retained | All higher bits zero | All higher bits one |
| --- | ---: | ---: |
| None | 0 | −1 |
| `0` | 0 | −2 |
| `1` | 1 | −1 |
| `10000000` | 128 | −128 |

Keeping one more bit preserves the integer. With a zero tail the low number stays *r*. With a one tail it becomes 2ʷ + *r*, which at the new width gives (2ʷ + *r*) − 2ʷ⁺¹ = *r* − 2ʷ. Two descriptions give the same integer exactly when extending the shorter one to the longer width makes both the low bits and the tails agree. Width zero is useful in this description. The public [low-bit operation](#extracting-a-chosen-number-of-bits) takes a positive width.

Every signed literal has such a description. For natural payload *n*, any width with *n* < 2ʷ suffices when the tag supplies the tail. If a caller instead has a function giving the bit at each position, a proof that its value is the decoded integer must account for every position beyond the cut. A witness that all those bits equal the stated tail suffices when the low bits also match. Reading any fixed number of positions alone cannot establish that fact.

For two `Int` values with natural payloads *n* and *m*, a single positive width with 2ʷ − 1 > *n* + *m* suffices to distinguish unequal values. At this width the low number of a nonnegative input is its payload, and that of a negative input is the payload's complement in 2ʷ − 1. Equal low numbers for opposite signs would force *n* + *m* = 2ʷ − 1. The [checked proof](../../examples/IntegerTails.agda) derives propositional equality of the integers from agreement at every positive width by using just one such width. A checker can compare two closed literals directly by tag and payload.

## Exact rational values

The exact rational type `Rat` represents ratios of an integer numerator to a positive natural denominator. A [decimal literal](source-literals.md#exact-decimals-and-floating-point-rounding) elaborated at `Rat` uses the pair in lowest terms. For example, `0.50` and `5e-1` give the same closed value with numerator 1 and denominator 2. A unit returning this value preserves the fraction across imports. Rounding to a machine format occurs when the caller explicitly requests that conversion or when the literal itself is checked at a floating-point type.

## Complex numbers over a component type

The numeric library can represent a complex number as a branded record with real and imaginary components of the same type. Constructing or projecting the pair requires only its component type. Each operation takes the arithmetic it uses. This unit expects the ordinary `Add` dictionary type at `.Add`. Its result includes a function that turns a scalar addition dictionary into addition on complex numbers. [Addition dictionaries](../typeclasses.md#addition) · [Source fixture](../../examples/complex-arithmetic.sigmal)

```sigmal
{{#include ../../examples/complex-arithmetic.sigmal}}
```

The [compiler example](../running-compiler.md#compiling-a-complex-product) specializes `multiply` to wrapping `U32` arithmetic. Its tests also pass two different implementations to `liftAdd` and check that each result uses the supplied operation.

For example, `z : Complex 0 Rat = &{ re = 0.5; im = 0.25; };` stores one half and one quarter exactly. The following examples use the same multiplication body. Each caller specializes it with the component type and the three scalar operations.

| Component type | Inputs as (real, imaginary) | Product |
| --- | --- | --- |
| `Int`, exact arithmetic | (1, 2) and (3, 4) | (−5, 10) |
| `Rat`, exact arithmetic | (½, ¼) and (2, 4) | (0, 5⁄2) |
| `Float32`, binary32 arithmetic rounded to nearest, ties to even at each operation | (1 + 2⁻²³, 1) and (1 − 2⁻²³, 1) | (+0, 2) |

The [Sigmal proof](../../examples/complex-division-proof.sigmal) checks the first two rows with the same `multiply` function. [Run the proof](../running-compiler.md#dividing-complex-numbers-exactly) to check both products and the division examples below. A [second Sigmal example](../running-compiler.md#multiplying-complex-binary32-values) checks the third row.

Here `Float32` names the profile’s binary32 carrier. In the last row the exact first product is 1 − 2⁻⁴⁶. It rounds to 1 before the subtraction. Fusing that first product with the subtraction of 1 would give −2⁻⁴⁶ and change the real component. The compiler must preserve the selected operations, including their rounding and exceptional results. A library can offer a separate complex multiplication function if it needs fused arithmetic or special handling of infinities. [Laws and optimization](../typeclasses.md#laws-and-optimization)

The squared magnitude of 1 + *i* is the integer 2, while its magnitude is √2. The library can compute a [correctly rounded binary32 magnitude](complex-magnitude.md) even when squaring the components in binary32 would overflow. Passing the pair through an FFI requires a [declared layout](../ffi.md#foreign-record-layout).

### Exact division with rational components

Dividing 1 by 1 + 2*i* gives ⅕ − ⅖*i*. Even for these integer inputs, the quotient falls outside `Complex 0 Int`. An integer caller can widen each component to `Rat` explicitly. Addition and multiplication can still use the original component type.

The following unit imports the `Complex` declaration from the arithmetic example above. The resolver supplies the ordinary `Result` family, exact rational addition, subtraction, multiplication, and `reciprocal : Rat -> Result Rat Unit`. The sole error, `Err unit`, reports a zero divisor. [Recoverable errors](../errors.md#recoverable-errors) · [Source fixture](../../examples/complex-division.sigmal)

```sigmal
{{#include ../../examples/complex-division.sigmal}}
```

For a canonical rational *p/q*, `reciprocal` inspects the signed numerator. Zero gives the error. Otherwise it returns *q/|p|* with the sign of *p*. Swapping two coprime positive magnitudes keeps them coprime. For example, −2/3 becomes −3/2. Their negative numerator tags carry 1 and 2 respectively. The zero test uses the representation of `Rat` and needs no equality dictionary. [Signed integer representation](kernel-literals.md#the-two-signed-integer-constructors)

Write the dividend as *a + bi* and the divisor as *c + di*. Multiplying both by *c − di* gives the real denominator *s = c² + d²*. Each rational square is nonnegative and is positive when its component is nonzero. Hence the error occurs exactly when *c* and *d* are both zero, for every dividend. On success the real numerator is *ac + bd* and the imaginary numerator is *bc − ad*. Multiplying the quotient back by *c + di* recovers the dividend. Its real numerator becomes *(ac + bd)c − (bc − ad)d = as*, and its imaginary numerator becomes *(ac + bd)d + (bc − ad)c = bs*.

| Dividend | Divisor | Result |
| --- | --- | --- |
| 1 + 2*i* | 3 + 4*i* | 11/25 + (2/25)*i* |
| ½ + ½*i* | ½ − ½*i* | *i*, with real component 0/1 |
| Any value, including zero | 0 | `Err unit` |

The Agda fixture implements the scalar operations over the existing canonical rational representation. It models `Err unit` as `nothing` and `Ok q` as `just q`. It proves for every input that division succeeds exactly when at least one divisor component has a nonzero numerator. It also computes the example quotients and multiplies ⅕ − ⅖*i* by 1 + 2*i* to recover 1. [Checked division fixture](../../examples/ComplexDivision.agda)

Floating-point division needs its own contract for rounding, intermediate overflow, and exceptional values.

#### Computing the reduced pair

The [executable rational library](../../examples/rational-operations.sigmal) uses [signed arithmetic](../../examples/signed-arithmetic.sigmal) to form a numerator `p` and a positive denominator `q`. For example, adding 1/2 and 1/2 first gives 4/4. Dividing both magnitudes by `gcd 4 4` gives 1/1. The same calculation reduces zero over any positive denominator to 0/1.

To divide a multiple by a positive factor `S k`, the library starts a counter at `k`. Each step at zero completes a group and resets the counter to `k`. Every other step subtracts one. After `n` complete groups the count is `n` and the counter is back at `k`. The [grouping proof](../../examples/RationalGroups.agda) establishes this equation by induction. It then uses the [greatest common divisor proof](well-founded-recursion.md#why-the-result-is-a-greatest-common-divisor) to show that the two counts are coprime and the denominator count is positive.

The private helper `pack` tests the pair before calling [`Rat.Make`](kernel-literals.md#checking-the-rational-constructor). Its motive turns the Boolean result into the equality witness the constructor needs. On a failed test the helper returns the integer `p/1`. The Agda model proves that this branch is unreachable for the reduced pair and for the swapped pair in a successful reciprocal. The only public division error comes from inspecting a zero numerator before taking the reciprocal.

[Run the Sigmal calculation and replay its result](../running-compiler.md#dividing-complex-numbers-exactly). The compiler evaluates these examples during checking. The group counter takes one step per unit of the input magnitude, so large inputs can exhaust the checking budget.

## Implementing math in Sigmal

The standard library’s math operations must be usable without a system `libm`. Sigmal can implement the algorithms itself, much as a C library does. For example, a portable binary32 absolute value can clear the sign bit. Given bit-preserving conversions between `Float32` and `U32` and unsigned bitwise AND, its whole body is an ordinary expression.

```sigmal
abs32 = \ (x : Float32) -> Float32 =
    fromBits (andBits (toBits x) 0x7fffffff);
```

This operation maps negative zero to positive zero and preserves every NaN payload bit. The [compiler example](../running-compiler.md#rounding-a-literal-to-a-floating-point-format) uses `.machine.bitAnd` for `andBits` and passes the input and result as `U32` words. More elaborate functions such as sine or logarithm can supply their own algorithms, tables, and precision bounds. Each operation a library offers specifies its domain, accuracy, and exceptional results. A target can use an instruction or a caller-selected implementation when it meets that contract. An unsupported lowering must not silently introduce a host math dependency. [Target runtime helpers](../compilation.md#runtime-helpers-introduced-by-llvm)

The [bare Wasm fixture](../../examples/complex-binary32.txt) exercises the sign-bit implementation and the binary32 specialization of complex multiplication. It checks finite products, including the rounding example above, and absolute value on negative zero, infinity, and a NaN. In this test the product packs two bit patterns into a 64-bit result so the caller can inspect both. Run the following commands in a scratch directory containing the fixture.

```sh
split-file complex-binary32.txt math
cd math
llc -O=2 -mtriple=wasm32-unknown-unknown -filetype=obj math.ll -o math.o
wasm-ld --no-entry --export=abs_bits --export=product_bits math.o -o math.wasm
wasm-dis math.wasm -o math.wat
cat math.wat cases.wast > math.wast
wasm-shell math.wast
```

The module linked with no imports and passed the same assertions at `-O=0` and `-O=2`. In a separate build, replacing the real subtraction with `llvm.fma.f32(a, c, −bd)` made the LLVM 20 Wasm backend emit a reference to `fmaf`. The link failed at that symbol. To offer fused arithmetic on this target, a profile using that lowering must supply a routine that implements the single rounding.

A [software square root](software-square-root.md) shows how to implement a correctly rounded operation for positive finite binary32 inputs. It works from the input bits, using the remainder of an integer square root to decide which way to round.

## A pure addition dictionary for binary32

A library can supply an `Add` record for binary32 whose result bits are determined by its two arguments. Consider this contract. For finite inputs, add their exact values and round once to binary32, to nearest with ties to even. Preserve subnormals. Overflow gives the infinity with the sum’s sign. An exact zero has positive sign unless both operands are negative zero. If one argument is infinite and the other finite, return the infinity. Like-signed infinities give that infinity. Opposite infinities or a NaN argument give the positive quiet NaN with bits `7FC00000`. The caller selects this dictionary explicitly or through its lexical default. [Addition dictionaries](../typeclasses.md#addition)

| Left bits | Right bits | Result bits | Reason |
| --- | --- | --- | --- |
| `3F800000` | `33800000` | `3F800000` | The exact sum is halfway between 1 and the next value. The significand of 1 is even. |
| `3F800001` | `33800000` | `3F800002` | At the next midpoint the upper significand is even. |
| `00800000` | `807FFFFF` | `00000001` | Subtracting the largest subnormal from the smallest normal leaves the smallest subnormal. |
| `7F7FFFFF` | `73000000` | `7F800000` | At the overflow midpoint, arithmetic gives positive infinity. A [finite source literal](source-literals.md#exact-decimals-and-floating-point-rounding) that rounds there is an error. |
| `80000000` | `80000000` | `80000000` | Both arguments are negative zero. |
| `FFC12345` | `3F800000` | `7FC00000` | The dictionary specifies the NaN result of arithmetic. |

The last row leaves the input’s bits observable. Importing that same input through a checked interface or passing it through an identity function preserves `FFC12345`. The dictionary specifies what a call computes. Its existence gives the kernel no new reduction rule and commits no other dictionary to the same NaN policy. [Floating-point conversion](kernel-literals.md#floating-point-conversion) · [Running the Sigmal dictionary](../running-compiler.md#adding-binary32-values-in-sigmal) · [Testing this addition through LLVM](../llvm-lowering.md#adding-binary32-with-a-specified-nan-result)

## Multiplying binary32 values in Sigmal

The [multiplication example](../../examples/binary32-multiply.sigmal) takes two `Float32` values and implements one rounding to nearest, ties to even. The sign of a product, including a zero or an infinity, is the exclusive OR of the operand signs. A NaN operand or zero times infinity gives `7FC00000`. As with [addition](#a-pure-addition-dictionary-for-binary32), the caller chooses this policy by passing the function.

For a finite, nonzero magnitude, let *e* be the exponent field with zero replaced by one. Let *m* be the fraction with the leading bit restored for a normal number. The magnitude is *m* × 2<sup>*e* − 150</sup>. If *s* is the sum of the two adjusted exponents, the exact product is *p* × 2<sup>*s* − 300</sup>, where *p* is the product of the two significands. Each has at most 24 bits, so *p* fits in 48 bits.

The function shifts *p* left by *n* places to put its leading one at bit 47, numbering from zero. It tries shifts of 32, 16, 8, 4, 2 and 1, accepting each shift that leaves the product below 2⁴⁸. Call the result *x*. For a normal result, discarding 24 bits from *x* leaves the 24-bit significand and gives a biased exponent of *s* − 126 − *n*.

When that exponent would be below one, discard one more bit for every missing exponent step. This aligns the product with the subnormal unit 2⁻¹⁴⁹ before rounding. A shift of 49 or more must round to zero because *x* is strictly below 2⁴⁸. The implementation caps the count at 49.

For a right shift of *k* places, add 2<sup>*k* − 1</sup> − 1 plus the low bit of the retained part, then shift. At a midpoint the addition carries into the retained part exactly when it was odd. The sum fits in 49 bits. Adding the rounded significand to the exponent field, initially one exponent step lower for normal results, accounts for the leading bit and any rounding carry. The same addition promotes a subnormal to the smallest normal when needed. The magnitude saturates at the infinity encoding.

The [complex product](../running-compiler.md#multiplying-complex-binary32-values) uses this operation four times. Each product rounds before the final addition or subtraction.

## Integer conversions

Conversions between integer types are explicit. A value-preserving conversion uses the ranges of the source and destination types to determine its result type.

| Operation | Result |
| --- | --- |
| Exact widening | If every source value fits the destination, the operation returns the same mathematical integer directly in the destination type. Examples include `Nat` to `Int` and `I8` to `Int`. |
| Checked conversion | If any source value lies outside the destination range, the operation returns `Result D E`, where `D` is the destination type and `E` describes the range error. An input that fits yields `Ok` with the exact value in `D`. Any other input yields `Err`. |

For example, `I8` ranges from −128 through 127 inclusive. Converting either endpoint from `Int` to `I8` yields `Ok`. Converting −129 or 128 yields `Err`. Converting −1 from `Int` to `Nat` or `U8` also yields `Err`. The caller handles these results by [ordinary matching](../errors.md#recoverable-errors).

For positive source and destination widths *s* and *d*, the following tests decide whether a conversion preserves **every** source value. When a test fails, use the checked conversion and decide success from the actual input.

| Source | Destination | Condition for exact widening |
| --- | --- | --- |
| Unsigned | Unsigned | *s* ≤ *d* |
| Signed | Signed | *s* ≤ *d* |
| Unsigned | Signed | *s* < *d* |
| Signed | Unsigned | No positive width pair qualifies. Every signed source includes −1. |

An unsigned source can reach 2<sup>*s*</sup> − 1, and a signed destination stops at 2<sup>*d*−1</sup> − 1. Thus an unsigned byte widens exactly to a signed 16-bit integer. At a signed destination of eight bits, 127 succeeds and 128 fails. In the reverse direction, increasing the unsigned destination to 16 bits still leaves −1 outside its range. These checks depend only on the source and destination carriers, even when both use the same register representation.

The two endpoints of each source range prove inclusion in every direct case. In every other case there is a source value the destination cannot hold. Between two unsigned types with *s* > *d*, take 2<sup>*d*</sup>. For a signed destination, take 2<sup>*d*−1</sup> when the signed source is wider or the unsigned source is at least as wide. From signed to unsigned, take −1, including at signed width one, whose values are −1 and 0.

### Checking a conversion across signedness

Interpret the source word as its mathematical `Int` using the source signedness. A destination word is the correct result exactly when its own integer interpretation gives that same `Int`. A checker can reuse the range checks and constructors for closed word literals. An executable implementation can compare bounds and extend or truncate directly. The conversion still constructs a value at the destination type when the carriers have different brands and identical ranges. [Checked word decoding](kernel-literals.md#checking-the-integer-payload-against-its-width)

| Source | Destination | Result |
| --- | --- | --- |
| `I8` with bits `FF` (−1) | `U16` | `Err`. Sign-extending to `FFFF` and truncating back would recover the source bits, but `FFFF` at `U16` represents 65,535. |
| `U8` with bits `FF` (255) | `I16` | 255 directly, with bits `00FF`. Every unsigned byte fits. |
| The same `U8` | `I8` | `Err`. At this destination the bits `FF` represent −1. |
| `U8` with bits `07` | `I8` | `Ok 7`. The conversion has the same result type as in the preceding row. |

If conversion from `S` to `M` succeeds, converting its result to `D` tests the same integer as converting directly from `S` to `D`. Both final range checks agree, and on success they produce the same destination word. An API can include the source type in its error details. If the first step fails, its error remains observable. For example, converting unsigned 255 through `I8` fails even though direct widening to `I16` returns 255.

A generic caller can take `convert : S -> Result D E` explicitly. For a pair with exact `widen : S -> D`, pass `\ (x : S) -> Result D E = Result.Ok D E (widen x)`. The generic body can handle either operation with one match. A proof about an arbitrary supplied function also needs evidence of its numeric contract. [Laws on supplied operations](../typeclasses.md#laws-and-optimization)

The [Agda fixture](../../examples/WordCarriers.agda) proves the success criterion, uniqueness of the destination word, and the intermediate-step rule for signed and unsigned words at arbitrary positive widths. It also proves that every natural payload fitting one bit width fits another exactly when the first width is at most the second. A signed word uses one fewer bit for the payload of each sign tag. Even at signed width one, its negative tag rules out direct conversion to any unsigned type. For unsigned-to-signed widening, the fixture keeps every source bit, zero-extends as needed, and adds a clear sign bit. This preserves the integer even when the source’s high bit is set.

The [reference implementation](../../examples/integer-conversions.sigmal) sign-extends a signed word to 64 bits. If it represents −(`n` + 1), complementing the extended bits gives `n`. A signed destination can hold this negative value exactly when `n` is at most its positive maximum. This test covers the minimum signed value without negating it. For an unsigned word the library fills any extra bits with zeros. The high bit of a `U64` always has weight 2⁶³.

To convert between `Nat` and `U64`, the library starts with the input on one side of a pair and zero on the other. It first rejects any natural at or above 2⁶⁴. Both sides now fit in 64 bits. Each step shifts both sides left and copies each outgoing high bit into the low bit of the other side. After 64 steps the two values have traded places. Zero needs no steps.

On the `Nat` side, `distance a b` computes `max(a − b, 0)`. After removing the high bit, the remainder `r` is below 2⁶³. That makes `2⁶⁴ − ((2⁶⁴ − r) − r)` exactly `2r` even with truncated subtraction. The [checker](../running-compiler.md#converting-between-integer-types) uses the existing natural recursor for this calculation.

## Extracting a chosen number of bits

For a positive width *k*, extracting the low *k* bits of `x : Int` returns a `Fin (2ᵏ)`. Each value of `Fin M` represents one of the *M* positions starting at zero. Here that number is the least nonnegative residue of *x* modulo 2ᵏ. If `Positive k` supplies evidence that `k` is positive and `pow2` computes the power of two, the generic operation has the following type. The [reference compiler](../running-compiler.md#extracting-the-low-bits-of-an-integer) supplies both as ordinary library bindings under `.std.low.bits`. [The `Fin` family and vector lookup](../collections.md#indexing-a-vector-with-a-bounded-natural)

```sigmal
\ (k : Nat) -> Positive k -> Int -> Fin (pow2 k)
```

A caller that passes through an unknown width gets a result at that same width. The type `Fin (pow2 k)` may still contain `k`. Converting the result to a byte with the eight-bit adapter requires the bound to convert to 256 or an explicit transport along a proof of equality.

At five bits, −1 gives the value 31 in `Fin 32`. At eight bits, −1 and 255 give the same value in `Fin 256`. With `toU8 : Fin 256 -> U8` and `eightPositive : Positive 8` in scope, this function returns `255 : U8` for either input and `0 : U8` for 256.

```sigmal
\ (x : Int) -> U8 = toU8 (lowBits 8 eightPositive x)
```

In the prototype, `eightPositive` can be `Positive.Succ 7`. Removing `toU8` leaves a `Fin 256` where the annotation requires `U8`. Extraction can discard high bits. The adapter preserves every value it receives. A [checked carrier with a distinct brand](kernel-literals.md#distinguishing-carriers-of-the-same-width) can give a machine integer its own type even when the bounded index has the same range.

The checker can compute the residue from the finite [signed literal payload](kernel-literals.md#replaying-a-payload). Set *M* = 2ᵏ and divide the natural payload *n* as *n* = *qM* + *r*, with 0 ≤ *r* < *M*. The nonnegative tag denotes *n* and gives *r*. The negative tag denotes −(*n* + 1) and gives *M* − 1 − *r*. That value is in range and satisfies −(*n* + 1) = −(*q* + 1)*M* + (*M* − 1 − *r*). For example, the five-bit residues of −32 and −33 are 0 and 31. No step depends on the target word size. [Checked residue and quotient equations](../../examples/SignedResidues.agda)

The [Sigmal definition](../../examples/low-bits.sigmal) starts at `Fin.First`, advances one position per successor of the payload and wraps from the last position back to the first. For a negative input it reverses the order of the positions. The [Agda proof](../../examples/PositionCycle.agda) shows that each step agrees with the remainder calculation and that reversing a position gives its complement. The theorem `agrees` identifies the resulting `Fin` value for every integer and positive width.

The [checker](../running-compiler.md#keeping-the-width-in-the-type) can compute the same result directly from a closed width and payload. A pending call retains both arguments so that specialization can use the closed calculation.

A freestanding caller can encode the result in exactly ⌈*k*/8⌉ bytes. At width 257, −(2²⁵⁶ + 1) gives 32 bytes of `FF` followed by `00`. The top byte contains one significant bit and seven padding bits, all zero. [Extracting low bits into a byte buffer](../llvm-lowering.md#extracting-low-bits-into-a-byte-buffer)

### Taking fewer bits from an earlier result

Choose positive widths *k* and *w* with *k* ≤ *w*. Take the low *w* bits of an `Int`, read the resulting finite index as a nonnegative integer, and take its low *k* bits. The result is the same value of `Fin (2ᵏ)` as taking *k* bits of the original integer directly. For example, the eight-bit result for −1 has value 255. Taking its low five bits gives 31. A checked conversion of 255 to an index below 32 would instead report a range error.

To see why the widths agree, write *x* = *q* × 2ʷ + *r*, where 0 ≤ *r* < 2ʷ. Since 2ᵏ divides 2ʷ, *x* and *r* differ by a multiple of 2ᵏ, even when *q* is negative. They therefore have the same least nonnegative residue modulo 2ᵏ. The [checked width proof](../../examples/ResidueWidths.agda) establishes equality of the two finite indices for either sign of `Int` and any *w* = *k* + *extra*. It uses the quotient equations for the existing `lowBits` operation.

## Fixed-width arithmetic

For signed and unsigned fixed-width integers, the library provides checked, wrapping, and saturating addition, subtraction, multiplication, and negation. Each operation takes operands of one integer type `T`. Its contract is defined by the exact mathematical result *r*, the width *w* of `T` in bits, and the range of `T`.

- **Checked** arithmetic returns `Result T E`. An in-range result yields `Ok` carrying *r*. A result below the minimum or above the maximum yields `Err` carrying an overflow error.
- **Wrapping** arithmetic returns the unique value of `T` congruent to *r* modulo 2ʷ. For a signed type this interprets the low *w* bits in two’s complement.
- **Saturating** arithmetic returns *r* when it fits, the minimum of `T` when *r* falls below it, and the maximum when *r* exceeds it.

| Operation on already-typed operands | Checked | Wrapping | Saturating |
| --- | --- | --- | --- |
| Negate −128 in `I8` | `Err` | −128 | 127 |
| Add 1 to 255 in `U8` | `Err` | 0 | 255 |
| Subtract 1 from 0 in `U8` | `Err` | 255 | 0 |
| Multiply −65 by 2 in `I8` | `Err` | 126 | −128 |
| Add 1 to 126 in `I8` | `Ok 127` | 127 | 127 |

These policies apply after the operands have been checked. The [literal rules](source-literals.md) still require the argument to fit before negation can run. Ordinary `Int` negation, addition, subtraction, and multiplication give exact results for all inputs.

The [64-bit counter](../running-compiler.md#saturating-a-64-bit-counter) implements unsigned saturating addition in Sigmal using wrapping addition and a comparison. The [signed byte adder](../running-compiler.md#adding-signed-bytes) widens its operands and clamps the sum at −128 and 127. The Rust test kernel compiles both functions and checks them against Rust’s arithmetic in QEMU.

The [prototype dictionaries](../running-compiler.md#selecting-the-operations) implement the three policies at widths 8, 16, 32 and 64. The [byte-arithmetic fixture](../llvm-lowering.md#checking-all-three-integer-policies-on-two-targets) checks all four operations at `I8` and `U8` on native and bare Wasm targets. In particular, negating any positive `U8` overflows under checked arithmetic and saturates to zero.

A carry out of one part of a multiword representation need not exceed the type’s range. At unsigned width 128, adding one to 2⁶⁴ − 1 yields the integer 2⁶⁴ under all three policies. An unsigned sum overflows at this width when its carry leaves bit 127. A [checked counter on wasm32](../llvm-lowering.md#incrementing-a-128-bit-counter-on-wasm32) exercises both cases through a pair of 64-bit fields.

### Checking a product without a wider word

The [reference library](../../examples/fixed-arithmetic.sigmal) uses the same definition for signed and unsigned words. For a word of width `2h`, put `B = 2^h`. Split each input into halves so that `x = x1 × B + x0` and `y = y1 × B + y0`. Masking gives low halves between 0 and `B − 1`. A right shift by `h` gives the high half, preserving the sign on signed words.

The following equations compute the high word of the full product. Here `div` rounds down and `mod` leaves a nonnegative remainder.

```text
carry = (x0 × y0) div B
t     = x1 × y0 + carry
u     = x0 × y1 + (t mod B)
upper = x1 × y1 + (t div B) + (u div B)
lower = (x × y) mod B²
```

The first carry is at most `B − 2`. Even on a signed machine, the low-half product fits in the word’s bits as an unsigned value. Masking after the shift removes any sign extension. For instance, the byte product `15 × 15` has bits `E1`. An arithmetic shift by four yields `FE`, whose low half is the required carry, 14. Omitting the mask makes the [byte test](../llvm-lowering.md#checking-all-three-integer-policies-on-two-targets) fail at `I8` inputs 9 and 15. The product is 135. The faulty check accepts the wrapped value −121.

Both `t` and `u` fit in one word. For unsigned inputs each lies between zero and `(B − 1)² + B − 1`. For signed inputs each lies between `−(B/2) × (B − 1)` and `(B/2 − 1) × (B − 1) + B − 1`. Expanding the product gives `x × y = upper × B² + lower`. Thus the high word includes both carries, even when the wrapped answer is zero.

For unsigned inputs the product fits exactly when `upper` is zero. For signed inputs it fits when `upper` is the sign extension of the low word, either zero or all ones. Shifting the wrapped result twice by `h` computes the required extension in either case. A single shift by `2h` would leave the input unchanged under the [machine shift rules](../running-compiler.md#shifting-a-word). On overflow, a negative high word selects the lower endpoint and any other high word selects the upper endpoint.

For example, at width 64, `(2^32 − 1) × (2^32 + 1)` gives the largest `U64`. The product `2^32 × 2^32` has high word 1 and low word 0. The [buffer example](../running-compiler.md#choosing-an-overflow-policy) detects this overflow before adding its header.

## Widening, narrowing, and saturating in one call

This compile unit returns a function that widens its first operand exactly and checks whether the second fits in a signed byte. The result record retains the widened operand even when the conversion fails.

```sigmal
{{#include ../../examples/narrow-add.sigmal}}
```

The [reference library](../running-compiler.md#converting-between-integer-types) supplies `convert.i8.int : I8 -> Int` and `convert.int.i8 : Int -> Result I8 E`. The [saturating dictionary](../running-compiler.md#selecting-the-operations) supplies `add : I8 -> I8 -> I8`. The [client proof](../../examples/narrow-add-proof.sigmal) checks both fields of the result in each row.

| `left : I8` | `right : Int` | `original : Int` | `sum` |
| ---: | ---: | ---: | --- |
| 120 | 20 | 120 | `Ok 127` |
| −120 | −20 | −120 | `Ok` carrying −128 |
| −1 | 128 | −1 | `Err Above` |
| 1 | −129 | 1 | `Err Below` |

The exact sum of −1 and 128 is 127, but the third call still fails. The `Ok` arm needs both operands at `I8` before it can call the selected addition.

The [checked integer model](../../examples/IntegerConversions.agda) represents each signed byte by a sign constructor and a magnitude index from 0 through 127. The negative constructor with index `n` denotes −(`n` + 1). It proves that narrowing a widened byte returns that byte and that widening any successfully narrowed integer recovers the original integer. Every integer below −128 or above 127 fails to narrow, however far it lies past the endpoint. The failure propagates for any supplied addition function. An independent Rust run exercised all 65,536 pairs of signed bytes and the two out-of-range inputs −129 and 128 with every possible left operand.
