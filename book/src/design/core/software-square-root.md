# A software square root

A Sigmal library can compute a square root using integer arithmetic. The example below first finds the square root and remainder of a natural number. A binary32 implementation then uses that remainder to round the square root of a positive finite input to the nearest representable value. Both calculations are pure.

## An integer square root with its remainder

For input *n*, return the unique natural numbers *q* and *r* such that *n* = *q*² + *r* and *r* ≤ 2*q*. The bound puts *n* below the next square, (*q* + 1)². For example, 25 returns (5, 0) and 26 returns (5, 1).

The source takes a list of base-four digits, least significant first. Each digit has type `Fin 4`. The empty list represents zero, and a digit *d* followed by digits representing *p* represents 4*p* + *d*. The resolver supplies `Nat`, `List`, `Fin`, and ordinary library functions through `.rootInputs`. Here `digitValue` reads a digit as a natural number, `add` and `mul` are exact natural arithmetic, `sub` is natural subtraction truncated at zero, and `le` tests less than or equal. [Source fixture](../../examples/root-remainder.sigmal)

```sigmal
{{#include ../../examples/root-remainder.sigmal}}
```

Suppose the recursive call on the tail gives *p* = *s*² + *r*. The candidate root 2*s* leaves 4*r* + *d* available. Increasing the root by one costs (2*s* + 1)² − (2*s*)² = 4*s* + 1. If the cost fits, subtract it. Otherwise keep the even root. These are the only candidates because *p* < (*s* + 1)² and *d* ≤ 3 imply 4*p* + *d* < (2*s* + 2)². Each call consumes one list constructor, so the ordinary list recursor suffices. [Structural recursion](type-system.md#structural-recursion-and-induction)

The remainder also answers an exact arithmetic question. To find the magnitude of a complex number with rational components *a* and *b*, write *a*² + *b*² in lowest terms. Take the integer square root of its numerator and denominator. If both remainders are zero, their roots give the exact rational magnitude. Otherwise the magnitude is irrational, since squaring a reduced fraction preserves coprimality. For example, the components (3⁄2, 2) give 25⁄4 and hence a magnitude of 5⁄2. The components (1, 1) give 2, whose integer root leaves remainder 1. A library can express these two outcomes with `Option Rat`. [Complex arithmetic](numbers.md#complex-numbers-over-a-component-type) · [Canonical rational values](kernel-literals.md#rational-examples)

## Rounding a positive binary32 input

Write the input as *m* × 2<sup>*e*−23</sup> with 2²³ ≤ *m* < 2²⁴. For a subnormal, shift the fraction left until its leading one reaches bit 23 and decrease the exponent from −126 by the same count. If *e* is odd, double *m* and subtract one from *e*. The input value stays the same. [Binary32 encoding](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html)

Apply the integer calculation to *N* = *m* × 2²³. The exact square root of the original input is √*N* × 2<sup>*e*/2−23</sup>. Write *N* = *q*² + *r*. Round the significand up exactly when *r* > *q*. The midpoint squared is (*q* + ½)² = *q*² + *q* + ¼, so an integer *N* never lands on a tie. For example, input `40000000` (2) gives `3FB504F3`, and `40800000` (4) gives `40000000` exactly.

The largest possible *N* is 2⁴⁸ − 2²⁴. There *q* = 2²⁴ − 1 and *r* = *q*, so even that input rounds down and the significand fits in 24 bits. The result exponent ranges from −75 to 63. Every positive finite input, including the smallest subnormal, therefore has a normal result. A library defining square root on the full binary32 type must also specify the result for zeros, negative inputs, infinities, and NaNs.

## Running the example

The [Rust fixture](../../examples/software-root.rs) implements the same digit step using two bits at a time. Its test compares the **input** with the squares of the midpoints on either side of the returned value. Each midpoint has at most 25 significant bits, so both squares fit exactly in binary64 over this range. This checks the output bits independently of the implementation's exponent calculation, without calling a square-root routine.

In a scratch directory containing the fixture, run the quick tests for all subnormals, all significands at exponents 0 and 1, and selected values at every normal exponent. The last command checks every positive finite binary32 input.

```sh
rustc --edition=2024 --test -O software-root.rs -o check-root
./check-root
./check-root --ignored
```

All 2,139,095,039 positive finite inputs passed. Changing the rounding condition from `r > q` to `r >= q` made the test fail on input `00800001`. Its square root rounds to `20000000`, and the altered routine returned the next larger value.

The bare Wasm build exports `positive_root_bits`. Its test ABI uses zero as the outside-domain marker. Place the [Wasm assertions](../../examples/check-software-root.wast) alongside the Rust source and run the following commands. The assertions cover the smallest subnormal, the boundary between subnormals and normals, and the largest finite input.

```sh
rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=cdylib \
    -C opt-level=2 -C panic=abort software-root.rs -o root.wasm
wasm-dis root.wasm -o root.wat
cat root.wat check-software-root.wast > root.wast
wasm-shell root.wast
```

The module uses integer instructions for the calculation and has no imports. Both executables exercise the Rust rendition. The Sigmal source supplies the corresponding test for a frontend and its list recursor.
