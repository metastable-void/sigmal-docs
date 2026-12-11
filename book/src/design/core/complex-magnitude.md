# Magnitude of a complex number

The magnitude of 3 + 4*i* is 5, but the magnitude of 1 + *i* is irrational. A caller using `Complex 0 Int` can always obtain the exact squared magnitude. For `Complex 0 Rat`, an integer square root also [decides whether the magnitude is rational](software-square-root.md#an-integer-square-root-with-its-remainder). A library can offer a different result for floating-point components. The example here takes `Complex 0 Float32` and returns one `Float32`. It uses the same [branded pair](numbers.md#complex-numbers-over-a-component-type).

For finite components *a* and *b*, the operation rounds √(*a*² + *b*²) once to binary32, to nearest with ties to even. Overflow gives positive infinity. Either sign of zero is accepted, and a zero magnitude has positive sign. If either component is infinite the result is positive infinity, including when the other component is a NaN. For any remaining NaN input this implementation returns bits `7FC00000`. These choices belong to the library operation the caller selects.

| Real bits | Imaginary bits | Result bits | What the inputs exercise |
| --- | --- | --- | --- |
| `00000003` | `00000004` | `00000005` | A 3–4–5 triangle in units of the smallest subnormal. Squaring either input in binary32 gives zero. |
| `71800000` | `71800000` | `71B504F3` | Both inputs are 2¹⁰⁰. Their squares overflow binary32 although their magnitude is finite. |
| `4B19999F` | `4B4CCCD4` | `4B800004` | The exact magnitude is 16,777,225. It rounds to 16,777,224. |
| `7EB8807F` | `7F6ECCF8` | `7F800000` | The exact magnitude is the overflow midpoint. Decreasing the real encoding by one gives the largest finite result. |

## Rounding with natural numbers

All finite nonnegative binary32 values are integer multiples of 2⁻¹⁴⁹. For a sign-cleared encoding with exponent field *e* and fraction field *f*, the count is *f* for a subnormal or zero. For a normal value it is (2²³ + *f*) × 2<sup>*e*−1</sup>. Let *A* and *B* be the two input counts. [Binary floating-point formats](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html)

Take two consecutive candidate encodings and call their counts *L* and *H*. The exact magnitude lies above their midpoint precisely when 4(*A*² + *B*²) > (*L* + *H*)². On equality, choose the encoding with even low bit. At the top of the range, use 2¹²⁸ as the virtual successor of the largest finite value. Its count is 2²⁷⁷. The lower encoding `7F7FFFFF` is odd, so a tie there rounds to infinity. For two adjacent subnormal candidates, *H* = *L* + 1. The square (*L* + *H*)² is odd and 4(*A*² + *B*²) is divisible by four, so no exact tie occurs there.

The [Sigmal source](../../examples/complex-magnitude.sigmal) starts its search at the larger component’s sign-cleared encoding and ends at `7F800000`. Rounding cannot put the result below either component. Each step retains at most half the candidates, rounded up. A one-element interval stays fixed. There are fewer than 2³¹ candidates, so 31 applications of the step suffice. The source uses ordinary `Nat` recursion through `iterate 0 Bounds step start 31`, which applies `step` to `start` that many times.

The resolver supplies the existing `Complex` type and scalar operations in `.magnitudeInputs`. `toBits` and `fromBits` preserve binary32 bits. `clearSign` clears bit 31, and `exponentField` and `fractionField` return natural numbers. The `Nat` operations are exact, with truncated subtraction and `pow2 n` equal to 2ⁿ. The word operations use unsigned `U32` order, `halfWord` rounds down, and `oddWord` tests the low bit. Every word addition and subtraction in the search stays in range. The upper bound enters `units` only as the virtual successor.

## Checking a binary64 implementation

A target with binary64 arithmetic can perform the same comparisons without large integers. Widen each finite input **before** squaring it. The squares need at most 48 significant bits. Form the midpoint in binary64 too. It needs at most 25 significant bits and its square needs at most 50. These values fit within binary64’s 53-bit precision and exponent range. [IEEE arithmetic model](https://docs.oracle.com/cd/E60778_01/html/E60763/z4000ac019843.html)

Let *X* be the larger input square, *Y* the smaller, and *T* the squared midpoint. If *T* < *X*, the sum exceeds *T*. If 2*X* < *T*, the sum falls below *T*. Otherwise *X* ≤ *T* ≤ 2*X*, so *T* − *X* is exactly representable. Comparing *Y* with that difference settles the midpoint test, including a tie. Rounding the sum first can lose the deciding bit. With inputs `3F80010F` and `39B505B3`, binary64 addition produces the squared midpoint exactly as a rounded result. It would select `3F800110`. The exact sum is smaller, and the correct encoding is `3F80010F`. [Sterbenz’s exact subtraction theorem](https://flocq.gitlabpages.inria.fr/flocq/html/Flocq.Prop.Sterbenz.html)

The [Rust fixture](../../examples/complex-magnitude.rs) implements the binary64 comparison. Its native tests check each finite answer against both adjacent rounding boundaries, where present, using integer limbs for the exact squares. They cover two input pairs for each pair of finite exponent fields, plus exact ties, subnormals, overflow, and exceptional inputs. For a Sigmal frontend, the source unit with the specified resolver inputs must give the same bits. The Rust fixture’s bare Wasm build uses no imports. To exercise the exported operation, put the [Wasm assertions](../../examples/check-complex-magnitude.wast) beside the Rust source and run these commands.

```sh
rustc --edition=2024 --test -O complex-magnitude.rs -o check-magnitude
./check-magnitude
rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=cdylib \
    -C opt-level=2 -C panic=abort complex-magnitude.rs -o magnitude.wasm
wasm-dis magnitude.wasm -o magnitude.wat
cat magnitude.wat check-complex-magnitude.wast > magnitude.wast
wasm-shell magnitude.wast
```
