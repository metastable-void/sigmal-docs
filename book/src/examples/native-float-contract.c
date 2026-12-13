/* Selected wasm32 results on IEEE targets, including binary64 min, max and nearest.
   Use the default floating-point environment, no fast math and -ffp-contract=off. */
#include <float.h>
#include <stdint.h>

_Static_assert(FLT_EVAL_METHOD == 0, "each operation rounds to its own type");
_Static_assert(FLT_RADIX == 2 && DBL_MANT_DIG == 53 && FLT_MANT_DIG == 24, "binary64 and binary32");
_Static_assert(sizeof(double) == sizeof(uint64_t) && DBL_MAX_EXP == 1024, "binary64 storage");

static uint64_t bits(double x) { union { double d; uint64_t u; } v = { x }; return v.u; }
static double from_bits(uint64_t x) { union { uint64_t u; double d; } v = { x }; return v.d; }
static int negative(double x) { return (int)(bits(x) >> 63); }

static uint64_t magnitude_bits(double x) { return bits(x) & UINT64_C(0x7fffffffffffffff); }
static int is_nan(double x) { return magnitude_bits(x) > UINT64_C(0x7ff0000000000000); }
static const uint64_t canonical = UINT64_C(0x7ff8000000000000);
static int arithmetic_nan(double x) { return (bits(x) & canonical) == canonical; }

/* A NaN operand gives a NaN. Of two equal operands, which can be the two zeros,
   the minimum is the negative one and the maximum the positive one. */
static double minimum(double a, double b)
{
    if (is_nan(a) || is_nan(b)) return from_bits(canonical);
    if (a == b) return negative(a) ? a : b;
    return a < b ? a : b;
}
static double maximum(double a, double b)
{
    if (is_nan(a) || is_nan(b)) return from_bits(canonical);
    if (a == b) return negative(a) ? b : a;
    return a > b ? a : b;
}

/* Adding and subtracting 2^52 rounds to an integer, ties to even, in the default
   rounding mode. The result keeps the sign of its operand, also when it is zero. */
static double nearest(double x)
{
    const double shift = 0x1p52;
    if (is_nan(x)) return from_bits(canonical);
    if (x >= shift || x <= -shift) return x;
    double magnitude = negative(x) ? -x : x;
    double rounded = (magnitude + shift) - shift;
    return negative(x) ? -rounded : rounded;
}

static double divide(double a, double b) { return a / b; }
static float narrow(double x) { return (float)x; }

static int check_inputs(uint64_t pattern, double delta, double zero)
{
    double inf = divide(1, zero), nan = divide(zero, zero);
    if (!(inf > DBL_MAX) || divide(-1, zero) != -inf || magnitude_bits(nan) != canonical) return 1;
    if (inf - inf == inf - inf || 0 * inf == 0 * inf) return 2;
    if (nan < 1 || nan > 1 || nan <= nan || 1 >= nan || !(nan != nan) || !(0.0 == -0.0)) return 3;
    if (!negative(minimum(0.0, -0.0)) || !negative(minimum(-0.0, 0.0))) return 4;
    if (negative(maximum(-0.0, 0.0)) || negative(maximum(0.0, -0.0))) return 5;
    if (minimum(1, nan) == minimum(1, nan) || maximum(nan, 1) == maximum(nan, 1)) return 6;
    if (minimum(-inf, 1) != -inf || maximum(1, 2) != 2) return 7;
    if (nearest(2.5) != 2 || nearest(3.5) != 4 || nearest(-2.5) != -2 || nearest(0.4) != 0) return 8;
    if (!negative(nearest(-0.5)) || nearest(-0.5) != 0 || !negative(nearest(-0.0))) return 9;
    if (nearest(inf) != inf || nearest(0x1p52 + 1) != 0x1p52 + 1 || nearest(nan) == nearest(nan)) return 10;
    if (!(narrow(1e300) > FLT_MAX) || narrow(1e-300) != 0 || narrow(0.1) != 0.1f) return 11;
    if ((double)UINT32_MAX != 4294967295.0 || (float)UINT32_MAX != 4294967296.0f) return 12;
    if ((double)UINT64_MAX != 0x1p64 || (double)INT64_MIN != -0x1p63) return 13;
    /* Without excess precision this sum rounds twice in binary64 and loses the 1. */
    if ((divide(0x1p53, 1) + 1) - 0x1p53 != 0) return 14;
    if (divide(1, -zero) != -inf || divide(-1, -zero) != inf ||
        magnitude_bits(divide(zero, -zero)) != canonical) return 15;
    double sn = from_bits(pattern);
    if (!arithmetic_nan(nearest(sn))) return 16;
    if (!arithmetic_nan(minimum(sn, 1)) || !arithmetic_nan(maximum(1, sn))) return 17;
    /* The product rounds to one. Fusing the subtraction would leave -2^-54. */
    if ((1 + delta) * (1 - delta) - 1 != 0) return 18;
    return 0;
}

int check_floats(void)
{
    return check_inputs(UINT64_C(0x7ff4000000000001), 0x1p-27, 0.0);
}

#ifdef NATIVE_CALLER
int main(void)
{
    volatile uint64_t pattern = UINT64_C(0x7ff4000000000001);
    volatile double delta = 0x1p-27, zero = 0.0;
    int folded = check_floats();
    return folded ? folded : check_inputs(pattern, delta, zero);
}
#endif
