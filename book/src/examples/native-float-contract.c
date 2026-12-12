/* The wasm32 floating-point contract on a native target, without a math library.
   Arithmetic, comparison, and conversion are the C operators under IEEE 754.
   Minimum, maximum, and rounding to nearest need the code below. */
#include <float.h>
#include <stdint.h>

_Static_assert(FLT_EVAL_METHOD == 0, "each operation rounds to its own type");
_Static_assert(FLT_RADIX == 2 && DBL_MANT_DIG == 53 && FLT_MANT_DIG == 24, "binary64 and binary32");

static uint64_t bits(double x) { union { double d; uint64_t u; } v = { x }; return v.u; }
static int negative(double x) { return (int)(bits(x) >> 63); }

/* A NaN operand gives a NaN. Of two equal operands, which can be the two zeros,
   the minimum is the negative one and the maximum the positive one. */
static double minimum(double a, double b)
{
    if (a != a || b != b) return a + b;
    if (a == b) return negative(a) ? a : b;
    return a < b ? a : b;
}
static double maximum(double a, double b)
{
    if (a != a || b != b) return a + b;
    if (a == b) return negative(a) ? b : a;
    return a > b ? a : b;
}

/* Adding and subtracting 2^52 rounds to an integer, ties to even, in the default
   rounding mode. The result keeps the sign of its operand, also when it is zero. */
static double nearest(double x)
{
    const double shift = 0x1p52;
    if (x != x || x >= shift || x <= -shift) return x;
    double magnitude = negative(x) ? -x : x;
    double rounded = (magnitude + shift) - shift;
    return negative(x) ? -rounded : rounded;
}

static double divide(double a, double b) { return a / b; }
static float narrow(double x) { return (float)x; }

int check_floats(void)
{
    double inf = divide(1, 0), nan = divide(0, 0);
    if (!(inf > DBL_MAX) || divide(-1, 0) != -inf || nan == nan) return 1;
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
    return 0;
}

#ifdef NATIVE_CALLER
int main(void) { return check_floats(); }
#endif
