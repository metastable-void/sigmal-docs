#include <float.h>
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>

_Static_assert(INT_MAX == INT32_MAX && INT_MIN == INT32_MIN, "32-bit C int");
_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53,
               "binary32 and binary64 precision");

int inspect_short(float fixed, int8_t s, uint8_t u);
int inspect_long(float fixed, int8_t s, uint8_t u, float sample);

int inspect(float fixed, int count, ...)
{
    if (count != 0 && count != 8)
        return -1;

    va_list args;
    va_start(args, count);
    const int signed_sample = va_arg(args, int);
    const int unsigned_sample = va_arg(args, int);
    int matches = fixed == 1.25f && signed_sample == -7 && unsigned_sample == 250;
    for (int i = 0; i < count; ++i) {
        const double actual = va_arg(args, double);
        const double expected = i == 7 ? (double)0.1f : (double)(i + 1);
        if (actual != expected)
            matches = 0;
    }
    va_end(args);

    if (!matches)
        return -1;
    return count == 0 ? 17 : 42;
}

int main(void)
{
    return inspect_short(1.25f, -7, 250) != 17
        || inspect_long(1.25f, -7, 250, 0.1f) != 42
        || inspect_short(1.25f, 7, 250) != -1
        || inspect_long(1.25f, -7, 250, 0.5f) != -1;
}
