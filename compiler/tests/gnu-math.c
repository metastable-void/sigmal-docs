// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
// Link against a test copy of the backend with its private math symbols exposed.
#include <fenv.h>
#include <math.h>

extern __float128 logf128(__float128);

int main(void) {
    if (sin(0) != 0 || cos(0) != 1 || pow(2, 3) != 8 || log(1) != 0)
        return 1;
    // Both inputs round to exactly one in the next narrower format.
    long double extended = logl(1.0L + 0x1p-60L);
    __float128 quad = logf128((__float128)1 + 0x1p-110);
    if (!(extended > 0x1p-61L && extended < 0x1p-59L &&
          quad > 0x1p-111 && quad < 0x1p-109))
        return 2;
    if (feclearexcept(FE_ALL_EXCEPT) || fetestexcept(FE_INVALID))
        return 3;
    volatile double negative = -1;
    double result = sqrt(negative);
    if (!isnan(result) || !fetestexcept(FE_INVALID))
        return 4;
    return feclearexcept(FE_INVALID) || fetestexcept(FE_INVALID);
}
