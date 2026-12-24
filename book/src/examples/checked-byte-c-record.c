// SPDX-License-Identifier: CC0-1.0
#include <stdint.h>

struct checked_byte_result { uint64_t status, value; };
extern struct checked_byte_result checked_byte(int64_t);
enum { CHECKED_OK = 0, CHECKED_BELOW = 1, CHECKED_ABOVE = 2 };

int main(void) {
    for (int64_t x = 0; x <= 255; ++x) {
        struct checked_byte_result r = checked_byte(x);
        if (r.status != CHECKED_OK || r.value != (uint64_t)x) return 1;
    }
    struct checked_byte_result low = checked_byte(-1);
    struct checked_byte_result high = checked_byte(256);
    struct checked_byte_result min = checked_byte(INT64_MIN);
    struct checked_byte_result max = checked_byte(INT64_MAX);
    return low.status != CHECKED_BELOW || low.value != 0 ||
           high.status != CHECKED_ABOVE || high.value != 0 ||
           min.status != CHECKED_BELOW || min.value != 0 ||
           max.status != CHECKED_ABOVE || max.value != 0;
}
