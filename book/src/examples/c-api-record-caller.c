// SPDX-License-Identifier: CC0-1.0
#include <stdint.h>

struct Sample { uint64_t count; double value; };
struct Sample bump(struct Sample sample, double bias);

int main(void) {
    struct Sample sample = {UINT64_C(0x100000028), 2.5};
    struct Sample result = bump(sample, 0.5);
    return result.value != 0.5 || result.count != sample.count + 1;
}
