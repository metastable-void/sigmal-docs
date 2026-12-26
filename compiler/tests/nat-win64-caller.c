// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#include <stddef.h>
#include <stdint.h>

extern uint32_t __attribute__((ms_abi)) runtimePlus1(
    const uint8_t *, size_t, uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t __attribute__((ms_abi)) runtimeNestedProduct(
    const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
    size_t *, uint8_t *, size_t);

int main(void) {
    uint8_t input[300], output[302], scratch[604];
    for (size_t i = 0; i < sizeof input; ++i) input[i] = 255;
    for (size_t i = 0; i < sizeof output; ++i) output[i] = 0xa5;
    size_t length = 99;
    if (runtimePlus1(input, sizeof input, output, 300, &length,
                     scratch, sizeof scratch) != 3 || length != 301 || output[0] != 0xa5)
        return 1;
    length = 99;
    if (runtimePlus1(input, sizeof input, output, sizeof output, &length,
                     scratch, 300) != 2 || length != 99 || output[0] != 0xa5)
        return 2;
    if (runtimePlus1(input, sizeof input, output, 301, &length,
                     scratch, sizeof scratch) != 0 || length != 301 ||
        output[300] != 1 || output[301] != 0xa5)
        return 3;
    for (size_t i = 0; i < 300; ++i) if (output[i] != 0) return 4;
    const uint8_t bad[] = {1, 0};
    output[0] = 0xa5;
    length = 99;
    if (runtimePlus1(bad, sizeof bad, output, sizeof output, &length,
                     scratch, sizeof scratch) != 1 || length != 99 || output[0] != 0xa5)
        return 5;
    const uint8_t a = 255, b = 1;
    length = 99;
    if (runtimeNestedProduct(&a, 1, &b, 1, output, sizeof output, &length,
                             scratch, 0) != 2 || length != 99 || output[0] != 0xa5)
        return 6;
    if (runtimeNestedProduct(&a, 1, &b, 1, output, sizeof output, &length,
                             scratch, 4) != 2 || length != 99 || output[0] != 0xa5)
        return 7;
    if (runtimeNestedProduct(&a, 1, &b, 1, output, 1, &length,
                             scratch, 5) != 3 || length != 2 || output[0] != 0xa5)
        return 8;
    if (runtimeNestedProduct(&a, 1, &b, 1, output, sizeof output, &length,
                             scratch, sizeof scratch) != 0 || length != 2 ||
        output[0] != 0 || output[1] != 1)
        return 9;
    return 0;
}
