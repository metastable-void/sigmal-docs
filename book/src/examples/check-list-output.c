/* SPDX-License-Identifier: CC0-1.0 */
#include <stddef.h>
#include <stdint.h>

extern uint32_t escape(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t filterSuffix(const uint8_t *, size_t, uint8_t *, size_t, size_t *);

uint32_t check_list_output(void) {
    const uint8_t input[] = {0, 17, 0};
    uint8_t output[5] = {99, 99, 99, 99, 99};
    size_t length = 101;
    if (escape(input, 3, output, 4, &length) != 3 || length != 5) return 1;
    for (size_t i = 0; i < 5; ++i) if (output[i] != 99) return 2;
    if (escape(input, 3, output, 5, &length) != 0 || length != 5) return 3;
    const uint8_t expected[] = {0, 0, 17, 0, 0};
    for (size_t i = 0; i < 5; ++i) if (output[i] != expected[i]) return 4;
    length = 101;
    if (escape(0, 0, 0, 0, &length) != 0 || length != 0) return 5;
    length = 101;
    if (escape(input + 1, 1, output, 1, &length) != 0 ||
        length != 1 || output[0] != 17) return 6;
    length = 101;
    if (filterSuffix(input, 3, output, 1, &length) != 3 || length != 2) return 7;
    if (filterSuffix(input, 3, output, 2, &length) != 0 ||
        length != 2 || output[0] != 17 || output[1] != 9) return 8;
    if (filterSuffix(0, 0, output, 1, &length) != 0 ||
        length != 1 || output[0] != 9) return 9;
    return 0;
}

#ifndef TEST_WASM
int main(void) { return check_list_output() != 0; }
#endif
