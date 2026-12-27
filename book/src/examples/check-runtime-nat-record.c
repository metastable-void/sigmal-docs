// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern uint32_t bump(const uint8_t *, size_t, uint8_t *, size_t,
                     size_t *, uint8_t *, size_t);
extern uint32_t left(const uint8_t *, size_t, const uint8_t *, size_t,
                     uint8_t *, size_t, size_t *, uint8_t *, size_t);

int check_runtime_nat_record(void) {
    const uint8_t a[] = {255};
    const uint8_t b[] = {7};
    uint8_t output[] = {91, 91};
    uint8_t scratch[8] = {0};
    size_t length = 99;
    if (bump(a, 1, output, 2, &length, scratch, 0) != 2 ||
        output[0] != 91 || length != 99) return 1;
    if (bump(a, 1, output, 2, &length, scratch, sizeof scratch) != 0 ||
        length != 2 || output[0] != 0 || output[1] != 1) return 2;
    if (left(a, 1, b, 1, output, 2, &length, scratch, sizeof scratch) != 0 ||
        length != 1 || output[0] != 255) return 3;
    return 0;
}

int main(void) { return check_runtime_nat_record(); }
