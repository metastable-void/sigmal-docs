/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

extern uint32_t byteSuccessor(const uint8_t *, uint8_t *,
                              uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);

static uint32_t reference(uint8_t *bytes, uint32_t length, uint32_t capacity) {
    if (length > capacity) return 4;
    if (length && !bytes[length - 1]) return 3;
    uint32_t carry = 0;
    while (carry < length && bytes[carry] == 255) ++carry;
    if (carry == length && length == capacity) return 2;
    for (uint32_t i = 0; i < carry; ++i) bytes[i] = 0;
    if (carry == length) {
        bytes[carry] = 1;
        return 1;
    }
    ++bytes[carry];
    return 0;
}

static int check(uint32_t length, uint32_t capacity, const uint8_t *input, int id) {
    uint8_t actual[36], expected[36];
    for (unsigned i = 0; i < sizeof actual; ++i) {
        actual[i] = 0xa5;
        expected[i] = 0xa5;
    }
    uint32_t input_length = length > capacity && length <= 33 ? length : capacity;
    for (uint32_t i = 0; i < input_length; ++i) {
        actual[i + 1] = input[i];
        expected[i + 1] = input[i];
    }
    uint32_t want = reference(expected + 1, length, capacity);
    uint32_t got = byteSuccessor(actual + 1, actual + 1,
                                 length, capacity, 0, 0, 0);
    if (got != want) return id * 2;
    for (unsigned i = 0; i < sizeof actual; ++i)
        if (actual[i] != expected[i]) return id * 2 + 1;
    return 0;
}

uint32_t run_case(void) {
    uint8_t bytes[33] = {0};
    int result;
    if ((result = check(0, 0, bytes, 1))) return (uint32_t)result;
    if ((result = check(0, 1, bytes, 2))) return (uint32_t)result;
    bytes[0] = 7;
    if ((result = check(1, 1, bytes, 3))) return (uint32_t)result;
    bytes[0] = 255;
    if ((result = check(1, 1, bytes, 4))) return (uint32_t)result;
    if ((result = check(1, 2, bytes, 5))) return (uint32_t)result;
    bytes[0] = 0;
    bytes[1] = 1;
    if ((result = check(2, 2, bytes, 6))) return (uint32_t)result;
    bytes[1] = 0;
    if ((result = check(2, 2, bytes, 7))) return (uint32_t)result;
    if ((result = check(3, 2, bytes, 8))) return (uint32_t)result;
    if ((result = check(UINT32_MAX, 2, bytes, 9))) return (uint32_t)result;
    bytes[0] = 1;
    bytes[1] = 1;
    bytes[2] = 0;
    if ((result = check(3, 2, bytes, 12))) return (uint32_t)result;
    bytes[0] = 255;
    bytes[1] = 255;
    bytes[2] = 5;
    bytes[3] = 7;
    if ((result = check(4, 4, bytes, 13))) return (uint32_t)result;
    for (uint32_t i = 0; i < 32; ++i) bytes[i] = 255;
    if ((result = check(32, 32, bytes, 10))) return (uint32_t)result;
    if ((result = check(32, 33, bytes, 11))) return (uint32_t)result;

    uint8_t actual[36] = {0}, expected[36] = {0};
    actual[0] = expected[0] = 0xa5;
    actual[35] = expected[35] = 0xa5;
    actual[1] = expected[1] = 254;
    actual[2] = expected[2] = 255;
    uint32_t length = 2;
    for (uint32_t i = 0; i < 700; ++i) {
        uint32_t want = reference(expected + 1, length, 33);
        uint32_t got = byteSuccessor(actual + 1, actual + 1,
                                     length, 33, 0, 0, 0);
        if (got != want) return 30;
        for (unsigned j = 0; j < sizeof actual; ++j)
            if (actual[j] != expected[j]) return 31;
        if (got == 1) ++length;
    }
    return 0;
}

#ifndef __wasm__
int main(void) { return (int)run_case(); }
#endif
