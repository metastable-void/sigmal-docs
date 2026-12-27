/* SPDX-License-Identifier: CC0-1.0 */
#include <stddef.h>
#include <stdint.h>

#ifdef TEST_WIN64_ABI
#define LIST_ABI __attribute__((ms_abi))
#else
#define LIST_ABI
#endif

extern uint32_t LIST_ABI escape(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI copyBytes(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI filterSuffix(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI tidy(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI mix(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI sumString(const uint8_t *, size_t);
extern uint32_t LIST_ABI copyString(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI escapeString(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI keyed(const uint8_t *, size_t, uint32_t, uint32_t,
                              uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI stringKeyed(const uint8_t *, size_t, uint32_t, uint32_t,
                                    uint8_t *, size_t, size_t *);
extern uint32_t LIST_ABI five(const uint8_t *, size_t, uint32_t, uint32_t, uint32_t,
                             uint32_t, uint32_t, uint8_t *, size_t, size_t *);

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
    const uint8_t lines[] = {'a', 10, 10, 10, 'b'};
    if (tidy(lines, 5, output, 4, &length) != 0 || length != 4 ||
        output[0] != 'a' || output[1] != 10 ||
        output[2] != 'b' || output[3] != 10) return 10;
    output[0] = 99;
    length = 101;
    if (tidy(lines, 1, output, 1, &length) != 3 ||
        length != 2 || output[0] != 99) return 11;
    if (tidy(lines, 2, output, 2, &length) != 0 ||
        length != 2 || output[0] != 'a' || output[1] != 10) return 12;
    if (tidy(0, 0, 0, 0, &length) != 0 || length != 0) return 13;
    const uint8_t mixed[] = {5, 2, 7};
    output[0] = 99;
    length = 101;
    if (mix(mixed, 3, output, 3, &length) != 3 ||
        length != 4 || output[0] != 99) return 14;
    if (mix(mixed, 3, output, 4, &length) != 0 || length != 4 ||
        output[0] != 1 || output[1] != 5 ||
        output[2] != 2 || output[3] != 7) return 15;
    if (mix(0, 0, output, 1, &length) != 0 ||
        length != 1 || output[0] != 1) return 16;
    output[0] = 99;
    length = 101;
    if (copyBytes(input, 3, output, 2, &length) != 3 ||
        length != 3 || output[0] != 99) return 17;
    length = 101;
    if (copyBytes(input, 3, output, 3, &length) != 0 || length != 3 ||
        output[0] != 0 || output[1] != 17 || output[2] != 0) return 18;
    if (copyBytes(0, 0, 0, 0, &length) != 0 || length != 0) return 19;
    length = 101;
    if (copyBytes(input, 3, 0, 0, &length) != 3 || length != 3) return 20;
    output[3] = 99;
    length = 101;
    if (copyBytes(input, 3, output, 5, &length) != 0 ||
        length != 3 || output[3] != 99) return 21;
    uint8_t octets[256], wide_output[257];
    for (size_t i = 0; i < 256; ++i) octets[i] = (uint8_t)i;
    if (sumString(octets, 256) != 32640 || sumString(0, 0) != 0) return 22;
    for (size_t i = 0; i < 257; ++i) wide_output[i] = 99;
    length = 101;
    if (copyString(octets, 256, wide_output, 255, &length) != 3 ||
        length != 256 || wide_output[0] != 99) return 23;
    if (copyString(octets, 256, wide_output, 256, &length) != 0 || length != 256) return 24;
    for (size_t i = 0; i < 256; ++i) if (wide_output[i] != octets[i]) return 25;
    if (copyString(0, 0, 0, 0, &length) != 0 || length != 0) return 26;
    wide_output[0] = 99;
    length = 101;
    if (escapeString(octets, 256, wide_output, 256, &length) != 3 ||
        length != 257 || wide_output[0] != 99) return 27;
    if (escapeString(octets, 256, wide_output, 257, &length) != 0 || length != 257) return 28;
    if (wide_output[0] != 0 || wide_output[1] != 0 || wide_output[2] != 1 ||
        wide_output[256] != 255) return 29;
    uint8_t word_output[8];
    for (size_t i = 0; i < 8; ++i) word_output[i] = 99;
    length = 101;
    if (keyed(input, 3, 0, 42, word_output, 5, &length) != 3 ||
        length != 6 || word_output[0] != 99) return 30;
    if (keyed(input, 3, 0, 42, word_output, 6, &length) != 0 || length != 6 ||
        word_output[0] != 0 || word_output[1] != 42 || word_output[2] != 17 ||
        word_output[3] != 0 || word_output[4] != 42 || word_output[5] != 45) return 31;
    if (stringKeyed(input, 3, 0, 42, word_output, 6, &length) != 0 || length != 6 ||
        word_output[0] != 0 || word_output[5] != 45) return 32;
    if (keyed(input, 3, 0x100, 9, word_output, 4, &length) != 0 || length != 4 ||
        word_output[0] != 0 || word_output[1] != 17 || word_output[2] != 0 ||
        word_output[3] != 12) return 33;
    if (keyed(0, 0, 0, 7, word_output, 1, &length) != 0 || length != 1 ||
        word_output[0] != 7) return 34;
    if (five(input, 3, 1, 99, 3, 98, 5, word_output, 4, &length) != 0 ||
        length != 4 || word_output[0] != 0 || word_output[1] != 17 ||
        word_output[2] != 0 || word_output[3] != 9) return 35;
    return 0;
}

#ifndef TEST_WASM
int main(void) { return check_list_output() != 0; }
#endif
