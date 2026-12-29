// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int itemParse(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                     size_t *, uint64_t *, size_t);

static uint64_t scratch[262145];

static void token(uint8_t *out, uint8_t kind, uint64_t first, uint64_t end) {
    out[0] = kind;
    for (unsigned i = 0; i < 8; ++i) {
        out[1 + i] = (uint8_t)(first >> (8 * i));
        out[9 + i] = (uint8_t)(end >> (8 * i));
    }
}

static uint64_t word(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static int equal(const uint8_t *bytes, size_t index, uint8_t kind,
                 uint64_t first, uint64_t end) {
    const uint8_t *row = bytes + index * 17;
    return row[0] == kind && word(row + 1) == first && word(row + 9) == end;
}

static int run(const uint8_t *input, size_t count, uint8_t *output,
               size_t *length) {
    return itemParse(input, count * 17, (uint32_t)(count + 1), output, 4096,
                     length, scratch, 262144);
}

int check_item_parse(void) {
    uint8_t input[200 * 17], output[4096];
    size_t length = 0;
    scratch[262144] = UINT64_C(0x123456789abcdef0);
    token(input, 1, 0, 1);
    token(input + 17, 1, 2, 3);
    token(input + 34, 1, 4, 5);
    token(input + 51, 5, 5, 5);
    if (run(input, 4, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 0, 1) || !equal(output, 1, 1, 2, 3) ||
        !equal(output, 2, 4, 0, 3) || !equal(output, 3, 1, 4, 5) ||
        !equal(output, 4, 4, 0, 5))
        return 1;
    if (itemParse(input, 4 * 17, 4, output, 4096, &length, scratch,
                  262144) != 0 || length != 85)
        return 7;
    if (itemParse(input, 4 * 17, 3, output, 4096, &length, scratch,
                  262144) != 4 || length != 1 || output[0] != 3)
        return 15;
    if (itemParse(input, 16, 2, output, 4096, &length, scratch,
                  262144) != 4 || length != 1 || output[0] != 1)
        return 8;
    token(input, 1, UINT64_C(0x100000002), UINT64_C(0x100000003));
    token(input + 17, 5, UINT64_C(0x100000003), UINT64_C(0x100000003));
    if (run(input, 2, output, &length) != 0 || length != 17 ||
        !equal(output, 0, 1, UINT64_C(0x100000002), UINT64_C(0x100000003)))
        return 26;

    token(input, 1, 0, 1);
    token(input + 17, 40, 2, 3);
    token(input + 34, 1, 3, 4);
    token(input + 51, 1, 5, 6);
    token(input + 68, 41, 6, 7);
    token(input + 85, 5, 7, 7);
    if (run(input, 6, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 0, 1) || !equal(output, 1, 1, 3, 4) ||
        !equal(output, 2, 1, 5, 6) || !equal(output, 3, 4, 2, 7) ||
        !equal(output, 4, 4, 0, 7))
        return 2;

    token(input, 3, 0, 1);
    token(input + 17, 1, 2, 3);
    token(input + 34, 5, 3, 3);
    if (run(input, 3, output, &length) != 0 || length != 51 ||
        !equal(output, 0, 3, 0, 1) || !equal(output, 1, 1, 2, 3) ||
        !equal(output, 2, 4, 0, 3))
        return 10;
    token(input, 1, 0, 1);
    token(input + 17, 38, 2, 3);
    token(input + 34, 1, 4, 5);
    token(input + 51, 5, 5, 5);
    if (run(input, 4, output, &length) != 0 || length != 85 ||
        !equal(output, 1, 3, 2, 3) || !equal(output, 4, 4, 0, 5))
        return 25;
    token(input, 40, 0, 1);
    token(input + 17, 40, 1, 2);
    token(input + 34, 1, 2, 3);
    token(input + 51, 41, 3, 4);
    token(input + 68, 41, 4, 5);
    token(input + 85, 5, 5, 5);
    if (run(input, 6, output, &length) != 0 || length != 17 ||
        !equal(output, 0, 1, 2, 3))
        return 11;
    token(input + 51, 1, 4, 5);
    token(input + 68, 41, 5, 6);
    token(input + 85, 41, 6, 7);
    token(input + 102, 5, 7, 7);
    if (run(input, 7, output, &length) != 0 || length != 51 ||
        !equal(output, 0, 1, 2, 3) || !equal(output, 1, 1, 4, 5) ||
        !equal(output, 2, 4, 0, 7))
        return 18;
    token(input, 1, 0, 1);
    token(input + 17, 40, 2, 3);
    token(input + 34, 2, 3, 4);
    token(input + 51, 41, 4, 5);
    token(input + 68, 5, 5, 5);
    if (run(input, 5, output, &length) != 0 || length != 51 ||
        !equal(output, 1, 2, 3, 4) || !equal(output, 2, 4, 0, 5))
        return 19;

    token(input, 41, 0, 1);
    token(input + 17, 5, 1, 1);
    if (run(input, 2, output, &length) != 4 || length != 1 || output[0] != 1)
        return 3;
    token(input, 40, 0, 1);
    token(input + 17, 1, 1, 2);
    token(input + 34, 5, 2, 2);
    if (run(input, 3, output, &length) != 4 || length != 1 || output[0] != 1)
        return 23;
    token(input, 1, 0, 1);
    token(input + 17, 40, 2, 3);
    token(input + 34, 41, 3, 4);
    token(input + 51, 5, 4, 4);
    if (run(input, 4, output, &length) != 4 || length != 1 || output[0] != 1)
        return 24;
    token(input, 59, 0, 1);
    token(input + 17, 5, 1, 1);
    if (run(input, 2, output, &length) != 4 || length != 1 || output[0] != 2)
        return 4;
    token(input, 251, 0, 0);
    if (run(input, 1, output, &length) != 4 || length != 1 || output[0] != 251)
        return 12;
    token(input, 250, 0, 0);
    if (run(input, 1, output, &length) != 4 || length != 1 || output[0] != 250)
        return 16;
    token(input, 248, 0, 0);
    if (run(input, 1, output, &length) != 4 || length != 1 || output[0] != 248)
        return 17;
    for (size_t i = 0; i < 63; ++i)
        token(input + i * 17, 1, 2 * i, 2 * i + 1);
    token(input + 63 * 17, 5, 126, 126);
    if (run(input, 64, output, &length) != 0 || length != 125 * 17 ||
        !equal(output, 124, 4, 0, 125))
        return 9;
    token(input + 63 * 17, 1, 126, 127);
    token(input + 64 * 17, 5, 128, 128);
    if (run(input, 65, output, &length) != 4 || length != 1 || output[0] != 4)
        return 5;
    for (size_t i = 0; i < 63; ++i)
        token(input + i * 17, 40, i, i + 1);
    token(input + 63 * 17, 1, 63, 64);
    for (size_t i = 0; i < 63; ++i)
        token(input + (64 + i) * 17, 41, 64 + i, 65 + i);
    token(input + 127 * 17, 5, 127, 127);
    if (run(input, 128, output, &length) != 0 || length != 17 ||
        !equal(output, 0, 1, 63, 64))
        return 13;
    for (size_t i = 0; i < 64; ++i)
        token(input + i * 17, 40, i, i + 1);
    token(input + 64 * 17, 1, 64, 65);
    for (size_t i = 0; i < 64; ++i)
        token(input + (65 + i) * 17, 41, 65 + i, 66 + i);
    token(input + 129 * 17, 5, 129, 129);
    if (run(input, 130, output, &length) != 4 || length != 1 || output[0] != 4)
        return 14;
    for (size_t i = 0; i < 32; ++i) {
        size_t at = i * 5, first = i * 6;
        token(input + at * 17, 40, first, first + 1);
        token(input + (at + 1) * 17, 40, first + 1, first + 2);
        token(input + (at + 2) * 17, 1, first + 2, first + 3);
        token(input + (at + 3) * 17, 41, first + 3, first + 4);
        token(input + (at + 4) * 17, 41, first + 4, first + 5);
    }
    token(input + 160 * 17, 5, 192, 192);
    if (run(input, 161, output, &length) != 0 || length != 63 * 17 ||
        !equal(output, 0, 1, 2, 3) || !equal(output, 62, 4, 0, 191))
        return 20;
    for (size_t i = 0; i < 62; ++i) {
        token(input + (2 * i) * 17, 1, 3 * i, 3 * i + 1);
        token(input + (2 * i + 1) * 17, 40, 3 * i + 2, 3 * i + 3);
    }
    token(input + 124 * 17, 1, 186, 187);
    for (size_t i = 0; i < 62; ++i)
        token(input + (125 + i) * 17, 41, 187 + i, 188 + i);
    token(input + 187 * 17, 5, 249, 249);
    if (run(input, 188, output, &length) != 0 || length != 125 * 17 ||
        !equal(output, 124, 4, 0, 249))
        return 21;
    token(input + 124 * 17, 1, 186, 187);
    token(input + 125 * 17, 40, 188, 189);
    token(input + 126 * 17, 1, 189, 190);
    for (size_t i = 0; i < 63; ++i)
        token(input + (127 + i) * 17, 41, 190 + i, 191 + i);
    token(input + 190 * 17, 5, 253, 253);
    if (run(input, 191, output, &length) != 4 || length != 1 || output[0] != 4)
        return 22;
    return scratch[262144] == UINT64_C(0x123456789abcdef0) ? 0 : 6;
}

#ifndef SIGMAL_WASM
int main(void) { return check_item_parse(); }
#endif
