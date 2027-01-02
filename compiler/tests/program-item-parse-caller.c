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
    token(input, 38, 0, 1);
    token(input + 17, 123, 1, 2);
    token(input + 34, 1, 2, 3);
    token(input + 51, 58, 3, 4);
    token(input + 68, 1, 4, 5);
    token(input + 85, 59, 5, 6);
    token(input + 102, 1, 7, 8);
    token(input + 119, 58, 8, 9);
    token(input + 136, 1, 9, 10);
    token(input + 153, 59, 10, 11);
    token(input + 170, 125, 11, 12);
    token(input + 187, 5, 12, 12);
    if (run(input, 12, output, &length) != 0 || length != 6 * 17 ||
        !equal(output, 0, 24, 0, 1) ||
        !equal(output, 1, 1, 4, 5) ||
        !equal(output, 2, 25, 2, 3) ||
        !equal(output, 3, 1, 9, 10) ||
        !equal(output, 4, 25, 7, 8) ||
        !equal(output, 5, 27, 0, 12))
        return 160;
    token(input + 51, 61, 3, 4);
    token(input + 85, 125, 5, 6);
    token(input + 102, 5, 6, 6);
    if (run(input, 7, output, &length) != 0 || length != 5 * 17 ||
        !equal(output, 1, 29, 2, 3) ||
        !equal(output, 3, 26, 2, 3))
        return 161;
    token(input + 34, 125, 2, 3);
    token(input + 51, 5, 3, 3);
    if (run(input, 4, output, &length) != 4 ||
        length != 1 || output[0] != 2)
        return 162;
    token(input, 38, 0, 1);
    token(input + 17, 123, 1, 2);
    token(input + 34, 1, 2, 3);
    token(input + 51, 58, 3, 4);
    token(input + 68, 11, 4, 9);
    token(input + 85, 2, 7, 8);
    token(input + 102, 59, 9, 10);
    token(input + 119, 125, 10, 11);
    token(input + 136, 5, 11, 11);
    if (run(input, 9, output, &length) != 0 || length != 5 * 17 ||
        !equal(output, 0, 24, 0, 1) ||
        !equal(output, 1, 2, 7, 8) ||
        !equal(output, 2, 11, 4, 9) ||
        !equal(output, 3, 25, 2, 3) ||
        !equal(output, 4, 27, 0, 11))
        return 163;
    token(input, 1, 0, 1);
    token(input + 17, 1, 2, 3);
    token(input + 34, 46, 3, 4);
    token(input + 51, 1, 4, 5);
    token(input + 68, 5, 5, 5);
    if (run(input, 5, output, &length) != 0 || length != 4 * 17 ||
        !equal(output, 0, 1, 0, 1) ||
        !equal(output, 1, 1, 2, 3) ||
        !equal(output, 2, 15, 4, 5) ||
        !equal(output, 3, 4, 0, 5))
        return 130;
    token(input, 123, 0, 1);
    token(input + 17, 1, 2, 3);
    token(input + 34, 61, 4, 5);
    token(input + 51, 2, 6, 7);
    token(input + 68, 59, 7, 8);
    token(input + 85, 1, 9, 10);
    token(input + 102, 125, 11, 12);
    token(input + 119, 5, 12, 12);
    if (run(input, 8, output, &length) != 0 || length != 7 * 17 ||
        !equal(output, 0, 22, 0, 1) ||
        !equal(output, 1, 30, 2, 3) ||
        !equal(output, 2, 2, 6, 7) ||
        !equal(output, 3, 20, 2, 3) ||
        !equal(output, 4, 1, 9, 10) ||
        !equal(output, 5, 21, 2, 10) ||
        !equal(output, 6, 23, 0, 12))
        return 136;
    token(input + 85, 1, 9, 10);
    token(input + 102, 61, 11, 12);
    token(input + 119, 2, 13, 14);
    token(input + 136, 59, 14, 15);
    token(input + 153, 1, 16, 17);
    token(input + 170, 125, 18, 19);
    token(input + 187, 5, 19, 19);
    if (run(input, 12, output, &length) != 0 || length != 11 * 17 ||
        !equal(output, 4, 30, 9, 10) ||
        !equal(output, 5, 2, 13, 14) ||
        !equal(output, 6, 20, 9, 10) ||
        !equal(output, 7, 1, 16, 17) ||
        !equal(output, 8, 21, 9, 17) ||
        !equal(output, 9, 21, 2, 17) ||
        !equal(output, 10, 23, 0, 19))
        return 138;
    for (size_t names = 61; names <= 63; ++names) {
        size_t count = 0;
        const uint8_t open[] = {123, 1, 61, 2, 59};
        for (size_t i = 0; i < sizeof open; ++i, ++count)
            token(input + count * 17, open[i], 2 * count, 2 * count + 1);
        for (size_t i = 0; i < names; ++i, ++count)
            token(input + count * 17, 1, 2 * count, 2 * count + 1);
        token(input + count * 17, 125, 2 * count, 2 * count + 1);
        ++count;
        token(input + count * 17, 5, 2 * count, 2 * count);
        ++count;
        int status = run(input, count, output, &length);
        if (names == 61) {
            if (status != 0 || length != (2 * names + 5) * 17 ||
                !equal(output, 2 * names + 4, 23, 0, 2 * count - 3))
                return 139;
        } else if (status != 4 || length != 1 || output[0] != 4) {
            return 140;
        }
    }
    token(input + 17, 1, 2, 5);
    token(input + 34, 128, 6, 8);
    token(input + 51, 1, 9, 10);
    token(input + 68, 61, 11, 12);
    token(input + 85, 2, 13, 14);
    token(input + 102, 59, 14, 15);
    token(input + 119, 1, 16, 17);
    token(input + 136, 125, 18, 19);
    token(input + 153, 5, 19, 19);
    if (run(input, 10, output, &length) != 4 ||
        length != 1 || output[0] != 1)
        return 137;
    token(input, 15, 0, 1);
    token(input + 17, 5, 1, 1);
    if (run(input, 2, output, &length) != 4 ||
        length != 1 || output[0] != 2)
        return 131;
    token(input, 1, 0, 1);
    token(input + 17, 46, 1, 1);
    token(input + 34, 1, 1, 2);
    token(input + 51, 5, 2, 2);
    if (run(input, 4, output, &length) != 4 ||
        length != 1 || output[0] != 1)
        return 132;
    token(input + 17, 46, 1, 2);
    if (run(input, 4, output, &length) != 4 ||
        length != 1 || output[0] != 1)
        return 133;
    token(input + 34, 251, 0, 0);
    if (run(input, 3, output, &length) != 4 ||
        length != 1 || output[0] != 251)
        return 134;
    token(input, 11, 0, 7);
    token(input + 17, 251, 0, 0);
    if (run(input, 2, output, &length) != 4 ||
        length != 1 || output[0] != 251)
        return 135;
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
    token(input, 11, 0, 7);
    token(input + 17, 2, 4, 5);
    token(input + 34, 5, 7, 7);
    if (run(input, 3, output, &length) != 0 || length != 34 ||
        !equal(output, 0, 2, 4, 5) || !equal(output, 1, 11, 0, 7))
        return 90;
    if (itemParse(input, 3 * 17, 2, output, 4096, &length, scratch,
                  262144) != 0 || length != 34 ||
        itemParse(input, 3 * 17, 1, output, 4096, &length, scratch,
                  262144) != 4 || length != 1 || output[0] != 3)
        return 91;
    token(input + 17, 2, 7, 8);
    if (run(input, 3, output, &length) != 4 || length != 1 || output[0] != 1)
        return 92;
    token(input, 40, 0, 1);
    token(input + 17, 11, 1, 8);
    token(input + 34, 2, 5, 6);
    token(input + 51, 41, 8, 9);
    token(input + 68, 5, 9, 9);
    if (run(input, 5, output, &length) != 0 || length != 34 ||
        !equal(output, 0, 2, 5, 6) || !equal(output, 1, 11, 0, 9))
        return 93;
    token(input, 11, UINT64_C(0x100000002), UINT64_C(0x100000009));
    token(input + 17, 2, UINT64_C(0x100000006), UINT64_C(0x100000007));
    token(input + 34, 5, UINT64_C(0x100000009), UINT64_C(0x100000009));
    if (run(input, 3, output, &length) != 0 || length != 34 ||
        !equal(output, 1, 11, UINT64_C(0x100000002),
               UINT64_C(0x100000009)))
        return 94;
    token(input, 92, 0, 1);
    token(input + 17, 40, 2, 3);
    token(input + 34, 1, 3, 4);
    token(input + 51, 58, 5, 6);
    token(input + 68, 1, 7, 10);
    token(input + 85, 41, 10, 11);
    token(input + 102, 128, 12, 14);
    token(input + 119, 1, 15, 18);
    token(input + 136, 61, 19, 20);
    token(input + 153, 1, 21, 22);
    token(input + 170, 5, 22, 22);
    if (run(input, 11, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 7, 10) || !equal(output, 1, 6, 3, 4) ||
        !equal(output, 2, 1, 15, 18) || !equal(output, 3, 1, 21, 22) ||
        !equal(output, 4, 7, 0, 22))
        return 40;
    if (itemParse(input, 11 * 17, 10, output, 4096, &length, scratch,
                  262144) != 4 || length != 1 || output[0] != 3)
        return 41;
    token(input + 136, 5, 18, 18);
    if (run(input, 9, output, &length) != 4 || length != 1 || output[0] != 2)
        return 42;
    token(input + 136, 61, 19, 20);
    token(input + 153, 5, 20, 20);
    if (run(input, 10, output, &length) != 4 || length != 1 || output[0] != 1)
        return 43;
    token(input + 17, 251, 0, 0);
    if (run(input, 2, output, &length) != 4 || length != 1 || output[0] != 251)
        return 44;
    token(input + 17, 128, 2, 4);
    token(input + 34, 5, 4, 4);
    if (run(input, 3, output, &length) != 4 || length != 1 || output[0] != 1)
        return 45;
    token(input + 17, 40, 2, 3);
    token(input + 34, 1, 3, 4);
    token(input + 51, 58, 4, 5);
    token(input + 68, 1, 5, 6);
    token(input + 85, 41, 6, 7);
    token(input + 102, 40, 7, 8);
    token(input + 119, 5, 8, 8);
    if (run(input, 8, output, &length) != 4 || length != 1 || output[0] != 1)
        return 46;
    static const struct {
        uint8_t kind;
        uint64_t first, end;
    } multi[] = {
        {92, 0, 1}, {40, 2, 3}, {1, 3, 4}, {58, 5, 6},
        {1, 7, 8}, {41, 8, 9}, {40, 10, 11}, {1, 11, 12},
        {58, 13, 14}, {1, 15, 16}, {41, 16, 17}, {128, 18, 20},
        {1, 21, 22}, {61, 23, 24}, {1, 25, 26}, {5, 26, 26},
    };
    for (size_t i = 0; i < sizeof(multi) / sizeof(multi[0]); ++i)
        token(input + i * 17, multi[i].kind, multi[i].first, multi[i].end);
    if (run(input, sizeof(multi) / sizeof(multi[0]), output, &length) != 0 ||
        length != 8 * 17 ||
        !equal(output, 0, 1, 7, 8) ||
        !equal(output, 1, 6, 3, 4) ||
        !equal(output, 2, 1, 15, 16) ||
        !equal(output, 3, 6, 11, 12) ||
        !equal(output, 4, 1, 21, 22) ||
        !equal(output, 5, 1, 25, 26) ||
        !equal(output, 6, 7, 0, 26) ||
        !equal(output, 7, 7, 3, 26))
        return 47;
    token(input + 2 * 17, 95, 3, 4);
    token(input + 7 * 17, 95, 11, 12);
    if (run(input, sizeof(multi) / sizeof(multi[0]), output, &length) != 0 ||
        length != 8 * 17 || !equal(output, 1, 6, 3, 4) ||
        !equal(output, 3, 6, 11, 12) ||
        !equal(output, 6, 7, 0, 26) || !equal(output, 7, 7, 3, 26))
        return 189;
    static const uint8_t nested_call[] = {
        1, 40, 92, 40, 1, 58, 1, 41, 128, 1, 61, 1, 41, 1, 5,
    };
    for (size_t i = 0; i < sizeof(nested_call); ++i)
        token(input + i * 17, nested_call[i], i, i + (i < 14));
    if (run(input, sizeof(nested_call), output, &length) != 0 ||
        length != 9 * 17 || !equal(output, 5, 7, 1, 13) ||
        !equal(output, 6, 4, 0, 13) || !equal(output, 8, 4, 0, 14))
        return 215;
    token(input, 1, UINT64_C(0x100000002), UINT64_C(0x100000003));
    token(input + 17, 5, UINT64_C(0x100000003), UINT64_C(0x100000003));
    if (run(input, 2, output, &length) != 0 || length != 17 ||
        !equal(output, 0, 1, UINT64_C(0x100000002), UINT64_C(0x100000003)))
        return 26;

    token(input, 1, 0, 1);
    token(input + 17, 5, 1, 1);
    token(input + 34, 5, 1, 1);
    if (run(input, 3, output, &length) != 4 || length != 1 || output[0] != 1)
        return 216;

    token(input, 1, 0, 1);
    token(input + 17, 128, 2, 4);
    token(input + 34, 1, 5, 6);
    token(input + 51, 128, 7, 9);
    token(input + 68, 1, 10, 11);
    token(input + 85, 5, 11, 11);
    if (run(input, 6, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 0, 1) || !equal(output, 1, 1, 5, 6) ||
        !equal(output, 2, 1, 10, 11) || !equal(output, 3, 5, 5, 11) ||
        !equal(output, 4, 5, 0, 11))
        return 27;
    token(input, 40, 0, 1);
    token(input + 17, 1, 1, 2);
    token(input + 34, 128, 3, 5);
    token(input + 51, 1, 6, 7);
    token(input + 68, 41, 7, 8);
    token(input + 85, 128, 9, 11);
    token(input + 102, 1, 12, 13);
    token(input + 119, 5, 13, 13);
    if (run(input, 8, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 1, 2) || !equal(output, 1, 1, 6, 7) ||
        !equal(output, 2, 5, 0, 8) || !equal(output, 3, 1, 12, 13) ||
        !equal(output, 4, 5, 0, 13))
        return 30;
    token(input, 1, 0, 1);
    token(input + 17, 1, 2, 3);
    token(input + 34, 128, 4, 6);
    token(input + 51, 1, 7, 8);
    token(input + 68, 5, 8, 8);
    if (run(input, 5, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 0, 1) || !equal(output, 1, 1, 2, 3) ||
        !equal(output, 2, 4, 0, 3) || !equal(output, 3, 1, 7, 8) ||
        !equal(output, 4, 5, 0, 8))
        return 31;
    token(input + 17, 128, 2, 4);
    token(input + 34, 1, 5, 6);
    token(input + 51, 1, 7, 8);
    if (run(input, 5, output, &length) != 0 || length != 85 ||
        !equal(output, 0, 1, 0, 1) || !equal(output, 1, 1, 5, 6) ||
        !equal(output, 2, 1, 7, 8) || !equal(output, 3, 4, 5, 8) ||
        !equal(output, 4, 5, 0, 8))
        return 32;
    token(input, 1, 0, 1);
    token(input + 17, 128, 2, 4);
    token(input + 34, 1, 5, 6);
    token(input + 51, 40, 7, 8);
    token(input + 68, 1, 8, 9);
    token(input + 85, 128, 10, 12);
    token(input + 102, 1, 13, 14);
    token(input + 119, 41, 14, 15);
    token(input + 136, 128, 16, 18);
    token(input + 153, 1, 19, 20);
    token(input + 170, 5, 20, 20);
    if (run(input, 11, output, &length) != 0 || length != 9 * 17 ||
        !equal(output, 4, 5, 7, 15) || !equal(output, 5, 4, 5, 15) ||
        !equal(output, 7, 5, 5, 20) || !equal(output, 8, 5, 0, 20))
        return 39;
    for (size_t i = 0; i < 62; ++i) {
        token(input + (2 * i) * 17, 1, 5 * i, 5 * i + 1);
        token(input + (2 * i + 1) * 17, 128, 5 * i + 2, 5 * i + 4);
    }
    token(input + 124 * 17, 1, 310, 311);
    token(input + 125 * 17, 5, 311, 311);
    if (run(input, 126, output, &length) != 0 || length != 125 * 17 ||
        !equal(output, 124, 5, 0, 311))
        return 33;
    token(input + 125 * 17, 128, 312, 314);
    token(input + 126 * 17, 1, 315, 316);
    token(input + 127 * 17, 5, 316, 316);
    if (run(input, 128, output, &length) != 4 || length != 1 || output[0] != 4)
        return 34;
    for (size_t groups = 62; groups <= 63; ++groups) {
        size_t count = 0;
        uint64_t at = 0;
        for (size_t i = 0; i < groups; ++i) {
            token(input + 17 * count++, 40, at, at + 1);
            ++at;
        }
        token(input + 17 * count++, 1, at, at + 1);
        at += 2;
        token(input + 17 * count++, 128, at, at + 2);
        at += 3;
        token(input + 17 * count++, 1, at, at + 1);
        ++at;
        for (size_t i = 0; i < groups; ++i) {
            token(input + 17 * count++, 41, at, at + 1);
            ++at;
        }
        token(input + 17 * count++, 5, at, at);
        int status = run(input, count, output, &length);
        if (groups == 62 && (status != 0 || length != 51))
            return 35;
        if (groups == 63 && (status != 4 || length != 1 || output[0] != 4))
            return 36;
    }
    for (size_t pairs = 31; pairs <= 32; ++pairs) {
        size_t count = 0;
        uint64_t at = 0;
        for (size_t i = 0; i < pairs; ++i) {
            token(input + 17 * count++, 1, at, at + 1);
            at += 2;
            token(input + 17 * count++, 128, at, at + 2);
            at += 3;
            token(input + 17 * count++, 40, at, at + 1);
            ++at;
        }
        token(input + 17 * count++, 1, at, at + 1);
        ++at;
        for (size_t i = 0; i < pairs; ++i) {
            token(input + 17 * count++, 41, at, at + 1);
            ++at;
        }
        token(input + 17 * count++, 5, at, at);
        int status = run(input, count, output, &length);
        if (pairs == 31 && (status != 0 || length != 63 * 17))
            return 37;
        if (pairs == 32 && (status != 4 || length != 1 || output[0] != 4))
            return 38;
    }
    token(input, 1, 0, 1);
    token(input + 17, 128, 2, 4);
    token(input + 34, 5, 4, 4);
    if (run(input, 3, output, &length) != 4 || length != 1 || output[0] != 1)
        return 28;
    token(input, 128, 0, 2);
    token(input + 17, 1, 3, 4);
    token(input + 34, 5, 4, 4);
    if (run(input, 3, output, &length) != 4 || length != 1 || output[0] != 1)
        return 29;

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
    static const struct {
        uint8_t kind;
        uint64_t first, end;
    } match[] = {
        {94, 0, 1}, {1, 2, 3}, {123, 4, 5},
        {1, 6, 10}, {129, 11, 13}, {2, 14, 15}, {59, 15, 16},
        {1, 17, 18}, {1, 19, 20}, {129, 21, 23},
        {1, 24, 25}, {59, 25, 26}, {125, 27, 28}, {5, 28, 28},
    };
    for (size_t i = 0; i < sizeof(match) / sizeof(match[0]); ++i)
        token(input + i * 17, match[i].kind, match[i].first, match[i].end);
    if (run(input, sizeof(match) / sizeof(match[0]), output, &length) != 0 ||
        length != 8 * 17 || !equal(output, 0, 1, 2, 3) ||
        !equal(output, 1, 12, 6, 10) || !equal(output, 2, 2, 14, 15) ||
        !equal(output, 3, 13, 17, 18) || !equal(output, 4, 6, 19, 20) ||
        !equal(output, 5, 1, 24, 25) || !equal(output, 6, 7, 19, 25) ||
        !equal(output, 7, 14, 0, 28))
        return 95;
    token(input + 3 * 17, 2, 6, 10);
    if (run(input, sizeof(match) / sizeof(match[0]), output, &length) != 4 ||
        length != 1 || output[0] != 1)
        return 96;
    token(input, 1, 0, 1);
    for (size_t i = 0; i < sizeof(match) / sizeof(match[0]); ++i)
        token(input + (i + 1) * 17, match[i].kind,
              match[i].first + 2, match[i].end + 2);
    if (run(input, 1 + sizeof(match) / sizeof(match[0]), output,
            &length) != 0 || length != 10 * 17 ||
        !equal(output, 8, 14, 2, 30) || !equal(output, 9, 4, 0, 30))
        return 97;
    static const struct {
        uint8_t kind;
        uint64_t first, end;
    } nullary_match[] = {
        {94, 0, 1}, {1, 2, 3}, {123, 4, 5},
        {1, 6, 10}, {129, 11, 13}, {2, 14, 15}, {59, 15, 16},
        {1, 17, 22}, {129, 23, 25}, {2, 26, 27}, {59, 27, 28},
        {125, 29, 30}, {5, 30, 30},
    };
    for (size_t i = 0; i < sizeof(nullary_match) / sizeof(nullary_match[0]); ++i)
        token(input + i * 17, nullary_match[i].kind,
              nullary_match[i].first, nullary_match[i].end);
    if (run(input, sizeof(nullary_match) / sizeof(nullary_match[0]),
            output, &length) != 0 || length != 6 * 17 ||
        !equal(output, 0, 1, 2, 3) || !equal(output, 1, 12, 6, 10) ||
        !equal(output, 2, 2, 14, 15) || !equal(output, 3, 13, 17, 22) ||
        !equal(output, 4, 2, 26, 27) || !equal(output, 5, 14, 0, 30))
        return 180;
    static const struct {
        uint8_t kind;
        uint64_t first, end;
    } enum_type[] = {
        {35, 0, 1}, {123, 1, 2}, {1, 2, 6}, {59, 6, 7},
        {1, 7, 12}, {59, 12, 13}, {125, 13, 14}, {5, 14, 14},
    };
    for (size_t i = 0; i < sizeof(enum_type) / sizeof(enum_type[0]); ++i)
        token(input + i * 17, enum_type[i].kind,
              enum_type[i].first, enum_type[i].end);
    if (run(input, sizeof(enum_type) / sizeof(enum_type[0]),
            output, &length) != 0 || length != 3 * 17 ||
        !equal(output, 0, 17, 2, 6) ||
        !equal(output, 1, 17, 7, 12) ||
        !equal(output, 2, 18, 0, 14))
        return 181;
    static const struct {
        uint8_t kind;
        uint64_t first, end;
    } enum_fields[] = {
        {35, 0, 1}, {123, 1, 2}, {1, 2, 6},
        {40, 6, 7}, {1, 7, 8}, {58, 8, 9}, {1, 9, 12}, {41, 12, 13},
        {40, 13, 14}, {1, 14, 15}, {58, 15, 16}, {1, 16, 19},
        {41, 19, 20}, {59, 20, 21}, {125, 21, 22}, {5, 22, 22},
    };
    for (size_t i = 0; i < sizeof(enum_fields) / sizeof(enum_fields[0]); ++i)
        token(input + i * 17, enum_fields[i].kind,
              enum_fields[i].first, enum_fields[i].end);
    if (run(input, sizeof(enum_fields) / sizeof(enum_fields[0]),
            output, &length) != 0 || length != 8 * 17 ||
        !equal(output, 0, 17, 2, 6) ||
        !equal(output, 1, 1, 9, 12) ||
        !equal(output, 2, 6, 7, 8) ||
        !equal(output, 3, 1, 16, 19) ||
        !equal(output, 4, 6, 14, 15) ||
        !equal(output, 5, 7, 14, 21) ||
        !equal(output, 6, 7, 7, 21) ||
        !equal(output, 7, 18, 0, 22))
        return 187;
    token(input + 4 * 17, 95, 7, 8);
    if (run(input, sizeof(enum_fields) / sizeof(enum_fields[0]),
            output, &length) != 4 || length != 1 || output[0] != 2)
        return 188;
    token(input + 4 * 17, 1, 7, 8);
    token(input + 5 * 17, 123, 8, 9);
    if (run(input, sizeof(enum_fields) / sizeof(enum_fields[0]),
            output, &length) != 4 || length != 1 || output[0] != 2)
        return 189;
    {
        const uint8_t kinds[] = {35, 123, 1, 40, 1, 58, 38, 123, 1,
                                 58, 1, 59, 125, 41, 59, 125, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 8 * 17 ||
            !equal(output, 0, 17, 2, 3) ||
            !equal(output, 1, 24, 6, 7) ||
            !equal(output, 2, 1, 10, 11) ||
            !equal(output, 3, 25, 8, 9) ||
            !equal(output, 4, 27, 6, 13) ||
            !equal(output, 5, 6, 4, 5) ||
            !equal(output, 6, 7, 4, 15) ||
            !equal(output, 7, 18, 0, 16))
            return 211;
    }
    {
        const uint8_t kinds[] = {35, 123, 1, 40, 1, 58, 38, 123, 1,
                                 58, 35, 123, 1, 59, 125, 59, 125,
                                 41, 59, 125, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 4 ||
            length != 1 || output[0] != 2)
            return 212;
    }
    for (unsigned names = 62; names <= 63; ++names) {
        size_t count = 0;
        static const uint8_t prefix[] = {35, 123, 1, 40, 1, 58};
        static const uint8_t suffix[] = {41, 59, 125};
        for (size_t i = 0; i < sizeof(prefix); ++i, ++count)
            token(input + count * 17, prefix[i], count, count + 1);
        for (unsigned i = 0; i < names; ++i, ++count)
            token(input + count * 17, 1, count, count + 1);
        for (size_t i = 0; i < sizeof(suffix); ++i, ++count)
            token(input + count * 17, suffix[i], count, count + 1);
        token(input + count * 17, 5, count, count);
        ++count;
        int status = run(input, count, output, &length);
        if (names == 62 && status != 0)
            return 190;
        if (names == 63 && (status != 4 || length != 1 || output[0] != 4))
            return 191;
    }
    token(input, 35, 0, 1);
    token(input + 17, 123, 1, 2);
    token(input + 34, 125, 2, 3);
    token(input + 51, 5, 3, 3);
    if (run(input, 4, output, &length) != 0 || length != 17 ||
        !equal(output, 0, 18, 0, 3))
        return 182;
    static const struct {
        uint8_t kind;
        uint64_t first, end;
    } list_match[] = {
        {94, 0, 1}, {1, 2, 3}, {123, 4, 5},
        {1, 6, 9}, {129, 10, 12}, {2, 13, 14}, {59, 14, 15},
        {1, 16, 20}, {1, 21, 22}, {1, 23, 25}, {129, 26, 28},
        {1, 29, 30}, {59, 30, 31}, {125, 32, 33}, {5, 33, 33},
    };
    for (size_t i = 0; i < sizeof(list_match) / sizeof(list_match[0]); ++i)
        token(input + i * 17, list_match[i].kind,
              list_match[i].first, list_match[i].end);
    if (run(input, sizeof(list_match) / sizeof(list_match[0]),
            output, &length) != 0 || length != 10 * 17 ||
        !equal(output, 3, 13, 16, 20) ||
        !equal(output, 4, 6, 21, 22) ||
        !equal(output, 5, 6, 23, 25) ||
        !equal(output, 6, 1, 29, 30) ||
        !equal(output, 7, 7, 23, 30) ||
        !equal(output, 8, 7, 21, 30) ||
        !equal(output, 9, 14, 0, 33))
        return 115;
    token(input + 8 * 17, 95, 21, 22);
    token(input + 9 * 17, 95, 23, 24);
    if (run(input, sizeof(list_match) / sizeof(list_match[0]),
            output, &length) != 0 || length != 10 * 17 ||
        !equal(output, 4, 6, 21, 22) ||
        !equal(output, 5, 6, 23, 24) ||
        !equal(output, 7, 7, 23, 30) ||
        !equal(output, 8, 7, 21, 30))
        return 210;
    token(input + 10 * 17, 1, 26, 27);
    if (run(input, sizeof(list_match) / sizeof(list_match[0]),
            output, &length) != 4 || length != 1 || output[0] != 1)
        return 116;
    {
        const uint8_t kinds[] = {94, 1, 123, 1, 129, 2, 59, 125, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 4 * 17 || !equal(output, 0, 1, 1, 2) ||
            !equal(output, 1, 12, 3, 4) ||
            !equal(output, 2, 2, 5, 6) ||
            !equal(output, 3, 14, 0, 8))
            return 183;
    }
    {
        const uint8_t kinds[] = {94, 1, 123, 1, 129, 2, 59,
                                 1, 129, 2, 59, 1, 129, 2, 59, 125, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 8 * 17 || !equal(output, 1, 12, 3, 4) ||
            !equal(output, 3, 13, 7, 8) ||
            !equal(output, 5, 13, 11, 12) ||
            !equal(output, 7, 14, 0, 16))
            return 184;
    }
    for (size_t binders = 63; binders <= 64; ++binders) {
        size_t count = 0;
        const uint8_t open[] = {94, 1, 123, 1};
        for (size_t i = 0; i < sizeof(open); ++i) {
            token(input + count * 17, open[i], count, count + 1);
            ++count;
        }
        for (size_t i = 0; i < binders; ++i) {
            token(input + count * 17, 1, count, count + 1);
            ++count;
        }
        const uint8_t close[] = {129, 1, 59, 125, 5};
        for (size_t i = 0; i < sizeof(close); ++i) {
            token(input + count * 17, close[i], count,
                  count + (close[i] != 5));
            ++count;
        }
        if (binders == 63) {
            if (run(input, count, output, &length) != 0 ||
                length != 130 * 17 ||
                !equal(output, 2, 6, 4, 5) ||
                !equal(output, 64, 6, 66, 67) ||
                !equal(output, 66, 7, 66, 69) ||
                !equal(output, 128, 7, 4, 69) ||
                !equal(output, 129, 14, 0, 71))
                return 185;
        } else if (run(input, count, output, &length) != 4 ||
                   length != 1 || output[0] != 4)
            return 186;
    }
    {
        size_t count = 0;
        uint64_t at = 0;
        const uint8_t open[] = {94, 1, 123, 1, 129};
        for (size_t i = 0; i < sizeof(open); ++i) {
            token(input + 17 * count++, open[i], at, at + 1);
            ++at;
        }
        for (size_t i = 0; i < 32; ++i) {
            token(input + 17 * count++, 2, at, at + 1); ++at;
            token(input + 17 * count++, 128, at, at + 1); ++at;
        }
        token(input + 17 * count++, 2, at, at + 1); ++at;
        const uint8_t middle[] = {59, 1, 1, 129};
        for (size_t i = 0; i < sizeof(middle); ++i) {
            token(input + 17 * count++, middle[i], at, at + 1);
            ++at;
        }
        for (size_t i = 0; i < 31; ++i) {
            token(input + 17 * count++, 2, at, at + 1); ++at;
            token(input + 17 * count++, 128, at, at + 1); ++at;
        }
        token(input + 17 * count++, 2, at, at + 1); ++at;
        token(input + 17 * count++, 59, at, at + 1); ++at;
        token(input + 17 * count++, 125, at, at + 1); ++at;
        token(input + 17 * count++, 5, at, at);
        if (run(input, count, output, &length) != 0 ||
            length != 134 * 17 || !equal(output, 133, 14, 0, at))
            return 98;
    }
    {
        const uint8_t kinds[] = {1, 58, 1, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 3 * 17 || !equal(output, 0, 1, 0, 1) ||
            !equal(output, 1, 1, 2, 3) || !equal(output, 2, 28, 0, 3))
            return 187;
    }
    {
        const uint8_t kinds[] = {1, 128, 1, 58, 1, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 5 * 17 || !equal(output, 2, 5, 0, 3) ||
            !equal(output, 4, 28, 0, 5))
            return 188;
    }
    {
        const uint8_t kinds[] = {1, 58, 1, 128, 1, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 5 * 17 || !equal(output, 3, 5, 2, 5) ||
            !equal(output, 4, 28, 0, 5))
            return 189;
    }
    {
        const uint8_t kinds[] = {38, 123, 1, 61, 2, 58, 1,
                                 59, 125, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 7 * 17 || !equal(output, 1, 29, 2, 3) ||
            !equal(output, 4, 28, 4, 7) ||
            !equal(output, 5, 26, 2, 3))
            return 190;
    }
    {
        const uint8_t kinds[] = {1, 1, 58, 1, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 5 * 17 || !equal(output, 2, 4, 0, 2) ||
            !equal(output, 4, 28, 0, 4))
            return 194;
    }
    {
        const uint8_t kinds[] = {1, 40, 1, 58, 1, 41, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 5 * 17 || !equal(output, 3, 28, 1, 6) ||
            !equal(output, 4, 4, 0, 6))
            return 195;
    }
    {
        const uint8_t grouped[] = {123, 40, 1, 41, 58, 1, 125, 5};
        for (size_t i = 0; i < sizeof(grouped); ++i)
            token(input + i * 17, grouped[i], i, i + (grouped[i] != 5));
        if (run(input, sizeof(grouped), output, &length) != 0)
            return 196;
        const uint8_t projected[] = {123, 1, 46, 1, 58, 1, 125, 5};
        for (size_t i = 0; i < sizeof(projected); ++i)
            token(input + i * 17, projected[i], i, i + (projected[i] != 5));
        if (run(input, sizeof(projected), output, &length) != 0)
            return 197;
    }
    {
        const uint8_t kinds[] = {
            1, 58, 92, 40, 1, 58, 1, 41, 128, 1, 61, 1, 58, 1, 5,
        };
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 4 ||
            length != 1 || output[0] != 1)
            return 198;
    }
    {
        const uint8_t cases[][8] = {
            {1, 58, 1, 58, 1, 5},
            {94, 1, 58, 1, 5},
            {123, 1, 58, 1, 125, 5},
        };
        const size_t counts[] = {6, 5, 6};
        const uint8_t errors[] = {1, 2, 1};
        for (size_t c = 0; c < sizeof(counts) / sizeof(counts[0]); ++c) {
            for (size_t i = 0; i < counts[c]; ++i)
                token(input + i * 17, cases[c][i], i,
                      i + (cases[c][i] != 5));
            if (run(input, counts[c], output, &length) != 4 ||
                length != 1 || output[0] != errors[c])
                return 191 + (int)c;
        }
    }
    {
        const uint8_t kinds[] = {1, 1, 46, 1, 46, 1, 2, 5};
        const uint64_t first[] = {0, 2, 6, 7, 12, 13, 19, 20};
        const uint64_t end[] = {1, 6, 7, 12, 13, 18, 20, 20};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], first[i], end[i]);
        if (itemParse(input, sizeof(kinds) * 17, 4, output,
                      sizeof(output), &length, scratch, 262144) != 0 ||
            length != 7 * 17 || !equal(output, 0, 1, 0, 1) ||
            !equal(output, 1, 1, 2, 6) ||
            !equal(output, 2, 15, 7, 12) ||
            !equal(output, 3, 15, 13, 18) ||
            !equal(output, 4, 4, 0, 18) ||
            !equal(output, 5, 2, 19, 20) ||
            !equal(output, 6, 4, 0, 20))
            return 199;
        if (itemParse(input, sizeof(kinds) * 17, 3, output,
                      sizeof(output), &length, scratch, 262144) != 4 ||
            length != 1 || output[0] != 3)
            return 200;
        token(input + 4 * 17, 46, 11, 13);
        if (run(input, sizeof(kinds), output, &length) != 4 ||
            length != 1 || output[0] != 1)
            return 201;
        token(input + 4 * 17, 46, 12, 13);
        token(input + 5 * 17, 2, 13, 18);
        if (run(input, sizeof(kinds), output, &length) != 4 ||
            length != 1 || output[0] != 2)
            return 202;
    }
    for (size_t links = 62; links <= 63; ++links) {
        token(input, 1, 0, 1);
        for (size_t i = 0; i < links; ++i) {
            token(input + (2 * i + 1) * 17, 46, 2 * i + 1,
                  2 * i + 2);
            token(input + (2 * i + 2) * 17, 1, 2 * i + 2,
                  2 * i + 3);
        }
        token(input + (2 * links + 1) * 17, 5, 2 * links + 1,
              2 * links + 1);
        size_t count = 2 * links + 2;
        int status = run(input, count, output, &length);
        if (links == 62 && (status != 0 || length != 63 * 17 ||
                            !equal(output, 62, 15, 124, 125)))
            return 203;
        if (links == 63 && (status != 4 || length != 1 || output[0] != 4))
            return 204;
    }
    for (size_t names = 62; names <= 63; ++names) {
        for (size_t i = 0; i < names; ++i)
            token(input + i * 17, 1, i, i + 1);
        token(input + names * 17, 128, names, names + 1);
        token(input + (names + 1) * 17, 1, names + 1, names + 2);
        token(input + (names + 2) * 17, 5, names + 2, names + 2);
        int status = run(input, names + 3, output, &length);
        if (names == 62 && (status != 0 || length != 125 * 17 ||
                            !equal(output, 124, 5, 0, names + 2)))
            return 208;
        if (names == 63 && (status != 4 || length != 1 || output[0] != 4))
            return 209;
    }
    for (size_t names = 61; names <= 62; ++names) {
        size_t count = 1;
        token(input, 92, 0, 1);
        for (size_t binder = 0; binder < 2; ++binder) {
            const uint8_t kinds[] = {40, 1, 58, 1, 41};
            for (size_t i = 0; i < sizeof(kinds); ++i, ++count)
                token(input + count * 17, kinds[i], count, count + 1);
        }
        token(input + count * 17, 128, count, count + 1);
        ++count;
        token(input + count * 17, 1, count, count + 1);
        ++count;
        token(input + count * 17, 61, count, count + 1);
        ++count;
        for (size_t i = 0; i < names; ++i, ++count)
            token(input + count * 17, 1, count, count + 1);
        token(input + count * 17, 5, count, count);
        int status = run(input, count + 1, output, &length);
        if (names == 61 && (status != 0 || length != 128 * 17 ||
                            !equal(output, 126, 7, 0, 75) ||
                            !equal(output, 127, 7, 2, 75)))
            return 213;
        if (names == 62 && (status != 4 || length != 1 || output[0] != 4))
            return 214;
    }
    token(input, 1, 0, 1);
    token(input + 17, 1, 2, 3);
    for (size_t i = 0; i < 61; ++i) {
        token(input + (2 * i + 2) * 17, 46, 2 * i + 3,
              2 * i + 4);
        token(input + (2 * i + 3) * 17, 1, 2 * i + 4,
              2 * i + 5);
    }
    token(input + 124 * 17, 5, 125, 125);
    if (run(input, 125, output, &length) != 0 || length != 64 * 17)
        return 205;
    token(input + 124 * 17, 1, 126, 127);
    token(input + 125 * 17, 5, 127, 127);
    if (run(input, 126, output, &length) != 4 || length != 1 ||
        output[0] != 4)
        return 206;
    token(input, 1, 0, 1);
    token(input + 17, 46, 1, 2);
    token(input + 34, 1, 2, 3);
    token(input + 51, 46, 3, 4);
    token(input + 68, 5, 4, 4);
    if (run(input, 5, output, &length) != 4 || length != 1 ||
        output[0] != 1)
        return 207;
    {
        const uint8_t kinds[] = {1, 40, 46, 1, 46, 1, 41, 5};
        for (size_t i = 0; i < sizeof(kinds); ++i)
            token(input + i * 17, kinds[i], i, i + (kinds[i] != 5));
        if (run(input, sizeof(kinds), output, &length) != 0 ||
            length != 4 * 17 || !equal(output, 1, 10, 3, 4) ||
            !equal(output, 2, 15, 5, 6) || !equal(output, 3, 4, 0, 7))
            return 215;
        token(input, 46, 0, 1);
        token(input + 17, 95, 1, 2);
        token(input + 34, 5, 2, 2);
        if (run(input, 3, output, &length) != 0 || length != 17 ||
            !equal(output, 0, 10, 1, 2))
            return 216;
        token(input + 17, 2, 1, 2);
        if (run(input, 3, output, &length) != 4 || length != 1 ||
            output[0] != 1)
            return 217;
        token(input + 17, 5, 1, 1);
        if (run(input, 2, output, &length) != 4 || length != 1 ||
            output[0] != 1)
            return 218;
        token(input, 1, 0, 1);
        token(input + 17, 46, 2, 3);
        token(input + 34, 1, 3, 4);
        token(input + 51, 5, 4, 4);
        if (run(input, 4, output, &length) != 0 || length != 2 * 17 ||
            !equal(output, 0, 1, 0, 1) ||
            !equal(output, 1, 15, 3, 4))
            return 219;
        const uint8_t grouped[] = {40, 1, 1, 41, 46, 1, 5};
        for (size_t i = 0; i < sizeof(grouped); ++i)
            token(input + i * 17, grouped[i], i,
                  i + (grouped[i] != 5));
        if (run(input, sizeof(grouped), output, &length) != 4 ||
            length != 1 || output[0] != 2)
            return 220;
    }
    for (size_t links = 62; links <= 63; ++links) {
        token(input, 46, 0, 1);
        token(input + 17, 1, 1, 2);
        for (size_t i = 0; i < links; ++i) {
            token(input + (2 * i + 2) * 17, 46, 2 * i + 2,
                  2 * i + 3);
            token(input + (2 * i + 3) * 17, 1, 2 * i + 3,
                  2 * i + 4);
        }
        token(input + (2 * links + 2) * 17, 5, 2 * links + 2,
              2 * links + 2);
        size_t count = 2 * links + 3;
        int status = run(input, count, output, &length);
        if (links == 62 && (status != 0 || length != 63 * 17 ||
                            !equal(output, 0, 10, 1, 2) ||
                            !equal(output, 62, 15, 125, 126)))
            return 221;
        if (links == 63 && (status != 4 || length != 1 || output[0] != 4))
            return 222;
    }
    return scratch[262144] == UINT64_C(0x123456789abcdef0) ? 0 : 6;
}

#ifndef SIGMAL_WASM
int main(void) { return check_item_parse(); }
#endif
