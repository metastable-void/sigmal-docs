// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int tokenReplay(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);

enum { CHUNK = 13, SCRATCH_WORDS = 32768, SOURCE_BYTES = 1048576 };
static uint64_t scratch[SCRATCH_WORDS + 1];

static uint64_t little_u64(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static void write_u64(uint8_t *bytes, uint64_t value) {
    for (unsigned i = 0; i < 8; ++i)
        bytes[i] = (uint8_t)(value >> (8 * i));
}

static int record(const uint8_t *bytes, uint8_t kind, uint64_t start,
                  uint64_t end) {
    return bytes[0] == kind && little_u64(bytes + 1) == start &&
           little_u64(bytes + 9) == end;
}

int main(void) {
    uint8_t state[18] = {0};
    uint8_t input[18 + 1 + CHUNK];
    uint8_t output[4096];
    size_t observed = 0;
    const uint8_t pattern[] = {'a', 'b', ' ', '1', '2', ' '};
    scratch[SCRATCH_WORDS] = UINT64_C(0x123456789abcdef0);
    for (size_t pos = 0; pos < SOURCE_BYTES;) {
        const size_t count = SOURCE_BYTES - pos < CHUNK ? SOURCE_BYTES - pos : CHUNK;
        memcpy(input, state, 18);
        input[18] = 1;
        for (size_t i = 0; i < count; ++i)
            input[19 + i] = pattern[(pos + i) % sizeof pattern];
        size_t length = 99;
        int status = tokenReplay(input, 19 + count, output, sizeof output, &length,
                                 scratch, SCRATCH_WORDS);
        if (status != 0 || length < 18 || (length - 18) % 17 != 0) {
            fprintf(stderr, "token replay at %zu: status %d, length %zu\n",
                    pos, status, length);
            return 1;
        }
        memcpy(state, output, 18);
        if (little_u64(state) != pos + count ||
            scratch[SCRATCH_WORDS] != UINT64_C(0x123456789abcdef0))
            return 2;
        for (size_t i = 18; i < length; i += 17, ++observed) {
            const uint8_t kind = observed % 2 ? 2 : 1;
            const size_t start = observed / 2 * 6 + (kind == 2 ? 3 : 0);
            if (!record(output + i, kind, start, start + 2))
                return 3;
        }
        pos += count;
    }
    if (observed != 2 * (SOURCE_BYTES / 6) + 1)
        return 4;
    memcpy(input, state, 18);
    input[18] = 0;
    size_t length = 99;
    if (tokenReplay(input, 19, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 52 ||
        !record(output + 18, 2, SOURCE_BYTES - 1, SOURCE_BYTES) ||
        !record(output + 35, 5, SOURCE_BYTES, SOURCE_BYTES))
        return 5;

    memset(state, 0, sizeof state);
    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = 'a';
    input[20] = ' ';
    memset(output, 0xa5, 34);
    length = 99;
    if (tokenReplay(input, 21, output, 34, &length,
                    scratch, SCRATCH_WORDS) != 3 || length != 35)
        return 6;
    for (size_t i = 0; i < 34; ++i)
        if (output[i] != 0xa5)
            return 7;
    if (tokenReplay(input, 21, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 35 ||
        !record(output + 18, 1, 0, 1))
        return 8;

    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = 'a';
    if (tokenReplay(input, 20, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 18)
        return 9;
    memcpy(state, output, 18);
    memcpy(input, state, 18);
    input[18] = 2;
    if (tokenReplay(input, 19, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 4 || length != 35 ||
        !record(output + 18, 251, 1, 1) || memcmp(state, output, 18) != 0)
        return 10;
    input[18] = 1;
    input[19] = 'b';
    input[20] = ' ';
    if (tokenReplay(input, 21, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 35 ||
        !record(output + 18, 1, 0, 2))
        return 11;

    memset(state, 0, sizeof state);
    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = 'a';
    input[20] = ' ';
    input[21] = '!';
    if (tokenReplay(input, 22, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 4 || length != 52 ||
        output[17] != 250 || !record(output + 18, 1, 0, 1) ||
        !record(output + 35, 250, 2, 2))
        return 12;
    memcpy(state, output, 18);
    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = ' ';
    if (tokenReplay(input, 20, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 4 || length != 35 ||
        !record(output + 18, 250, 2, 2))
        return 13;

    const uint64_t base = UINT64_C(0xffffffff);
    memset(state, 0, sizeof state);
    write_u64(state, base);
    write_u64(state + 8, base);
    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = 'a';
    input[20] = ' ';
    if (tokenReplay(input, 21, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 35 ||
        !record(output + 18, 1, base, base + 1) ||
        little_u64(output) != base + 2)
        return 14;

    write_u64(state, UINT64_MAX - 1);
    write_u64(state + 8, UINT64_MAX - 1);
    memcpy(input, state, 18);
    input[19] = 'a';
    input[20] = 'b';
    if (tokenReplay(input, 21, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 4 || length != 35 ||
        !record(output + 18, 249, UINT64_MAX, UINT64_MAX))
        return 15;

    memset(state, 0, sizeof state);
    memcpy(input, state, 18);
    input[18] = 0;
    if (tokenReplay(input, 19, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 35 ||
        !record(output + 18, 5, 0, 0))
        return 16;
    memcpy(state, output, 18);
    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = 'a';
    if (tokenReplay(input, 20, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 4 || length != 35 ||
        !record(output + 18, 253, 0, 0))
        return 17;
    if (tokenReplay(input, 17, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 4 || length != 0)
        return 18;
    return scratch[SCRATCH_WORDS] == UINT64_C(0x123456789abcdef0) ? 0 : 19;
}
