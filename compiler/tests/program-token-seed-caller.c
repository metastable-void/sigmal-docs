// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int tokenSeed(uint32_t resume, const uint8_t *input, size_t input_len,
                     uint8_t *output, size_t output_cap, size_t *output_len,
                     uint64_t *scratch, size_t scratch_words);

static uint64_t little_u64(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static int record(const uint8_t *bytes, uint8_t kind, uint64_t start,
                  uint64_t end) {
    return bytes[0] == kind && little_u64(bytes + 1) == start &&
           little_u64(bytes + 9) == end;
}

int main(void) {
    static uint64_t scratch[131072];
    uint8_t output[64] = {0xa5};
    size_t length = 99;
    const uint8_t name[] = {1, 'Z', '1'};
    const uint8_t number[] = {1, '\n', '1', '2'};
    const uint8_t eof[] = {0};
    if (tokenSeed(0, name, sizeof name, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0 || output[0] != 0xa5)
        return 1;
    if (tokenSeed(1, number, sizeof number, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 17 ||
        !record(output, 1, 0, 2))
        return 2;
    if (tokenSeed(1, eof, sizeof eof, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 34 ||
        !record(output, 2, 3, 5) || !record(output + 17, 5, 5, 5))
        return 3;

    const uint8_t one[] = {1, 'a'};
    const uint8_t failed[] = {2};
    const uint8_t retry[] = {1, 'b', ' '};
    if (tokenSeed(0, one, sizeof one, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0)
        return 4;
    if (tokenSeed(1, failed, sizeof failed, output, sizeof output, &length,
                  scratch, 131072) != 4 || length != 17 ||
        !record(output, 251, 1, 1))
        return 5;
    if (tokenSeed(1, retry, sizeof retry, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 17 ||
        !record(output, 1, 0, 2))
        return 6;

    const uint8_t next[] = {1, ' '};
    if (tokenSeed(0, one, sizeof one, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0)
        return 7;
    const uint64_t heap = scratch[5], state = scratch[6];
    for (size_t i = 0; i < 16; ++i)
        output[i] = 0xa5;
    length = 99;
    if (tokenSeed(1, next, sizeof next, output, 16, &length,
                  scratch, 131072) != 3 || length != 17 ||
        scratch[5] != heap || scratch[6] != state)
        return 8;
    for (size_t i = 0; i < 16; ++i)
        if (output[i] != 0xa5)
            return 8;
    if (tokenSeed(1, next, sizeof next, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 17 ||
        !record(output, 1, 0, 1))
        return 9;

    const uint8_t invalid[] = {1, 'a', ' ', '"'};
    if (tokenSeed(0, invalid, sizeof invalid, output, sizeof output, &length,
                  scratch, 131072) != 4 || length != 34 ||
        !record(output, 1, 0, 1) || !record(output + 17, 250, 2, 2))
        return 10;
    if (tokenSeed(1, next, sizeof next, output, sizeof output, &length,
                  scratch, 131072) != 4 || length != 17 ||
        !record(output, 250, 2, 2))
        return 11;

    uint8_t spaces[257] = {1};
    for (size_t i = 1; i < sizeof spaces; ++i)
        spaces[i] = ' ';
    if (tokenSeed(0, spaces, sizeof spaces, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0)
        return 12;
    if (tokenSeed(1, one, sizeof one, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0)
        return 13;
    if (tokenSeed(1, next, sizeof next, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 17 ||
        !record(output, 1, 256, 257))
        return 14;

    const uint8_t quote_start[] = {1, 'b', '"', '\\', 'x'};
    const uint8_t quote_end[] = {1, 'f', 'f', '"', ' '};
    if (tokenSeed(0, quote_start, sizeof quote_start, output, sizeof output,
                  &length, scratch, 131072) != 0 || length != 0)
        return 15;
    if (tokenSeed(1, failed, sizeof failed, output, sizeof output, &length,
                  scratch, 131072) != 4 || length != 17 ||
        !record(output, 251, 4, 4))
        return 16;
    if (tokenSeed(1, quote_end, sizeof quote_end, output, sizeof output,
                  &length, scratch, 131072) != 0 || length != 17 ||
        !record(output, 132, 0, 7))
        return 17;
    if (tokenSeed(1, eof, sizeof eof, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 17 ||
        !record(output, 5, 8, 8))
        return 18;
    const uint8_t prefix[] = {1, '0', 'x'};
    const uint8_t digits[] = {1, '2', 'a', ' '};
    if (tokenSeed(0, prefix, sizeof prefix, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0)
        return 19;
    if (tokenSeed(1, digits, sizeof digits, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 17 ||
        !record(output, 2, 0, 4))
        return 20;
    if (tokenSeed(0, prefix, sizeof prefix, output, sizeof output, &length,
                  scratch, 131072) != 0 || length != 0)
        return 21;
    if (tokenSeed(1, eof, sizeof eof, output, sizeof output, &length,
                  scratch, 131072) != 4 || length != 17 ||
        !record(output, 248, 2, 2))
        return 22;
    return 0;
}
