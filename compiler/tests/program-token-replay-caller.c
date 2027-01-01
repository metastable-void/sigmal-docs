// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "token-source-hashes.h"

extern int tokenReplay(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);

#ifndef TOKEN_REPLAY_SOURCE_BYTES
#define TOKEN_REPLAY_SOURCE_BYTES 1048576
#endif
#ifndef TOKEN_REPLAY_SCRATCH_WORDS
#define TOKEN_REPLAY_SCRATCH_WORDS 32768
#endif
enum { CHUNK = 13, SCRATCH_WORDS = TOKEN_REPLAY_SCRATCH_WORDS,
       SOURCE_BYTES = TOKEN_REPLAY_SOURCE_BYTES };
_Static_assert(SOURCE_BYTES >= 4 && SOURCE_BYTES % 6 == 4,
               "source size must end after the final token");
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

static int scan_file(const char *path, uint64_t expected_hash) {
    FILE *file = fopen(path, "rb");
    if (file == NULL) {
        fprintf(stderr, "cannot open %s\n", path);
        return 1;
    }
    uint8_t state[18] = {0};
    uint8_t input[18 + 1 + CHUNK];
    uint8_t output[4096];
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    for (;;) {
        size_t count = fread(input + 19, 1, CHUNK, file);
        if (count == 0) {
            if (ferror(file)) {
                fclose(file);
                return 2;
            }
            break;
        }
        memcpy(input, state, 18);
        input[18] = 1;
        size_t length = 0;
        int status = tokenReplay(input, 19 + count, output, sizeof output,
                                 &length, scratch, SCRATCH_WORDS);
        if (status != 0 || length < 18 || (length - 18) % 17 != 0) {
            fprintf(stderr, "%s: token status %d, length %zu\n", path, status,
                    length);
            fclose(file);
            return 3;
        }
        memcpy(state, output, 18);
        for (size_t i = 18; i < length; ++i)
            hash = (hash ^ output[i]) * UINT64_C(0x100000001b3);
    }
    memcpy(input, state, 18);
    input[18] = 0;
    size_t length = 0;
    int status = tokenReplay(input, 19, output, sizeof output, &length,
                             scratch, SCRATCH_WORDS);
    if (status != 0 || length < 18 || (length - 18) % 17 != 0) {
        fprintf(stderr, "%s: EOF status %d, length %zu\n", path, status,
                length);
        fclose(file);
        return 4;
    }
    for (size_t i = 18; i < length; ++i)
        hash = (hash ^ output[i]) * UINT64_C(0x100000001b3);
    if (fclose(file) != 0)
        return 5;
    if (hash != expected_hash) {
        fprintf(stderr, "%s: token hash %llu, expected %llu\n", path,
                (unsigned long long)hash, (unsigned long long)expected_hash);
        return 6;
    }
    return 0;
}

int main(int argc, char **argv) {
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
    input[21] = '"';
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
    memset(state, 0, sizeof state);
    memcpy(input, state, 18);
    input[18] = 1;
    input[19] = 'a';
    if (tokenReplay(input, 20, output, sizeof output, &length,
                    scratch, SCRATCH_WORDS) != 0 || length != 18)
        return 19;
    memcpy(input, output, 18);
    input[18] = 1;
    memset(input + 19, '(', CHUNK);
    int status = tokenReplay(input, 19 + CHUNK, output, sizeof output, &length,
                             scratch, SCRATCH_WORDS);
    if (status != 0 || length != 18 + 14 * 17 ||
        !record(output + 18, 1, 0, 1)) {
        fprintf(stderr, "punctuation: status %d, length %zu\n", status,
                length);
        return 20;
    }
    for (size_t i = 0; i < CHUNK; ++i)
        if (!record(output + 35 + i * 17, '(', 1 + i, 2 + i))
            return 21;
    if (argc != 3 || scan_file(argv[1], TOKEN_SEED_HASH) != 0)
        return 22;
    if (scan_file(argv[2], TOKEN_REPLAY_HASH) != 0)
        return 23;
    if (scratch[SCRATCH_WORDS] != UINT64_C(0x123456789abcdef0))
        return 24;
    return 0;
}
