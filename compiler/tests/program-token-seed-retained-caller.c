// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int scanOutline(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
extern int retainedItem(uint32_t, const uint8_t *, size_t, uint8_t *, size_t,
                        size_t *, uint64_t *, size_t);
#ifdef SIGMAL_PARSER_PREFIX
#define SIGMAL_SOURCE_CAP 262144
#define SIGMAL_CHECK_WORDS 134217728
#define SIGMAL_ALLOWANCE_BYTE 64
#elif defined(SIGMAL_LINKED_PAIR)
#define SIGMAL_SOURCE_CAP 262144
#define SIGMAL_CHECK_WORDS 134217728
#define SIGMAL_ALLOWANCE_BYTE 64
#else
#define SIGMAL_SOURCE_CAP 65536
#define SIGMAL_CHECK_WORDS 67108864
#define SIGMAL_ALLOWANCE_BYTE 4
#endif
enum { SOURCE_CAP = SIGMAL_SOURCE_CAP, CHUNK = 32, OUTLINE_WORDS = 131072,
       CHECK_WORDS = SIGMAL_CHECK_WORDS };
static uint8_t source[SOURCE_CAP], answer[SOURCE_CAP], frame[SOURCE_CAP + 11];
#ifndef SIGMAL_PARSER_PREFIX
static uint8_t expected[SOURCE_CAP];
#endif
static uint64_t outline_scratch[OUTLINE_WORDS],
    check_scratch[CHECK_WORDS + 1];
static const uint64_t guard = UINT64_C(0x1423b6e50ac9d778);
static uint64_t cursor;
static size_t items;

static uint64_t read64(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (i * 8);
    return value;
}

static int read_all(FILE *file, uint8_t *bytes, size_t *size) {
    *size = fread(bytes, 1, SOURCE_CAP, file);
    return ferror(file) || fgetc(file) != EOF || ferror(file);
}

static int outline_step(uint8_t state[37], uint8_t tag,
                        const uint8_t *part, size_t part_size,
                        size_t source_size, size_t expected_size,
                        const char *link_key, int *saw_final) {
    uint8_t input[38 + CHUNK], output[4096];
    memcpy(input, state, 37);
    input[37] = tag;
    if (part_size)
        memcpy(input + 38, part, part_size);
    size_t length = 0;
    int status = scanOutline(input, 38 + part_size, output, sizeof output,
                             &length, outline_scratch, OUTLINE_WORDS);
    if (status || length < 37 || (length - 37) % 17)
        return 1;
    memcpy(state, output, 37);
    for (size_t at = 37; at < length; at += 17) {
        uint8_t kind = output[at];
        uint64_t first = read64(output + at + 1);
        uint64_t end = read64(output + at + 9);
        if ((kind != 59 && kind != 5) || first < cursor ||
            end < first || end > source_size || *saw_final)
            return 2;
        size_t window_size = (size_t)(end - cursor);
        size_t prefix = 1;
        frame[0] = kind == 5 ? 0 : 1;
        if (kind == 5 && link_key) {
            size_t key_size = strlen(link_key);
            if (key_size > 255)
                return 2;
            frame[0] = 5;
            frame[1] = (uint8_t)key_size;
            memcpy(frame + 2, link_key, key_size);
            prefix = 2 + key_size;
        }
        if (prefix > sizeof frame - window_size)
            return 2;
        memcpy(frame + prefix, source + (size_t)cursor, window_size);
        size_t reply_size = 0;
        status = retainedItem(1, frame, window_size + prefix, answer,
                              sizeof answer, &reply_size, check_scratch,
                              CHECK_WORDS);
        if (check_scratch[CHECK_WORDS] != guard)
            return 6;
        if (status) {
            fprintf(stderr, "item %zu status %d size %zu code %u\n", items,
                    status, reply_size,
                    status == 4 && reply_size == 1 ? answer[0] : 0);
            return 3;
        }
        ++items;
        cursor = end;
        if (kind == 5) {
            *saw_final = 1;
#ifdef SIGMAL_PARSER_PREFIX
            (void)expected_size;
            if (end != source_size || reply_size == 0 ||
                fwrite(answer, 1, reply_size, stdout) != reply_size)
                return 4;
#else
            if (expected_size == SIZE_MAX) {
                if (end != source_size || reply_size != 0)
                    return 4;
            } else if (expected_size == 0) {
                if (end != source_size || reply_size == 0 ||
                    fwrite(answer, 1, reply_size, stdout) != reply_size)
                    return 4;
            } else if (end != source_size || reply_size != expected_size ||
                       memcmp(answer, expected, reply_size)) {
                return 4;
            }
#endif
        } else if (reply_size) {
            return 5;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef SIGMAL_PARSER_PREFIX
    if (argc != 1)
        return 10;
    (void)argv;
    size_t source_size = 0, expected_size = 0;
    if (read_all(stdin, source, &source_size))
        return 12;
#else
    if (argc < 2 || argc > 4)
        return 10;
    FILE *proof = fopen(argv[1], "rb");
    if (!proof)
        return 11;
    size_t source_size = 0, expected_size = 0;
    int failed = read_all(stdin, source, &source_size);
    if (read_all(proof, expected, &expected_size))
        failed = 1;
    if (fclose(proof))
        failed = 1;
    if (failed || expected_size == 0)
        return 12;
#endif
    const uint8_t begin[] = {3, 0, 0, SIGMAL_ALLOWANCE_BYTE, 0};
    size_t reply_size = 0;
    check_scratch[CHECK_WORDS] = guard;
    if (retainedItem(0, begin, sizeof begin, answer, sizeof answer,
                     &reply_size, check_scratch, CHECK_WORDS) || reply_size)
        return 13;
    if (check_scratch[CHECK_WORDS] != guard)
        return 15;
    uint8_t state[37] = {0};
    int saw_final = 0;
    for (size_t at = 0; at < source_size; at += CHUNK) {
        size_t count = source_size - at < CHUNK ? source_size - at : CHUNK;
        int result = outline_step(state, 1, source + at, count,
                                  source_size, expected_size, NULL, &saw_final);
        if (result)
            return result;
    }
    int result = outline_step(state, 0, NULL, 0, source_size,
                              expected_size, NULL, &saw_final);
    if (result || !saw_final)
        return result ? result : 14;
    fprintf(stderr, "retained checked %zu items\n", items);
#ifndef SIGMAL_PARSER_PREFIX
    for (int unit = 2; unit < argc; ++unit) {
        if (unit == 2) {
            uint8_t next[10] = {4};
            const char *key = argc == 4 ? "wordNat" : "tokenSeed";
            size_t key_size = strlen(key);
            memcpy(next + 1, key, key_size);
            int link_status = retainedItem(1, next, key_size + 1, answer,
                                           sizeof answer, &reply_size,
                                           check_scratch, CHECK_WORDS);
            if (link_status || reply_size ||
                check_scratch[CHECK_WORDS] != guard) {
                fprintf(stderr, "unit link: status %d, size %zu, code %u\n",
                        link_status, reply_size,
                        link_status == 4 && reply_size ? answer[0] : 0);
                return 16;
            }
        }
        FILE *input = fopen(argv[unit], "rb");
        if (!input)
            return 17;
        int failed = read_all(input, source, &source_size);
        if (fclose(input) || failed)
            return 18;
        memset(state, 0, sizeof state);
        cursor = 0;
        items = 0;
        saw_final = 0;
        size_t wanted = unit == argc - 1 ? 0 : SIZE_MAX;
        const char *final_key = wanted == SIZE_MAX ? "tokenSeed" : NULL;
        for (size_t at = 0; at < source_size; at += CHUNK) {
            size_t count = source_size - at < CHUNK ? source_size - at : CHUNK;
            result = outline_step(state, 1, source + at, count,
                                  source_size, wanted, final_key, &saw_final);
            if (result)
                return result;
        }
        result = outline_step(state, 0, NULL, 0, source_size,
                              wanted, final_key, &saw_final);
        if (result || !saw_final)
            return result ? result : 19;
        fprintf(stderr, "retained linked %zu items\n", items);
    }
#endif
    return fflush(stdout) ? 24 : 0;
}
