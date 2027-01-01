// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int retainedItem(uint32_t, const uint8_t *, size_t, uint8_t *, size_t,
                        size_t *, uint64_t *, size_t);
extern int rootSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                           size_t, size_t *, uint64_t *, size_t);

enum { SCRATCH_WORDS = 16777216, ROOT_WORDS = 8388608 };
static uint64_t scratch[SCRATCH_WORDS], root_scratch[ROOT_WORDS];
static uint8_t output[65536], expected[65536];
static const char first[] = "&{ Bool; List; Result; } = .seed.core;";
static const char second[] = "\n&{ U8; U64; } = .seed.machine;";
static const char last[] = "U64";

static int feed(uint32_t resume, uint8_t tag, const char *text, size_t cap,
                size_t *size) {
    uint8_t frame[512];
    size_t length = strlen(text);
    if (length + 1 > sizeof frame)
        return -1;
    frame[0] = tag;
    memcpy(frame + 1, text, length);
    return retainedItem(resume, frame, length + 1, output, cap, size,
                        scratch, SCRATCH_WORDS);
}

int main(void) {
    size_t size = 0, expected_size = 0;
    const uint8_t begin[] = {3, 0, 0, 4, 0};
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 || size != 0)
        return 1;
    if (retainedItem(1, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 4 || size != 1 ||
        output[0] != 8)
        return 13;
    if (feed(1, 2, "", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 251)
        return 2;
    if (feed(1, 1, first, sizeof output, &size) != 0 || size != 0)
        return 3;
    uint64_t committed = scratch[5], old_state = scratch[6];
    if (feed(1, 1, "\n&{ U8; U8; } = .seed.machine;",
             sizeof output, &size) != 4 || size != 1 || output[0] != 6)
        return 4;
    if (scratch[5] != committed || scratch[6] != old_state)
        return 15;
    if (feed(1, 1, "\n&{ U8; Missing; } = .seed.machine;",
             sizeof output, &size) != 4 || size != 1 || output[0] != 7)
        return 10;
    if (scratch[5] != committed || scratch[6] != old_state)
        return 16;
    if (feed(1, 1, second, sizeof output, &size) != 0 || size != 0)
        return 5;
    committed = scratch[5];
    old_state = scratch[6];
    if (feed(1, 0, "Missing", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 5)
        return 14;
    if (scratch[5] != committed || scratch[6] != old_state)
        return 17;
    uint64_t heap = scratch[5], state = scratch[6];
    if (feed(1, 0, last, 1, &size) != 3 || size <= 1 ||
        scratch[5] != heap || scratch[6] != state)
        return 6;
    if (feed(1, 0, last, sizeof output, &size) != 0 || size == 0)
        return 7;
    uint8_t source[512] = {0, 4, 's', 'e', 'e', 'd'};
    size_t at = 6;
    memcpy(source + at, first, sizeof first - 1);
    at += sizeof first - 1;
    memcpy(source + at, second, sizeof second - 1);
    at += sizeof second - 1;
    memcpy(source + at, last, sizeof last - 1);
    at += sizeof last - 1;
    if (rootSourceCheck(source, at, 8192, expected, sizeof expected,
                        &expected_size, root_scratch, ROOT_WORDS) != 0 ||
        size != expected_size || memcmp(output, expected, size) != 0)
        return 8;
    if (feed(1, 0, last, sizeof output, &size) != 4 || size != 1 ||
        output[0] != 8)
        return 9;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 || size != 0 ||
        feed(1, 1, first, sizeof output, &size) != 0 ||
        feed(1, 1, second, sizeof output, &size) != 0 ||
        feed(1, 0, "", sizeof output, &size) != 0)
        return 11;
    at -= sizeof last - 1;
    if (rootSourceCheck(source, at, 8192, expected, sizeof expected,
                        &expected_size, root_scratch, ROOT_WORDS) != 0 ||
        size != expected_size || memcmp(output, expected, size) != 0)
        return 12;
    return 0;
}
