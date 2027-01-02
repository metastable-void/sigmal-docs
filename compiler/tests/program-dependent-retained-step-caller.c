// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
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
static const char first_unit[] = "&{ Nat; } = .seed.core;";
static const char private_item[] = "\nprivate = 7;";
static const char first_value[] = "\n&{ value = private; }";
static const char second_item[] = "val = .tokenSeed;";
static const char projected_item[] = "\nx = val.value;";
static const char second_private[] = "\nprivate = 9;";
static const char second_value[] = "\n&{ value = private; }";
static const char third_left[] = "left = .tokenSeed;";
static const char third_right[] = "\nright = .second;";
static const char third_value[] =
    "\n&{ left = left.value; right = right.value; }";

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

static int finish_and_link(const char *key, const char *source, size_t cap,
                           size_t *size) {
    uint8_t frame[512] = {5};
    size_t key_size = strlen(key), source_size = strlen(source);
    if (key_size > 255 || key_size + source_size + 2 > sizeof frame)
        return -1;
    frame[1] = (uint8_t)key_size;
    memcpy(frame + 2, key, key_size);
    memcpy(frame + 2 + key_size, source, source_size);
    return retainedItem(1, frame, 2 + key_size + source_size,
                        output, cap, size, scratch, SCRATCH_WORDS);
}

int main(void) {
    size_t size = 0, expected_size = 0;
    const uint8_t begin[] = {3, 0, 0, 4, 0};
    const uint8_t premature[] = {5, 1, 'x'};
    if (retainedItem(0, premature, sizeof premature, output,
                     sizeof output, &size, scratch, SCRATCH_WORDS) != 4 ||
        size != 1 || output[0] != 8)
        return 39;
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
    uint8_t source[1024] = {0, 4, 's', 'e', 'e', 'd'};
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
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 4, "", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 8 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0 ||
        feed(1, 1, private_item, sizeof output, &size) != 0)
        return 18;
    int hidden_status = feed(1, 1, second_item, sizeof output, &size);
    if (hidden_status != 4 || size != 1 || output[0] != 5) {
        fprintf(stderr, "premature import: status %d, size %zu, code %u\n",
                hidden_status, size, size ? output[0] : 0);
        return 27;
    }
    if (feed(1, 0, first_value, sizeof output, &size) != 0)
        return 28;
    if (finish_and_link("wrong", "", sizeof output, &size) != 4 ||
        size != 1 || output[0] != 8)
        return 40;
    committed = scratch[5];
    old_state = scratch[6];
    if (feed(1, 4, "", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 253)
        return 19;
    if (feed(1, 4, "seed", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 6 || scratch[5] != committed ||
        scratch[6] != old_state)
        return 22;
    char too_long[257];
    memset(too_long, 'q', 256);
    too_long[256] = 0;
    if (feed(1, 4, too_long, sizeof output, &size) != 4 ||
        size != 1 || output[0] != 253 ||
        scratch[5] != committed || scratch[6] != old_state)
        return 34;
    if (feed(1, 4, "tokenSeed", sizeof output, &size) != 0 || size != 0)
        return 29;
    if (feed(1, 0, "private", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 5)
        return 23;
    int linked_status = feed(1, 1, second_item, sizeof output, &size);
    if (linked_status != 0 || size != 0) {
        fprintf(stderr, "second item: status %d, size %zu, code %u\n",
                linked_status, size, size ? output[0] : 0);
        return 24;
    }
    if (feed(1, 1, projected_item, sizeof output, &size) != 0 || size != 0)
        return 26;
    if (feed(1, 1, "\nprobe = .second;", sizeof output, &size) != 4 ||
        size != 1 || output[0] != 5)
        return 30;
    if (feed(1, 1, second_private, sizeof output, &size) != 0 ||
        size != 0)
        return 31;
    if (feed(1, 0, second_value, sizeof output, &size) != 0)
        return 25;
    uint8_t linked_proof[65536];
    size_t linked_size = size;
    memcpy(linked_proof, output, size);
    committed = scratch[5];
    old_state = scratch[6];
    if (feed(1, 4, "tokenSeed", sizeof output, &size) != 4 ||
        size != 1 || output[0] != 6 ||
        scratch[5] != committed || scratch[6] != old_state)
        return 20;
    const char exported[] = "\nexported = &{ value = private; };";
    const char final_item[] = "\nval = exported;\nx = val.value;"
                              "\nsecondPrivate = 9;"
                              "\n&{ value = secondPrivate; }";
    source[0] = 0;
    source[1] = 4;
    memcpy(source + 2, "seed", 4);
    at = 6;
    memcpy(source + at, first_unit, sizeof first_unit - 1);
    at += sizeof first_unit - 1;
    memcpy(source + at, private_item, sizeof private_item - 1);
    at += sizeof private_item - 1;
    memcpy(source + at, exported, sizeof exported - 1);
    at += sizeof exported - 1;
    memcpy(source + at, final_item, sizeof final_item - 1);
    at += sizeof final_item - 1;
    int root_status = rootSourceCheck(source, at, 8192, expected,
                                      sizeof expected, &expected_size,
                                      root_scratch, ROOT_WORDS);
    if (root_status != 0 || linked_size != expected_size ||
        memcmp(linked_proof, expected, linked_size) != 0) {
        fprintf(stderr, "oracle: status %d, linked %zu, expected %zu, code %u\n",
                root_status, linked_size, expected_size,
                expected_size ? expected[0] : 0);
        return 21;
    }
    if (feed(1, 4, "second", sizeof output, &size) != 0 || size != 0 ||
        feed(1, 0, "private", sizeof output, &size) != 4 ||
        size != 1 || output[0] != 5 ||
        feed(1, 1, third_left, sizeof output, &size) != 0 ||
        feed(1, 1, third_right, sizeof output, &size) != 0 ||
        feed(1, 0, third_value, sizeof output, &size) != 0)
        return 32;
    const char second_exported[] =
        "\nsecond_exported = &{ value = secondPrivate; };";
    const char third_oracle[] =
        "\nleft = exported;\nright = second_exported;"
        "\n&{ left = left.value; right = right.value; }";
    at -= sizeof final_item - 1;
    const char second_defs[] =
        "\nval = exported;\nx = val.value;\nsecondPrivate = 9;";
    memcpy(source + at, second_defs, sizeof second_defs - 1);
    at += sizeof second_defs - 1;
    memcpy(source + at, second_exported, sizeof second_exported - 1);
    at += sizeof second_exported - 1;
    memcpy(source + at, third_oracle, sizeof third_oracle - 1);
    at += sizeof third_oracle - 1;
    if (rootSourceCheck(source, at, 8192, expected, sizeof expected,
                        &expected_size, root_scratch, ROOT_WORDS) != 0 ||
        size != expected_size || memcmp(output, expected, size) != 0)
        return 33;
    uint8_t third_proof[65536];
    size_t third_size = size;
    memcpy(third_proof, output, size);
    too_long[255] = 0;
    if (feed(1, 4, too_long, sizeof output, &size) != 0 || size != 0)
        return 35;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0 ||
        feed(1, 1, private_item, sizeof output, &size) != 0)
        return 36;
    committed = scratch[5];
    old_state = scratch[6];
    const uint8_t short_key[] = {5, 9, 't'};
    if (retainedItem(1, short_key, sizeof short_key, output,
                     sizeof output, &size, scratch, SCRATCH_WORDS) != 4 ||
        size != 1 || output[0] != 253)
        return 41;
    if (feed(1, 5, "", sizeof output, &size) != 4 || size != 1 ||
        output[0] != 253 ||
        finish_and_link("", first_value, sizeof output, &size) != 4 ||
        size != 1 || output[0] != 253 ||
        finish_and_link("tokenSeed", "\nprivate private",
                        sizeof output, &size) != 4 ||
        size != 1 || output[0] != 7 ||
        finish_and_link("seed", first_value, sizeof output, &size) != 4 ||
        size != 1 || output[0] != 6 ||
        scratch[5] != committed || scratch[6] != old_state)
        return 37;
    if (finish_and_link("tokenSeed", first_value, 0, &size) != 0 ||
        size != 0 ||
        feed(1, 1, second_item, sizeof output, &size) != 0 ||
        feed(1, 1, projected_item, sizeof output, &size) != 0 ||
        feed(1, 1, second_private, sizeof output, &size) != 0 ||
        feed(1, 0, second_value, sizeof output, &size) != 0 ||
        size != linked_size || memcmp(output, linked_proof, size) != 0)
        return 38;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0 ||
        feed(1, 1, private_item, sizeof output, &size) != 0 ||
        finish_and_link("tokenSeed", first_value, sizeof output, &size) != 0 ||
        feed(1, 1, second_item, sizeof output, &size) != 0 ||
        feed(1, 1, projected_item, sizeof output, &size) != 0 ||
        feed(1, 1, second_private, sizeof output, &size) != 0 ||
        finish_and_link("second", second_value, sizeof output, &size) != 0 ||
        feed(1, 1, third_left, sizeof output, &size) != 0 ||
        feed(1, 1, third_right, sizeof output, &size) != 0 ||
        feed(1, 0, third_value, sizeof output, &size) != 0 ||
        size != third_size || memcmp(output, third_proof, size) != 0)
        return 42;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0)
        return 43;
    int empty_status = finish_and_link("empty", "", sizeof output, &size);
    if (empty_status != 0 || size != 0) {
        fprintf(stderr, "empty link: status %d, size %zu, code %u\n",
                empty_status, size, size ? output[0] : 0);
        return 44;
    }
    committed = scratch[5];
    old_state = scratch[6];
    if (feed(1, 0, ".missing", sizeof output, &size) != 4 ||
        size != 1 || output[0] != 5 ||
        scratch[5] != committed || scratch[6] != old_state)
        return 45;
    if (feed(1, 0, ".empty", sizeof output, &size) != 0 || size == 0)
        return 46;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0 ||
        finish_and_link("_", "", sizeof output, &size) != 0 ||
        feed(1, 0, "._", sizeof output, &size) != 0 || size == 0)
        return 47;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0 ||
        finish_and_link("record", "&{ value = 7; }", sizeof output,
                        &size) != 0)
        return 48;
    committed = scratch[5];
    old_state = scratch[6];
    if (feed(1, 0, ".record.missing", sizeof output, &size) != 4 ||
        size != 1 || output[0] != 7 ||
        scratch[5] != committed || scratch[6] != old_state ||
        feed(1, 0, ".record.value", sizeof output, &size) != 0 || size == 0)
        return 51;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        feed(1, 1, first_unit, sizeof output, &size) != 0 ||
        finish_and_link("record", "&{ value = 7; }", sizeof output,
                        &size) != 0 ||
        feed(1, 1, "f = \\ (x : .seed.core.Nat) -> .seed.core.Nat = x;",
             sizeof output, &size) != 0 ||
        feed(1, 0, "f (.record.value)", sizeof output, &size) != 0 ||
        size == 0)
        return 49;
    if (retainedItem(0, begin, sizeof begin, output, sizeof output, &size,
                     scratch, SCRATCH_WORDS) != 0 ||
        finish_and_link("identity",
                        "\\ (x : .seed.core.Nat) -> .seed.core.Nat = x",
                        sizeof output, &size) != 0 ||
        feed(1, 0, ".identity 7", sizeof output, &size) != 0 || size == 0)
        return 50;
    return 0;
}
