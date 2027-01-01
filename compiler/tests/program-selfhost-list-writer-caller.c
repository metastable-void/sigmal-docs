// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int selfhostListWriter(const uint8_t *, size_t, uint32_t, uint8_t *,
                             size_t, size_t *, uint64_t *, size_t);

static uint64_t scratch[4194305];

int main(int argc, char **argv) {
    static const uint8_t rec[] = {1};
    static const uint8_t tree[] = {2};
    static const uint8_t record[] = {3};
    static const uint8_t projection[] = {4};
    static const uint8_t word32[] = {7};
    static const uint8_t result[] = {10};
    static const uint8_t bad_key[] = {5};
    static const uint8_t missing_nat[] = {6};
    static const uint8_t forward_field[] = {8};
    static const uint8_t invalid_bits[] = {9};
    static const uint8_t shifted_profiles[] = {11};
    static const uint8_t forward_ref[] = {12};
    static const uint8_t trailing[] = {1, 7};
    uint8_t output[4096] = {0};
    size_t length = 0;
    if (argc != 2)
        return 1;
    const uint8_t *input = NULL;
    size_t input_len = 0;
    if (strcmp(argv[1], "rec") == 0) {
        input = rec;
        input_len = sizeof(rec);
    } else if (strcmp(argv[1], "tree") == 0) {
        input = tree;
        input_len = sizeof(tree);
    } else if (strcmp(argv[1], "record") == 0) {
        input = record;
        input_len = sizeof(record);
    } else if (strcmp(argv[1], "projection") == 0) {
        input = projection;
        input_len = sizeof(projection);
    } else if (strcmp(argv[1], "word32") == 0) {
        input = word32;
        input_len = sizeof(word32);
    } else if (strcmp(argv[1], "result") == 0) {
        input = result;
        input_len = sizeof(result);
    } else if (strcmp(argv[1], "singleton") != 0) {
        return 1;
    }
    scratch[4194304] = UINT64_C(0x1423b6e50ac9d778);
    if (selfhostListWriter(bad_key, sizeof(bad_key), 8192, output,
                           sizeof(output), &length, scratch, 4194304) != 4 ||
        length != 1 || output[0] != 5 ||
        selfhostListWriter(missing_nat, sizeof(missing_nat), 8192, output,
                           sizeof(output), &length, scratch, 4194304) != 4 ||
        length != 1 || output[0] != 6 ||
        selfhostListWriter(forward_field, sizeof(forward_field), 8192,
                           output, sizeof(output), &length, scratch,
                           4194304) != 4 ||
        length != 1 || output[0] != 8 ||
        selfhostListWriter(invalid_bits, sizeof(invalid_bits), 8192,
                           output, sizeof(output), &length, scratch,
                           4194304) != 4 ||
        length != 1 || output[0] != 9 ||
        selfhostListWriter(shifted_profiles, sizeof(shifted_profiles), 8192,
                           output, sizeof(output), &length, scratch,
                           4194304) != 0 ||
        length != 1 || output[0] != 1 ||
        selfhostListWriter(forward_ref, sizeof(forward_ref), 8192, output,
                           sizeof(output), &length, scratch, 4194304) != 4 ||
        length != 1 || output[0] != 12 ||
        selfhostListWriter(trailing, sizeof(trailing), 8192, output,
                           sizeof(output), &length, scratch, 4194304) != 4 ||
        length != 1 || output[0] != 2)
        return 1;
    length = 0;
    int status = selfhostListWriter(input, input_len, 8192, output,
                                    sizeof(output), &length, scratch, 4194304);
    if (status != 0 || length == 0 || length > sizeof(output) ||
        scratch[4194304] != UINT64_C(0x1423b6e50ac9d778)) {
        fprintf(stderr, "list writer: status %d, length %zu, code %u\n",
                status, length, length ? output[0] : 0);
        return 1;
    }
    return fwrite(output, 1, length, stdout) == length ? 0 : 1;
}
