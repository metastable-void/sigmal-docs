// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int freeRetained(uint32_t resume, const uint8_t *input,
                        size_t input_len, uint8_t *output, size_t output_cap,
                        size_t *output_len, uint64_t *scratch,
                        size_t scratch_words);

int check_free_retained(void) {
    const uint8_t first[] = {7};
    const uint8_t second[] = {9};
    uint64_t scratch[2048] = {0};
    uint64_t moved[4096] = {0};
    uint8_t output[8] = {0xa5};
    size_t length = 99;
    if (freeRetained(0, first, 0, output, sizeof output, &length,
                     scratch, 2048) != 0 ||
        length != 2 || output[0] != 1 || output[1] != 10)
        return 1;
    for (size_t i = 0; i < (size_t)scratch[5]; ++i)
        moved[i] = scratch[i];
    const uint64_t committed = moved[5];
    const uint64_t state = moved[6];
    if (freeRetained(1, first, 0, output, sizeof output, &length,
                     moved, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 10 ||
        moved[5] != committed || moved[6] != state)
        return 6;
    output[0] = 0xa5;
    length = 99;
    if (freeRetained(1, first, 1, output, 0, &length, moved, 4096) != 3 ||
        length != 2 || output[0] != 0xa5 || moved[5] != committed)
        return 2;
    if (freeRetained(1, first, 1, output, sizeof output, &length,
                     moved, 4096) != 0 ||
        length != 2 || output[0] != 1 || output[1] != 7)
        return 3;
    if (freeRetained(1, second, 1, output, sizeof output, &length,
                     moved, 4096) != 0 ||
        length != 3 || output[0] != 0 || output[1] != 7 || output[2] != 9)
        return 4;
    const uint64_t completed_heap = moved[5], completed_state = moved[6];
    if (freeRetained(1, first, 1, output, sizeof output, &length,
                     moved, 4096) != 4 || length != 0 ||
        moved[5] != completed_heap || moved[6] != completed_state)
        return 5;
    if (freeRetained(1, first, 0, output, sizeof output, &length,
                     moved, 4096) != 0 || length != 3 ||
        output[0] != 0 || output[1] != 7 || output[2] != 9 ||
        moved[5] != completed_heap || moved[6] != completed_state)
        return 7;
    return 0;
}

int main(void) { return check_free_retained(); }
