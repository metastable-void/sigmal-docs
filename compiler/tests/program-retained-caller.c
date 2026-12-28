// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int retained(uint32_t resume, const uint8_t *input, size_t input_len,
                    uint8_t *output, size_t output_cap, size_t *output_len,
                    uint64_t *scratch, size_t scratch_words);

int check_retained(void) {
    const uint8_t first[] = {1, 2, 3};
    const uint8_t second[] = {4, 5};
    const uint8_t third[] = {6};
    uint8_t output[8] = {0xa5};
    uint64_t small[7] = {0};
    uint64_t scratch[512] = {0};
    uint64_t grown[1024] = {0};
    size_t length = 99;
    if (retained(0, first, 3, output, sizeof output, &length, small, 7) != 2 ||
        output[0] != 0xa5 || length != 99)
        return 1;
    if (retained(1, first, 3, output, sizeof output, &length, small, 7) != 2 ||
        output[0] != 0xa5 || length != 99)
        return 6;
    if (retained(0, first, 3, output, sizeof output, &length, scratch, 512) != 0 ||
        output[0] != 0xa5 || length != 0 || scratch[5] <= 7)
        return 2;
    for (size_t i = 0; i < (size_t)scratch[5]; ++i)
        grown[i] = scratch[i];
    const uint64_t committed = grown[5];
    const uint64_t state = grown[6];
    output[0] = 0xa5;
    length = 99;
    if (retained(1, second, 2, output, sizeof output, &length,
                 grown, (size_t)committed) != 2 ||
        output[0] != 0xa5 || length != 99)
        return 7;
    for (size_t i = 5; i < (size_t)committed; ++i)
        if (grown[i] != scratch[i])
            return 8;
    if (retained(1, second, 2, output, 1, &length, grown, 1024) != 3 ||
        output[0] != 0xa5 || length != 3 || grown[5] != committed ||
        grown[6] != state)
        return 3;
    for (size_t i = 5; i < (size_t)committed; ++i)
        if (grown[i] != scratch[i])
            return 9;
    if (retained(1, second, 2, output, sizeof output, &length, grown, 1024) != 0 ||
        length != 3 || output[0] != 1 || output[1] != 2 || output[2] != 3 ||
        grown[5] <= committed)
        return 4;
    if (retained(1, third, 1, output, sizeof output, &length, grown, 1024) != 0 ||
        length != 2 || output[0] != 4 || output[1] != 5)
        return 5;
    if (retained(0, first, 3, output, sizeof output, &length, grown, 1024) != 0 ||
        length != 0)
        return 10;
    return 0;
}

int main(void) { return check_retained(); }
