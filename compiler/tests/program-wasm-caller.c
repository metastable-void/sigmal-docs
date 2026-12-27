// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int tidyProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int chooseOperand(const uint8_t *input, size_t input_len, uint8_t *output,
                         size_t output_cap, size_t *output_len, uint64_t *scratch,
                         size_t scratch_words);
extern int optionChoice(const uint8_t *input, size_t input_len, uint8_t *output,
                        size_t output_cap, size_t *output_len, uint64_t *scratch,
                        size_t scratch_words);
extern int filterZeros(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int variantScalar(const uint8_t *input, size_t input_len, uint8_t *output,
                         size_t output_cap, size_t *output_len, uint64_t *scratch,
                         size_t scratch_words);
extern int floatProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                        size_t output_cap, size_t *output_len, uint64_t *scratch,
                        size_t scratch_words);
extern int variantFields(const uint8_t *input, size_t input_len, uint8_t *output,
                         size_t output_cap, size_t *output_len, uint64_t *scratch,
                         size_t scratch_words);

int check_programs(void) {
    static const uint8_t input[] = {10, 'a', 10, 10, 'b'};
    uint8_t output[8];
    uint64_t scratch[512];
    size_t length = 99;
    if (tidyProgram(input, sizeof input, output, sizeof output, &length,
                    scratch, 512) != 0)
        return 1;
    if (length != 4 || output[0] != 'a' || output[1] != 10 ||
        output[2] != 'b' || output[3] != 10)
        return 2;
    static const uint8_t choices[] = {0, 2, 0, 255};
    length = 99;
    if (chooseOperand(choices, sizeof choices, output, sizeof output, &length,
                      scratch, 512) != 0)
        return 3;
    if (length != 4 || output[0] != 42 || output[1] != 3 ||
        output[2] != 3 || output[3] != 0)
        return 4;
    static const uint8_t optional[] = {0, 3, 0, 4};
    length = 99;
    if (optionChoice(optional, sizeof optional, output, sizeof output, &length,
                     scratch, 512) != 0)
        return 5;
    if (length != 3 || output[0] != 3 || output[1] != 0 || output[2] != 4)
        return 6;
    static const uint8_t some_input[] = {5, 3, 0};
    length = 99;
    if (optionChoice(some_input, sizeof some_input, output, sizeof output,
                     &length, scratch, 512) != 0 || length != 3 ||
        output[0] != 5 || output[1] != 3 || output[2] != 0)
        return 10;
    length = 99;
    if (filterZeros(optional, sizeof optional, output, sizeof output, &length,
                    scratch, 512) != 0 || length != 2 ||
        output[0] != 3 || output[1] != 4)
        return 11;
    static const uint8_t high_bytes[] = {0, 255, 128, 0};
    length = 99;
    if (filterZeros(high_bytes, sizeof high_bytes, output, sizeof output,
                    &length, scratch, 512) != 0 || length != 2 ||
        output[0] != 255 || output[1] != 128)
        return 12;
    output[0] = 0xa5;
    output[1] = 0xa5;
    length = 99;
    if (filterZeros(optional, sizeof optional, output, 1, &length,
                    scratch, 512) != 3 || length != 2 ||
        output[0] != 0xa5 || output[1] != 0xa5)
        return 13;
    scratch[32] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (filterZeros(optional, sizeof optional, output, sizeof output,
                    &length, scratch, 32) != 2 || length != 99 ||
        output[0] != 0xa5 || output[1] != 0xa5 ||
        scratch[32] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 14;
    length = 99;
    output[0] = 0xa5;
    if (optionChoice(optional, sizeof optional, output, sizeof output, &length,
                     scratch, 8) != 2 || length != 99 || output[0] != 0xa5)
        return 7;
    static const uint8_t field_input[] = {3, 0};
    length = 99;
    if (variantFields(field_input, sizeof field_input, output, sizeof output,
                      &length, scratch, 512) != 0)
        return 8;
    if (length != 4 || output[0] != 3 || output[1] != 9 ||
        output[2] != 3 || output[3] != 0)
        return 9;
    static const uint8_t scalar_input[] = {0, 255, 128};
    length = 99;
    if (variantScalar(scalar_input, sizeof scalar_input, output, sizeof output,
                      &length, scratch, 512) != 0 || length != 3 ||
        output[0] != 1 || output[1] != 0 || output[2] != 129)
        return 15;
    length = 99;
    if (variantScalar(scalar_input, 1, output, sizeof output, &length,
                      scratch, 44) != 0 || length != 1 || output[0] != 1)
        return 16;
    output[0] = 0xa5;
    length = 99;
    if (variantScalar(scalar_input + 1, 1, output, sizeof output, &length,
                      scratch, 44) != 2 || length != 99 || output[0] != 0xa5)
        return 17;
    static const uint8_t float_input[] = {0, 1};
    length = 99;
    if (floatProgram(float_input, sizeof float_input, output, sizeof output,
                     &length, scratch, 512) != 0 || length != 8 ||
        output[0] != 55 || output[1] != 77 || output[2] != 11 ||
        output[3] != 33 || output[4] != 66 || output[5] != 88 ||
        output[6] != 22 || output[7] != 44)
        return 18;
    return 0;
}
