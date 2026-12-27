// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int tidyProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int chooseOperand(const uint8_t *input, size_t input_len, uint8_t *output,
                         size_t output_cap, size_t *output_len, uint64_t *scratch,
                         size_t scratch_words);

int check_programs(void) {
    static const uint8_t input[] = {10, 'a', 10, 10, 'b'};
    uint8_t output[4];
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
    return 0;
}
