// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

extern int sourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);

static uint64_t scratch[4194304];

int main(void) {
    uint8_t input[8192] = {0, 0}, output[32768];
    size_t size = fread(input + 2, 1, sizeof input - 2, stdin);
    size_t length = 0;
    if (size == sizeof input - 2 && fgetc(stdin) != EOF)
        return 1;
    if (ferror(stdin))
        return 1;
    if (sourceCheck(input, size + 2, 4096, output, sizeof output,
                    &length, scratch, 4194304) != 0)
        return 2;
    return fwrite(output, 1, length, stdout) == length ? 0 : 3;
}
