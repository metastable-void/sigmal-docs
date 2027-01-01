// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int rootSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                           size_t, size_t *, uint64_t *, size_t);

static uint8_t input[65536];
static uint8_t proof[1048576];
#ifndef SIGMAL_SOURCE_SCRATCH_WORDS
#define SIGMAL_SOURCE_SCRATCH_WORDS 134217728
#endif
static uint64_t scratch[SIGMAL_SOURCE_SCRATCH_WORDS + 1];

int main(void) {
    size_t size = fread(input + 6, 1, sizeof(input) - 6, stdin);
    if (size == 0 || size == sizeof(input) - 6 || ferror(stdin) ||
        fgetc(stdin) != EOF || ferror(stdin))
        return 1;
    input[0] = 0;
    input[1] = 4;
    memcpy(input + 2, "seed", 4);
    scratch[SIGMAL_SOURCE_SCRATCH_WORDS] = UINT64_C(0x1423b6e50ac9d778);
    size_t length = 0;
    int status = rootSourceCheck(input, size + 6, 262144, proof,
                                 sizeof(proof), &length, scratch,
                                 SIGMAL_SOURCE_SCRATCH_WORDS);
    if (scratch[SIGMAL_SOURCE_SCRATCH_WORDS] !=
        UINT64_C(0x1423b6e50ac9d778))
        return 2;
    if (status != 0) {
        fprintf(stderr, "source check: status %d, code %u\n", status,
                length == 1 ? proof[0] : 0);
        return 3;
    }
    if (length > sizeof(proof))
        return 4;
    return fwrite(proof, 1, length, stdout) == length ? 0 : 5;
}
