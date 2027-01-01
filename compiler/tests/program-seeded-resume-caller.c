// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

extern int seededResume(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                        size_t *, uint64_t *, size_t);

static uint64_t scratch[8388608];
static uint8_t proof[65536];

int main(void) {
    uint8_t empty = 0;
    size_t length = 0;
    int status = seededResume(&empty, 0, 100000, proof, sizeof(proof),
                              &length, scratch, 8388608);
    if (status != 0) {
        fprintf(stderr, "seeded resume: status %d, code %u\n", status,
                length == 1 ? proof[0] : 0);
        return 1;
    }
    return fwrite(proof, 1, length, stdout) == length ? 0 : 2;
}
