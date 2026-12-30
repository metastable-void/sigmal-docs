// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int dependentWindow(const uint8_t *, size_t, uint32_t, uint8_t *,
                           size_t, size_t *, uint64_t *, size_t);
extern int dependentSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                                size_t, size_t *, uint64_t *, size_t);

static uint64_t scratch[4194305];
static uint8_t window_proof[65536];
static uint8_t whole_proof[65536];
static const uint8_t prefix[] =
    "\0\1nNat=.n;id=\\ (A:$ {0}) (x:A)->A=x;";

static int same_proof(const char *final) {
    size_t final_size = strlen(final);
    uint8_t whole[256];
    if (sizeof(prefix) - 1 + final_size > sizeof(whole))
        return 1;
    memcpy(whole, prefix, sizeof(prefix) - 1);
    memcpy(whole + sizeof(prefix) - 1, final, final_size);
    size_t window_size = 0;
    scratch[4194304] = UINT64_C(0x9aa73ef715c204db);
    if (dependentWindow((const uint8_t *)final, final_size, 8192, window_proof,
                        sizeof(window_proof), &window_size, scratch, 4194304) != 0 ||
        scratch[4194304] != UINT64_C(0x9aa73ef715c204db))
        return 2;
    size_t whole_size = 0;
    if (dependentSourceCheck(whole, sizeof(prefix) - 1 + final_size,
                             8192, whole_proof,
                             sizeof(whole_proof), &whole_size, scratch, 4194304) != 0 ||
        scratch[4194304] != UINT64_C(0x9aa73ef715c204db))
        return 3;
    if (whole_size != window_size ||
        memcmp(window_proof, whole_proof, whole_size) != 0)
        return 4;
    return 0;
}

static int rejects(const char *final, uint32_t allowance, uint8_t code) {
    uint8_t answer[8];
    size_t answer_size = 0;
    return dependentWindow((const uint8_t *)final, strlen(final), allowance,
                           answer, sizeof(answer), &answer_size, scratch,
                           4194304) == 4 && answer_size == 1 && answer[0] == code;
}

int main(void) {
    if (same_proof("id Nat 5") != 0 || same_proof(" id Nat 5") != 0 ||
        same_proof("(\\ (y:Nat)->Nat=y) 5") != 0 || same_proof("") != 0)
        return 1;
    if (!rejects("id Missing", 8192, 5) ||
        !rejects("id Nat Nat", 8192, 7) ||
        !rejects("id Nat 5;", 8192, 1) ||
        !rejects("id Nat 5", 1, 3))
        return 2;
    return 0;
}
