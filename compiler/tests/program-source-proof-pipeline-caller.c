// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#ifdef SIGMAL_PROOF_OUTPUT
#include <stdio.h>
#endif

extern int sourceProof(const uint8_t *, size_t, uint32_t, uint32_t,
                       uint8_t *, size_t, size_t *, uint64_t *, size_t);

static uint64_t scratch[4194305];
#ifdef SIGMAL_DEPENDENT_SOURCE
static const char dependent_identity[] =
    "id=\\ (A : $ { 0 }) (x : A) -> A = x;id Nat";
#endif

static int run(const uint8_t *goal, size_t goal_len, const char *source,
               uint32_t source_allowance, uint32_t proof_allowance) {
    static const uint8_t prefix[] = {0, 3, 'n', 'a', 't',
                                     'N', 'a', 't', '=', '.', 'n', 'a', 't', ';'};
    uint8_t input[512];
    size_t source_len = strlen(source);
    if (goal_len > 255 || 1 + goal_len + sizeof(prefix) + source_len >
                              sizeof(input))
        return -1;
    input[0] = (uint8_t)goal_len;
    memcpy(input + 1, goal, goal_len);
    memcpy(input + 1 + goal_len, prefix, sizeof(prefix));
    memcpy(input + 1 + goal_len + sizeof(prefix), source, source_len);
    uint8_t output[4096] = {0};
    size_t length = 0;
    scratch[4194304] = UINT64_C(0x5ab28c7f3619e004);
    int result = sourceProof(input,
                             1 + goal_len + sizeof(prefix) + source_len,
                             source_allowance, proof_allowance,
                             output, sizeof(output), &length, scratch, 4194304);
    if (scratch[4194304] != UINT64_C(0x5ab28c7f3619e004))
        return -1;
    if (result == 0) {
        if (length <= 1 || output[0] != 0x88)
            return -1;
#ifdef SIGMAL_PROOF_OUTPUT
        if (fwrite(output, 1, length, stdout) != length)
            return -1;
#endif
        return 256;
    }
    return result == 4 && length == 2 ? 16 * output[0] + output[1] : -1;
}

#ifdef SIGMAL_PROOF_OUTPUT
int main(void) {
    static const uint8_t function[] = {
        0x48, 0x83, 3, 0x82, 10, 0, 0x82, 10, 0
    };
    int verdict = run(function, sizeof(function),
#ifdef SIGMAL_DEPENDENT_SOURCE
                      dependent_identity, 8192, 8192);
#else
                      "id=\\ (x : Nat) -> Nat = x;id", 100, 8192);
#endif
    if (verdict != 256)
        fprintf(stderr, "pipeline emit verdict %d\n", verdict);
    return verdict == 256 ? 0 : 1;
}
#else
int main(void) {
    static const uint8_t nat[] = {0x43, 0x82, 10, 0};
    static const uint8_t function[] = {
        0x48, 0x83, 3, 0x82, 10, 0, 0x82, 10, 0
    };
    static const char identity[] = "id=\\ (x : Nat) -> Nat = x;id 3";
    if (run(nat, sizeof(nat), "0", 100, 8192) != 256)
        return 1;
    if (run(nat, sizeof(nat), identity, 100, 8192) != 256)
        return 2;
    if (run(function, sizeof(function), identity, 100, 8192) != 17)
        return 3;
    if (run(nat, sizeof(nat),
            "id=\\ (x : Nat) -> Nat = x;id", 100, 8192) != 17)
        return 9;
    if (run(nat, sizeof(nat), identity, 100, 0) != 19)
        return 4;
    if (run(nat, sizeof(nat), identity, 10, 8192) != 3)
        return 12;
    if (run(nat, sizeof(nat), "id=\\ (x : Nat) -> Nat = x;id Nat",
            100, 8192) != 7)
        return 5;
    if (run(nat, sizeof(nat), "id=\\ (x : Nat) -> Nat = x;id Nat",
            100, 0) != 7)
        return 7;
    static const uint8_t truncated[] = {0x43};
    if (run(truncated, sizeof(truncated), "", 100, 8192) != 18)
        return 6;
    static const uint8_t short_frame[] = {1};
    uint8_t output[2] = {0};
    size_t length = 0;
    if (sourceProof(short_frame, sizeof(short_frame), 100, 8192,
                    output, sizeof(output), &length, scratch, 4194304) != 4 ||
        length != 2 || output[0] != 2 || output[1] != 2)
        return 8;
#ifdef SIGMAL_DEPENDENT_SOURCE
    if (run(function, sizeof(function), dependent_identity, 8192, 8192) != 256)
        return 10;
    if (run(nat, sizeof(nat), dependent_identity, 8192, 8192) != 17)
        return 11;
    if (run(function, sizeof(function), dependent_identity, 90, 8192) != 3)
        return 13;
#endif
    return 0;
}
#endif
