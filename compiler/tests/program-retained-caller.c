// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int retained(uint32_t resume, const uint8_t *input, size_t input_len,
                    uint8_t *output, size_t output_cap, size_t *output_len,
                    uint64_t *scratch, size_t scratch_words);
extern int retainedInitial(uint32_t resume, const uint8_t *input, size_t input_len,
                           uint8_t *output, size_t output_cap, size_t *output_len,
                           uint64_t *scratch, size_t scratch_words);
extern int retainedShared(uint32_t resume, const uint8_t *input,
                          size_t input_len, uint8_t *output, size_t output_cap,
                          size_t *output_len, uint64_t *scratch,
                          size_t scratch_words);
extern int retainedClosure(uint32_t resume, const uint8_t *input,
                           size_t input_len, uint8_t *output, size_t output_cap,
                           size_t *output_len, uint64_t *scratch,
                           size_t scratch_words);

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
    uint64_t limited[512] = {0};
    size_t checked_fallback = 0;
    for (size_t cap = (size_t)committed + 1; cap < 512; ++cap) {
        for (size_t i = 0; i < (size_t)committed; ++i)
            limited[i] = scratch[i];
        if (retained(1, second, 2, output, sizeof output, &length,
                     limited, cap) == 0 && limited[5] > committed) {
            if (length != 3 || output[0] != 1 || output[1] != 2 ||
                output[2] != 3 ||
                retained(1, third, 1, output, sizeof output, &length,
                         limited, 512) != 0 ||
                length != 2 || output[0] != 4 || output[1] != 5)
                return 21;
            ++checked_fallback;
        }
    }
    if (checked_fallback < 2)
        return 22;
    output[0] = 0xa5;
    length = 99;
    if (retained(1, second, 2, output, sizeof output, &length,
                 grown, (size_t)committed) != 2 ||
        output[0] != 0xa5 || length != 99)
        return 7;
    for (size_t i = 5; i < (size_t)committed; ++i)
        if (i != 7 && grown[i] != scratch[i])
            return 8;
    if (retained(1, second, 2, output, 1, &length, grown, 1024) != 3 ||
        output[0] != 0xa5 || length != 3 || grown[5] != committed ||
        grown[6] != state)
        return 3;
    for (size_t i = 5; i < (size_t)committed; ++i)
        if (i != 7 && grown[i] != scratch[i])
            return 9;
    if (retained(1, second, 2, output, sizeof output, &length, grown, 1024) != 0 ||
        length != 3 || output[0] != 1 || output[1] != 2 || output[2] != 3 ||
        grown[5] >= committed)
        return 4;
    if (retained(1, third, 1, output, sizeof output, &length, grown, 1024) != 0 ||
        length != 2 || output[0] != 4 || output[1] != 5)
        return 5;
    for (size_t i = 0; i < 32; ++i) {
        if (retained(1, first, 3, output, sizeof output, &length,
                     grown, 1024) != 0 || grown[5] > committed ||
            length != (i == 0 ? 1 : 3) ||
            output[0] != (i == 0 ? 6 : 1))
            return 20;
    }
    if (retained(0, first, 3, output, sizeof output, &length, grown, 1024) != 0 ||
        length != 0)
        return 10;
    if (retainedInitial(0, first, 3, output, sizeof output, &length,
                        scratch, 512) != 0 ||
        length != 1 || output[0] != 90)
        return 19;
    static uint64_t shared_scratch[8192];
    uint8_t forty[40];
    for (size_t i = 0; i < 40; ++i)
        forty[i] = 1;
    if (retainedShared(0, forty, 40, output, sizeof output, &length,
                       shared_scratch, 8192) != 0 ||
        length != 1 || output[0] != 40)
        return 11;
    const uint64_t shared_committed = shared_scratch[5];
    if (retainedShared(1, forty, 40, output, sizeof output, &length,
                       shared_scratch, 8192) != 0 ||
        length != 1 || output[0] != 40 || shared_scratch[5] != shared_committed)
        return 12;
    static uint64_t closure_scratch[16384];
    static uint64_t closure_snapshot[16384];
    if (retainedClosure(0, forty, 40, output, sizeof output, &length,
                        closure_scratch, 16384) != 0 ||
        length != 0)
        return 13;
    const uint64_t closure_heap = closure_scratch[5];
    for (size_t i = 5; i < (size_t)closure_heap; ++i)
        closure_snapshot[i] = closure_scratch[i];
    output[0] = 0xa5;
    length = 99;
    if (retainedClosure(1, forty, 0, output, 1, &length,
                        closure_scratch, 16384) != 3 ||
        output[0] != 0xa5 || length != 2 || closure_scratch[5] != closure_heap)
        return 14;
    for (size_t i = 5; i < (size_t)closure_heap; ++i)
        if (i != 7 && closure_scratch[i] != closure_snapshot[i])
            return 15;
    if (retainedClosure(1, forty, 0, output, sizeof output, &length,
                        closure_scratch, 16384) != 0 ||
        length != 2 || output[0] != 40 || output[1] != 40)
        return 16;
    if (retainedClosure(0, forty, 40, output, sizeof output, &length,
                        closure_scratch, 8) != 2 || closure_scratch[5] != 0)
        return 17;
    if (retainedClosure(1, forty, 0, output, sizeof output, &length,
                        closure_scratch, 16384) != 2)
        return 18;
    return 0;
}

int main(void) { return check_retained(); }
