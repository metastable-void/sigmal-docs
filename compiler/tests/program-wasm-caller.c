// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int addKey(const uint8_t *input, size_t input_len, uint32_t key,
                  uint8_t *output, size_t output_cap, size_t *output_len,
                  uint64_t *scratch, size_t scratch_words);
extern int order(const uint8_t *input, size_t input_len, uint32_t a, uint32_t b,
                 uint8_t *output, size_t output_cap, size_t *output_len,
                 uint64_t *scratch, size_t scratch_words);

extern int tidyProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int lengthBytes(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int wordNat(const uint8_t *input, size_t input_len, uint32_t word,
                   uint8_t *output, size_t output_cap, size_t *output_len,
                   uint64_t *scratch, size_t scratch_words);
extern int listWideNat(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int countOrError(const uint8_t *input, size_t input_len, uint8_t *output,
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
extern int treeProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int leftmostProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                           size_t output_cap, size_t *output_len, uint64_t *scratch,
                           size_t scratch_words);
extern int rightmostProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                            size_t output_cap, size_t *output_len, uint64_t *scratch,
                            size_t scratch_words);
extern int recordChoice(const uint8_t *input, size_t input_len, uint8_t *output,
                        size_t output_cap, size_t *output_len, uint64_t *scratch,
                        size_t scratch_words);
extern int partialFamily(const uint8_t *input, size_t input_len, uint8_t *output,
                         size_t output_cap, size_t *output_len, uint64_t *scratch,
                         size_t scratch_words);
extern int shareScalar(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int filterMade(const uint8_t *input, size_t input_len, uint8_t *output,
                      size_t output_cap, size_t *output_len, uint64_t *scratch,
                      size_t scratch_words);
extern int dynamicKey(const uint8_t *input, size_t input_len, uint8_t *output,
                      size_t output_cap, size_t *output_len, uint64_t *scratch,
                      size_t scratch_words);
extern int branchShare(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int stopAtZero(const uint8_t *input, size_t input_len, uint8_t *output,
                      size_t output_cap, size_t *output_len, uint64_t *scratch,
                      size_t scratch_words);
extern int stopSpecialized(const uint8_t *input, size_t input_len,
                           uint8_t *output, size_t output_cap, size_t *output_len,
                           uint64_t *scratch, size_t scratch_words);
extern int scalarShare(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int olderShare(const uint8_t *input, size_t input_len, uint8_t *output,
                      size_t output_cap, size_t *output_len, uint64_t *scratch,
                      size_t scratch_words);
extern int natLength(const uint8_t *input, size_t input_len, uint8_t *output,
                     size_t output_cap, size_t *output_len, uint64_t *scratch,
                     size_t scratch_words);
extern int closedNaturals(const uint8_t *input, size_t input_len, uint8_t *output,
                          size_t output_cap, size_t *output_len,
                          uint64_t *scratch, size_t scratch_words);
extern int wideNat(const uint8_t *input, size_t input_len, uint8_t *output,
                   size_t output_cap, size_t *output_len,
                   uint64_t *scratch, size_t scratch_words);
extern int stateFold(const uint8_t *input, size_t input_len, uint8_t *output,
                     size_t output_cap, size_t *output_len,
                     uint64_t *scratch, size_t scratch_words);
extern int lookalike(const uint8_t *input, size_t input_len, uint8_t *output,
                     size_t output_cap, size_t *output_len,
                     uint64_t *scratch, size_t scratch_words);
extern int vecFirst(const uint8_t *input, size_t input_len, uint8_t *output,
                    size_t output_cap, size_t *output_len, uint64_t *scratch,
                    size_t scratch_words);
extern int vecRoundTrip(const uint8_t *input, size_t input_len, uint8_t *output,
                        size_t output_cap, size_t *output_len, uint64_t *scratch,
                        size_t scratch_words);
extern int vecNonempty(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);
extern int functionChild(const uint8_t *input, size_t input_len,
                         uint8_t *output, size_t output_cap, size_t *output_len,
                         uint64_t *scratch, size_t scratch_words);
extern int recordFunctionChild(const uint8_t *input, size_t input_len,
                               uint8_t *output, size_t output_cap, size_t *output_len,
                               uint64_t *scratch, size_t scratch_words);
extern int directRecordChild(const uint8_t *input, size_t input_len,
                             uint8_t *output, size_t output_cap, size_t *output_len,
                             uint64_t *scratch, size_t scratch_words);
extern int groupedRecordChild(const uint8_t *input, size_t input_len,
                              uint8_t *output, size_t output_cap, size_t *output_len,
                              uint64_t *scratch, size_t scratch_words);
extern int groupedFunctionChild(const uint8_t *input, size_t input_len,
                                uint8_t *output, size_t output_cap, size_t *output_len,
                                uint64_t *scratch, size_t scratch_words);
extern int freeReverse(const uint8_t *input, size_t input_len,
                       uint8_t *output, size_t output_cap, size_t *output_len,
                       uint64_t *scratch, size_t scratch_words);
extern int freeBound(const uint8_t *input, size_t input_len,
                     uint8_t *output, size_t output_cap, size_t *output_len,
                     uint64_t *scratch, size_t scratch_words);
extern int freeReplay(const uint8_t *input, size_t input_len,
                      uint8_t *output, size_t output_cap, size_t *output_len,
                      uint64_t *scratch, size_t scratch_words);
extern int checkedFilter(const uint8_t *input, size_t input_len,
                         uint8_t *output, size_t output_cap, size_t *output_len,
                         uint64_t *scratch, size_t scratch_words);
extern int errorTwice(const uint8_t *input, size_t input_len,
                      uint8_t *output, size_t output_cap, size_t *output_len,
                      uint64_t *scratch, size_t scratch_words);
extern int decreaseProgram(const uint8_t *input, size_t input_len,
                           uint8_t *output, size_t output_cap, size_t *output_len,
                           uint64_t *scratch, size_t scratch_words);
extern int byteLabel(const uint8_t *input, size_t input_len, uint8_t *output,
                     size_t output_cap, size_t *output_len, uint64_t *scratch,
                     size_t scratch_words);
extern int traceBounds(const uint8_t *input, size_t input_len, uint8_t *output,
                       size_t output_cap, size_t *output_len, uint64_t *scratch,
                       size_t scratch_words);

int check_programs(void) {
    static const uint8_t input[] = {10, 'a', 10, 10, 'b'};
    static const uint8_t zeros[256] = {0};
    static uint64_t large_scratch[16384];
    uint8_t output[8];
    uint64_t scratch[1024];
    size_t length = 99;
    output[0] = 0xa5;
    if (lengthBytes(zeros, 0, output, sizeof output, &length,
                    large_scratch, 16384) != 0 || length != 0 || output[0] != 0xa5)
        return 240;
    if (lengthBytes(zeros, 255, output, sizeof output, &length,
                    large_scratch, 16384) != 0 || length != 1 || output[0] != 255)
        return 241;
    if (lengthBytes(zeros, 256, output, sizeof output, &length,
                    large_scratch, 16384) != 0 || length != 2 ||
        output[0] != 0 || output[1] != 1)
        return 242;
    output[0] = 0xa5;
    if (lengthBytes(zeros, 256, output, 1, &length,
                    large_scratch, 16384) != 3 || length != 2 || output[0] != 0xa5)
        return 243;
    length = 99;
    if (lengthBytes(zeros, 1, output, sizeof output, &length,
                    large_scratch, 5) != 2 || length != 99 || output[0] != 0xa5)
        return 244;
    if (wordNat(zeros, 0, 0, output, sizeof output, &length,
                scratch, 1024) != 0 || length != 0 || output[0] != 0xa5)
        return 245;
    if (wordNat(zeros, 0, UINT32_MAX, output, sizeof output, &length,
                scratch, 1024) != 0 || length != 4 ||
        output[0] != 0xff || output[1] != 0xff ||
        output[2] != 0xff || output[3] != 0xff)
        return 246;
    uint8_t wide_output[17] = {0};
    if (listWideNat(zeros, 1, wide_output, sizeof wide_output, &length,
                scratch, 1024) != 0 || length != 17 || wide_output[16] != 1)
        return 247;
    for (size_t i = 0; i < 16; ++i)
        if (wide_output[i] != 0)
            return 248;
    uint8_t letters[256];
    for (size_t i = 0; i < sizeof letters; ++i)
        letters[i] = 'a';
    output[0] = 0xa5;
    if (countOrError(letters, 0, output, sizeof output, &length,
                     large_scratch, 16384) != 0 || length != 0 || output[0] != 0xa5)
        return 249;
    if (countOrError(letters, 2, output, sizeof output, &length,
                     large_scratch, 16384) != 0 || length != 1 || output[0] != 2)
        return 250;
    if (countOrError(letters, 256, output, sizeof output, &length,
                     large_scratch, 16384) != 0 || length != 2 ||
        output[0] != 0 || output[1] != 1)
        return 251;
    if (countOrError(letters, 255, output, sizeof output, &length,
                     large_scratch, 16384) != 0 || length != 1 || output[0] != 0xff)
        return 254;
    const uint8_t invalid[] = {'a', 0, 'b'};
    if (countOrError(invalid, sizeof invalid, output, sizeof output, &length,
                     large_scratch, 16384) != 4 || length != 1 || output[0] != '?')
        return 252;
    output[0] = 0xa5;
    if (countOrError(letters, 256, output, 1, &length,
                     large_scratch, 16384) != 3 || length != 2 || output[0] != 0xa5)
        return 253;
    length = 99;
    if (countOrError(invalid, sizeof invalid, output, 0, &length,
                     large_scratch, 16384) != 3 || length != 1 || output[0] != 0xa5)
        return 255;
    int count_succeeded = 0;
    for (size_t words = 5; words < 512; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xa5;
        length = 99;
        int status = countOrError(letters, 2, output, sizeof output, &length,
                                  scratch, words);
        if (status == 0) {
            count_succeeded = 1;
            if (length != 1 || output[0] != 2)
                return 254;
        } else if (status != 2 || length != 99 || output[0] != 0xa5) {
            return 254;
        }
        if (scratch[words] != UINT64_C(0x71a6d839e4c20b5f))
            return 254;
    }
    if (!count_succeeded)
        return 254;
    static const uint8_t keyed_input[] = {1, 2, 255};
    if (addKey(keyed_input, 3, 1, output, sizeof output, &length,
               scratch, 1024) != 0 || length != 3 || output[0] != 2 ||
        output[1] != 3 || output[2] != 0)
        return 101;
    length = 99;
    output[0] = 0xa5;
    if (addKey(keyed_input, 3, 1, output, sizeof output, &length,
               scratch, 1) != 2 || length != 99 || output[0] != 0xa5)
        return 102;
    for (size_t words = 5; words < 128; ++words) {
        length = 99;
        output[0] = 0xa5;
        scratch[words] = UINT64_MAX;
        int status = addKey(keyed_input, 3, 1, output, sizeof output, &length,
                            scratch, words);
        if (scratch[words] != UINT64_MAX)
            return 104;
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 105;
        } else if (status != 0 || length != 3 || output[0] != 2 ||
                   output[1] != 3 || output[2] != 0) {
            return 106;
        }
    }
    length = 99;
    if (order(keyed_input, 3, 0x12345678u, 0x02345678u, output,
              sizeof output, &length, scratch, 1024) != 0 || length != 4 ||
        output[0] != 16 || output[1] != 1 || output[2] != 2 ||
        output[3] != 255)
        return 103;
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
    static const uint8_t tree_input[] = {5, 8, 13, 21};
    length = 99;
    if (treeProgram(tree_input, sizeof tree_input, output, sizeof output,
                    &length, scratch, 512) != 0 || length != sizeof tree_input)
        return 19;
    for (size_t i = 0; i < sizeof tree_input; ++i) {
        if (output[i] != tree_input[i])
            return 20;
    }
    for (size_t words = 5; words < 512; ++words) {
        output[0] = 0xa5;
        length = 99;
        int status = treeProgram(tree_input, sizeof tree_input, output,
                                 sizeof output, &length, scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 21;
        } else {
            if (status != 0 || length != sizeof tree_input)
                return 22;
            for (size_t i = 0; i < sizeof tree_input; ++i) {
                if (output[i] != tree_input[i])
                    return 23;
            }
        }
    }
    static const uint8_t shared_input[20] = {0};
    length = 99;
    if (leftmostProgram(shared_input, sizeof shared_input, output, sizeof output,
                        &length, scratch, 512) != 0 || length != 1 ||
        output[0] != 7)
        return 24;
    length = 99;
    if (rightmostProgram(tree_input, sizeof tree_input, output, sizeof output,
                         &length, scratch, 512) != 0 || length != 1 ||
        output[0] != tree_input[0])
        return 25;
    static const uint8_t record_input[] = {0, 1, 2, 255};
    length = 99;
    if (recordChoice(record_input, sizeof record_input, output, sizeof output,
                     &length, scratch, 1024) != 0 || length != sizeof record_input ||
        output[0] != 0 || output[1] != 3 || output[2] != 5 ||
        output[3] != 255)
        return 26;
    for (size_t words = 5; words < 1024; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = recordChoice(record_input, sizeof record_input, output,
                                  sizeof output, &length, scratch, words);
        if (scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 30;
        if (status == 2) {
            if (length != 99)
                return 27;
            for (size_t i = 0; i < sizeof output; ++i) {
                if (output[i] != 0xa5)
                    return 28;
            }
        } else if (status != 0 || length != sizeof record_input ||
                   output[0] != 0 || output[1] != 3 || output[2] != 5 ||
                   output[3] != 255) {
            return 29;
        }
    }
    static const uint8_t partial_input[] = {3, 5, 6};
    length = 99;
    if (partialFamily(partial_input, sizeof partial_input, output, sizeof output,
                      &length, scratch, 1024) != 0 || length != 2 ||
        output[0] != 5 || output[1] != 6)
        return 208;
    static const uint8_t partial_stop[] = {0, 5};
    length = 99;
    if (partialFamily(partial_stop, sizeof partial_stop, output, sizeof output,
                      &length, scratch, 1024) != 0 || length != 0)
        return 209;
    for (size_t words = 5; words < 1024; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = partialFamily(partial_input, sizeof partial_input, output,
                                   sizeof output, &length, scratch, words);
        if (scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 210;
        if (status == 2) {
            if (length != 99)
                return 211;
            for (size_t i = 0; i < sizeof output; ++i)
                if (output[i] != 0xa5)
                    return 211;
        } else if (status != 0 || length != 2 ||
                   output[0] != 5 || output[1] != 6) {
            return 212;
        }
    }
    static uint64_t share_scratch[16384];
    static const uint8_t share_short[] = {1, 2, 3, 4};
    length = 99;
    if (shareScalar(share_short, sizeof share_short, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 190)
        return 31;
    uint8_t share_long[20];
    for (size_t i = 0; i < sizeof share_long; ++i)
        share_long[i] = 1;
    length = 99;
    if (shareScalar(share_long, sizeof share_long, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 254)
        return 32;
    static const uint8_t made_input[] = {0, 1, 0, 2};
    length = 99;
    if (filterMade(made_input, sizeof made_input, output, sizeof output,
                   &length, share_scratch, 4096) != 0 || length != 4 ||
        output[0] != 1 || output[1] != 1 || output[2] != 2 || output[3] != 2)
        return 33;
    length = 99;
    if (filterMade(made_input, 0, output, sizeof output,
                   &length, share_scratch, 4096) != 0 || length != 0)
        return 34;
    static const uint8_t key_input[] = {0, 1, 2};
    length = 99;
    if (dynamicKey(key_input, sizeof key_input, output, sizeof output,
                   &length, share_scratch, 4096) != 0 || length != sizeof key_input ||
        output[0] != 2 || output[1] != 1 || output[2] != 2)
        return 35;
    length = 99;
    if (branchShare(share_long, sizeof share_long, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 20)
        return 36;
    uint8_t branch_long[40];
    for (size_t i = 0; i < sizeof branch_long; ++i)
        branch_long[i] = 1;
    length = 99;
    if (branchShare(branch_long, sizeof branch_long, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 40)
        return 37;
    uint8_t stop_input[201] = {0};
    for (size_t i = 1; i < sizeof stop_input; ++i)
        stop_input[i] = 1;
    length = 99;
    if (stopAtZero(stop_input, sizeof stop_input, output, sizeof output,
                   &length, scratch, 1024) != 0 || length != 0)
        return 213;
    length = 99;
    if (stopSpecialized(stop_input, sizeof stop_input, output, sizeof output,
                        &length, scratch, 1024) != 0 || length != 0)
        return 217;
    static const uint8_t stop_mixed[] = {3, 5, 0, 9};
    length = 99;
    if (stopAtZero(stop_mixed, sizeof stop_mixed, output, sizeof output,
                   &length, scratch, 1024) != 0 || length != 2 ||
        output[0] != 3 || output[1] != 5)
        return 214;
    length = 99;
    if (stopSpecialized(stop_mixed, sizeof stop_mixed, output, sizeof output,
                        &length, scratch, 1024) != 0 || length != 2 ||
        output[0] != 3 || output[1] != 5)
        return 218;
    for (size_t i = 0; i < sizeof output; ++i)
        output[i] = 0xa5;
    scratch[64] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (stopAtZero(stop_input, sizeof stop_input, output, sizeof output,
                   &length, scratch, 64) != 2 || length != 99 ||
        output[0] != 0xa5 ||
        scratch[64] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 215;
    for (size_t i = 1; i < sizeof output; ++i)
        if (output[i] != 0xa5)
            return 216;
    length = 99;
    if (scalarShare(share_long, sizeof share_long, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 255)
        return 42;
    length = 99;
    if (scalarShare(share_short, sizeof share_short, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 175)
        return 43;
    length = 99;
    if (olderShare(share_long, sizeof share_long, output, sizeof output,
                   &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 40)
        return 44;
    length = 99;
    if (olderShare(share_short, sizeof share_short, output, sizeof output,
                   &length, share_scratch, 4096) != 0 || length != 1 ||
        output[0] != 20)
        return 45;
    for (size_t words = 5; words < 512; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = branchShare(share_short, sizeof share_short, output,
                                 sizeof output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 38;
        if (status == 2) {
            if (length != 99)
                return 39;
            for (size_t i = 0; i < sizeof output; ++i) {
                if (output[i] != 0xa5)
                    return 40;
            }
        } else if (status != 0 || length != 1 || output[0] != 10) {
            return 41;
        }
    }
    for (size_t n = 0; n <= sizeof branch_long; ++n) {
        output[0] = 0xa5;
        length = 99;
        if (natLength(branch_long, n, output, sizeof output, &length,
                      share_scratch, 4096) != 0 || length != (n == 0 ? 0 : 1) ||
            (n != 0 && output[0] != (n == 1 ? 1 : 2)))
            return 46;
    }
    static const uint8_t closed_input[] = {0, 1, 2, 3};
    for (size_t i = 0; i < sizeof closed_input; ++i) {
        length = 99;
        if (closedNaturals(closed_input + i, 1, output, sizeof output,
                           &length, share_scratch, 4096) != 0 ||
            length != 1 || output[0] != 47 - i)
            return 89;
    }
    output[0] = 0xa5;
    length = 99;
    if (closedNaturals(closed_input, 1, output, sizeof output, &length,
                       share_scratch, 8) != 2 || length != 99 ||
        output[0] != 0xa5)
        return 90;
    for (uint8_t b = 0; b < 2; ++b) {
        length = 99;
        if (wideNat(&b, 1, output, sizeof output, &length,
                    share_scratch, 1024) != 0 || length != 1 ||
            output[0] != (b == 0 ? 7 : 1))
            return 91;
    }
    output[0] = 0xa5;
    length = 99;
    if (wideNat(closed_input, 1, output, sizeof output, &length,
                share_scratch, 64) != 2 || length != 99 || output[0] != 0xa5)
        return 92;
    static const uint8_t state_input[] = {3, 0, 2};
    length = 99;
    if (stateFold(state_input, 0, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 1 || output[0] != 1)
        return 91;
    length = 99;
    if (stateFold(state_input, 3, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 4 ||
        output[0] != 1 || output[1] != 3 || output[2] != 0 || output[3] != 2)
        return 92;
    output[0] = 0xa5;
    length = 99;
    const uint8_t high_byte = 255;
    share_scratch[300] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    if (stateFold(&high_byte, 1, output, sizeof output, &length,
                  share_scratch, 300) != 2 || length != 99 || output[0] != 0xa5 ||
        share_scratch[300] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 93;
    length = 99;
    if (lookalike(state_input, 1, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 1 || output[0] != 7)
        return 94;
    length = 99;
    if (stateFold(&high_byte, 1, output, sizeof output, &length,
                  share_scratch, 16384) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 255)
        return 95;
    length = 99;
    if (vecFirst(choices, sizeof choices, output, sizeof output, &length,
                 share_scratch, 4096) != 0 || length != 1 || output[0] != 0)
        return 47;
    length = 99;
    if (vecFirst(choices, 0, output, sizeof output, &length,
                 share_scratch, 4096) != 0 || length != 0)
        return 48;
    length = 99;
    if (vecRoundTrip(choices, sizeof choices, output, sizeof output,
                     &length, share_scratch, 4096) != 0 ||
        length != sizeof choices ||
        output[0] != choices[0] || output[1] != choices[1] ||
        output[2] != choices[2] || output[3] != choices[3])
        return 49;
    length = 99;
    if (vecNonempty(choices, sizeof choices, output, sizeof output,
                    &length, share_scratch, 4096) != 0 ||
        length != sizeof choices + 1 || output[0] != 43 ||
        output[1] != choices[0] || output[2] != choices[1] ||
        output[3] != choices[2] || output[4] != choices[3])
        return 50;
    length = 99;
    if (vecNonempty(choices, 0, output, sizeof output,
                    &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 42)
        return 51;
    static const uint8_t nested[] = {9, 5, 6};
    static const uint8_t expected[4][6] = {
        {0}, {7, 9}, {3, 7, 5, 9}, {3, 3, 7, 6, 5, 9}
    };
    for (size_t n = 0; n <= sizeof nested; ++n) {
        length = 99;
        if (functionChild(nested, n, output, sizeof output, &length,
                          share_scratch, 4096) != 0 ||
            length != 2 * n)
            return 52;
        for (size_t i = 0; i < length; ++i) {
            if (output[i] != expected[n][i])
                return 52;
        }
    }
    static const uint8_t missed[] = {1, 0, 1};
    static const uint8_t missed_expected[] = {3, 3, 7, 1, 0, 1};
    length = 99;
    if (functionChild(missed, sizeof missed, output, sizeof output, &length,
                      share_scratch, 4096) != 0 || length != 6)
        return 53;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != missed_expected[i])
            return 53;
    }
    for (size_t words = 5; words < 512; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = functionChild(nested, sizeof nested, output,
                                   sizeof output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 54;
        if (status == 2) {
            if (length != 99)
                return 55;
            for (size_t i = 0; i < sizeof output; ++i) {
                if (output[i] != 0xa5)
                    return 55;
            }
        } else {
            if (status != 0 || length != 6)
                return 56;
            for (size_t i = 0; i < length; ++i) {
                if (output[i] != expected[3][i])
                    return 56;
            }
        }
    }
    static const uint8_t record_child_expected[] = {9, 5, 6, 7};
    length = 99;
    if (recordFunctionChild(nested, sizeof nested, output, sizeof output,
                            &length, share_scratch, 4096) != 0 || length != 4)
        return 140;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != record_child_expected[i])
            return 140;
    }
    int record_child_exhausted = 0;
    for (size_t words = 5; words < 512; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = recordFunctionChild(nested, sizeof nested, output,
                                         sizeof output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 141;
        if (status == 2) {
            record_child_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 142;
        } else {
            if (status != 0 || length != 4)
                return 143;
            for (size_t i = 0; i < length; ++i) {
                if (output[i] != record_child_expected[i])
                    return 143;
            }
        }
    }
    if (!record_child_exhausted)
        return 144;
    static const uint8_t direct_expected[] = {9, 9, 9, 5, 5, 5, 6, 6, 6, 42};
    uint8_t direct_output[16];
    length = 99;
    if (directRecordChild(nested, sizeof nested, direct_output, sizeof direct_output,
                          &length, share_scratch, 4096) != 0 ||
        length != sizeof direct_expected)
        return 160;
    for (size_t i = 0; i < length; ++i) {
        if (direct_output[i] != direct_expected[i])
            return 160;
    }
    length = 99;
    if (directRecordChild(nested, 0, direct_output, sizeof direct_output,
                          &length, share_scratch, 4096) != 0 ||
        length != 1 || direct_output[0] != 42)
        return 161;
    int direct_exhausted = 0;
    int direct_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        for (size_t i = 0; i < sizeof direct_output; ++i)
            direct_output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = directRecordChild(nested, sizeof nested, direct_output,
                                       sizeof direct_output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 162;
        if (status == 2) {
            direct_exhausted = 1;
            if (length != 99 || direct_output[0] != 0xa5)
                return 163;
        } else if (status == 0 && length == sizeof direct_expected) {
            direct_completed = 1;
            for (size_t i = 0; i < length; ++i) {
                if (direct_output[i] != direct_expected[i])
                    return 164;
            }
        } else {
            return 164;
        }
    }
    if (!direct_exhausted || !direct_completed)
        return 165;
    static const uint8_t grouped_expected[] = {9, 5, 6, 42};
    length = 99;
    if (groupedRecordChild(nested, sizeof nested, output, sizeof output,
                           &length, share_scratch, 4096) != 0 ||
        length != sizeof grouped_expected)
        return 170;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != grouped_expected[i])
            return 170;
    }
    length = 99;
    if (groupedRecordChild(nested, 0, output, sizeof output,
                           &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 42)
        return 171;
    int grouped_exhausted = 0;
    int grouped_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = groupedRecordChild(nested, sizeof nested, output,
                                        sizeof output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 172;
        if (status == 2) {
            grouped_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 173;
        } else if (status == 0 && length == sizeof grouped_expected) {
            grouped_completed = 1;
            for (size_t i = 0; i < length; ++i) {
                if (output[i] != grouped_expected[i])
                    return 174;
            }
        } else {
            return 174;
        }
    }
    if (!grouped_exhausted || !grouped_completed)
        return 175;
    static const uint8_t grouped_function_expected[] = {9, 4, 9, 4, 9, 4, 7};
    length = 99;
    if (groupedFunctionChild(nested, sizeof nested, output, sizeof output,
                             &length, share_scratch, 4096) != 0 ||
        length != sizeof grouped_function_expected)
        return 180;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != grouped_function_expected[i])
            return 180;
    }
    length = 99;
    if (groupedFunctionChild(nested, 0, output, sizeof output,
                             &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 7)
        return 181;
    int grouped_function_exhausted = 0;
    int grouped_function_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = groupedFunctionChild(nested, sizeof nested, output,
                                          sizeof output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 182;
        if (status == 2) {
            grouped_function_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 183;
        } else if (status == 0 && length == sizeof grouped_function_expected) {
            grouped_function_completed = 1;
            for (size_t i = 0; i < length; ++i) {
                if (output[i] != grouped_function_expected[i])
                    return 184;
            }
        } else {
            return 184;
        }
    }
    if (!grouped_function_exhausted || !grouped_function_completed)
        return 185;
    static const uint8_t free_expected[] = {7, 6, 10};
    length = 99;
    if (freeReverse(nested, sizeof nested, output, sizeof output,
                    &length, share_scratch, 4096) != 0 || length != sizeof free_expected)
        return 145;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != free_expected[i])
            return 145;
    }
    length = 99;
    if (freeReverse(nested, 0, output, sizeof output, &length,
                    share_scratch, 4096) != 0 || length != 0)
        return 146;
    int free_exhausted = 0;
    for (size_t words = 5; words < 512; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = freeReverse(nested, sizeof nested, output,
                                 sizeof output, &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 147;
        if (status == 2) {
            free_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 148;
        } else {
            if (status != 0 || length != sizeof free_expected)
                return 149;
            for (size_t i = 0; i < length; ++i) {
                if (output[i] != free_expected[i])
                    return 149;
            }
        }
    }
    if (!free_exhausted)
        return 150;
    static const uint8_t bound_expected[] = {9, 9, 10, 7, 6};
    length = 99;
    if (freeBound(nested, sizeof nested, output, sizeof output,
                  &length, share_scratch, 4096) != 0 || length != sizeof bound_expected)
        return 151;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != bound_expected[i])
            return 151;
    }
    length = 99;
    if (freeBound(nested, 0, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 0)
        return 152;
    length = 99;
    if (freeBound(nested, 1, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 1 || output[0] != 10)
        return 154;
    static const uint8_t bound_distinct[] = {200, 255, 20};
    static const uint8_t bound_distinct_expected[] = {200, 200, 201, 21, 0};
    length = 99;
    if (freeBound(bound_distinct, sizeof bound_distinct, output, sizeof output,
                  &length, share_scratch, 4096) != 0 ||
        length != sizeof bound_distinct_expected)
        return 155;
    for (size_t i = 0; i < length; ++i) {
        if (output[i] != bound_distinct_expected[i])
            return 155;
    }
    int bound_exhausted = 0;
    int bound_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = freeBound(nested, sizeof nested, output, sizeof output,
                               &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 153;
        if (status == 2) {
            bound_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 156;
        } else if (status == 0 && length == sizeof bound_expected) {
            bound_completed = 1;
            for (size_t i = 0; i < length; ++i) {
                if (output[i] != bound_expected[i])
                    return 157;
            }
        } else {
            return 157;
        }
    }
    if (!bound_exhausted || !bound_completed)
        return 158;
    uint8_t replies[] = {7, 1, 9};
    length = 99;
    if (freeReplay(replies, 0, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 10)
        return 190;
    output[0] = 0xa5;
    length = 99;
    if (freeReplay(replies, 0, output, 1, &length,
                   share_scratch, 4096) != 3 || length != 2 || output[0] != 0xa5)
        return 201;
    length = 99;
    if (freeReplay(replies, 0, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 10)
        return 202;
    replies[0] = 10;
    length = 99;
    if (freeReplay(replies, 1, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 10)
        return 203;
    replies[0] = 7;
    for (size_t i = 0; i < 4096; ++i)
        share_scratch[i] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (freeReplay(replies, 1, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 7)
        return 191;
    length = 99;
    if (freeReplay(replies, 2, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 12)
        return 192;
    length = 99;
    if (freeReplay(replies, 3, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 0 || output[1] != 9)
        return 204;
    replies[1] = 0;
    length = 99;
    if (freeReplay(replies, 2, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 11)
        return 193;
    replies[2] = 0;
    length = 99;
    if (freeReplay(replies, 3, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 0 || output[1] != 42)
        return 205;
    replies[2] = 1;
    length = 99;
    if (freeReplay(replies, 3, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 0 || output[1] != 7)
        return 206;
    replies[2] = 9;
    output[0] = 0xa5;
    length = 99;
    if (freeReplay(replies, 3, output, sizeof output, &length,
                   share_scratch, 4096) != 4 || length != 0 || output[0] != 0xa5)
        return 207;
    replies[1] = 2;
    output[0] = 0xa5;
    length = 99;
    if (freeReplay(replies, 2, output, sizeof output, &length,
                   share_scratch, 4096) != 4 || length != 0 || output[0] != 0xa5)
        return 194;
    static const uint8_t surplus[] = {7, 1, 9, 99};
    output[0] = 0xa5;
    length = 99;
    if (freeReplay(surplus, sizeof surplus, output, sizeof output, &length,
                   share_scratch, 4096) != 4 || length != 0 || output[0] != 0xa5)
        return 195;
    replies[0] = 3;
    length = 99;
    if (freeReplay(replies, 1, output, sizeof output, &length,
                   share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 3)
        return 196;
    replies[0] = 7;
    replies[1] = 1;
    replies[2] = 9;
    int replay_exhausted = 0;
    int replay_completed = 0;
    for (size_t words = 5; words <= 2048; ++words) {
        for (size_t i = 0; i < sizeof output; ++i)
            output[i] = 0xa5;
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = freeReplay(replies, 3, output, sizeof output,
                                &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 197;
        if (status == 2) {
            replay_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 198;
        } else if (status == 0 && length == 2 &&
                   output[0] == 0 && output[1] == 9) {
            replay_completed = 1;
            break;
        } else {
            return 199;
        }
    }
    if (!replay_exhausted || !replay_completed)
        return 200;
    static const uint8_t result_ok[] = {'a', 'b'};
    length = 99;
    if (checkedFilter(result_ok, sizeof result_ok, output, sizeof output,
                      &length, share_scratch, 4096) != 0 || length != 2 ||
        output[0] != 'a' || output[1] != 'b')
        return 57;
    static const uint8_t result_err[] = {'a', 0, 'b'};
    length = 99;
    if (checkedFilter(result_err, sizeof result_err, output, sizeof output,
                      &length, share_scratch, 4096) != 4 || length != 1 ||
        output[0] != '?')
        return 58;
    output[0] = 0xa5;
    length = 99;
    if (checkedFilter(result_err, sizeof result_err, output, 0,
                      &length, share_scratch, 4096) != 3 || length != 1 ||
        output[0] != 0xa5)
        return 59;
    for (size_t which = 0; which < 2; ++which) {
        const uint8_t *source = which == 0 ? result_ok : result_err;
        size_t source_len = which == 0 ? sizeof result_ok : sizeof result_err;
        int expected_status = which == 0 ? 0 : 4;
        size_t expected_len = which == 0 ? 2 : 1;
        int saw_exhausted = 0;
        int saw_complete = 0;
        for (size_t words = 5; words < 512; ++words) {
            for (size_t i = 0; i < sizeof output; ++i)
                output[i] = 0xa5;
            share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
            length = 99;
            int status = checkedFilter(source, source_len, output,
                                       sizeof output, &length, share_scratch, words);
            if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
                return 60;
            if (status == 2) {
                saw_exhausted = 1;
                if (length != 99)
                    return 60;
                for (size_t i = 0; i < sizeof output; ++i) {
                    if (output[i] != 0xa5)
                        return 60;
                }
            } else {
                saw_complete = 1;
                if (status != expected_status || length != expected_len ||
                    output[0] != (which == 0 ? 'a' : '?') ||
                    (which == 0 && output[1] != 'b'))
                    return 60;
            }
        }
        if (!saw_exhausted || !saw_complete)
            return 60;
    }
    output[0] = 0xa5;
    length = 99;
    if (errorTwice(NULL, 0, NULL, 0, &length,
                   share_scratch, 4096) != 4 || length != 0 || output[0] != 0xa5)
        return 61;
    uint8_t overlap_error[] = {5, 6, 0xa5, 0xa5};
    length = 99;
    if (errorTwice(overlap_error, 2, overlap_error, 4, &length,
                   share_scratch, 4096) != 4 || length != 4 ||
        overlap_error[0] != 5 || overlap_error[1] != 5 ||
        overlap_error[2] != 6 || overlap_error[3] != 6)
        return 62;
    static const uint8_t decrease_input[] = {1, 2, 3, 4, 5, 6, 7, 8, 9};
    for (size_t n = 0; n <= sizeof decrease_input; ++n) {
        length = 99;
        if (decreaseProgram(decrease_input, n, output, sizeof output, &length,
                            share_scratch, 4096) != 0 ||
            length != 1 || output[0] != (uint8_t)((n + 1) / 2))
            return 63;
    }
    output[0] = 0xa5;
    length = 99;
    if (decreaseProgram(decrease_input, 5, output, sizeof output, &length,
                        share_scratch, 5) != 2 || length != 99 || output[0] != 0xa5)
        return 64;
    static const uint8_t label_input[] = {'A'};
    static const uint8_t label_expected[] = {0, 255, 'd', 'a', 't', 'a', '\n'};
    length = 99;
    if (byteLabel(label_input, 0, output, sizeof output, &length,
                  share_scratch, 16384) != 0 || length != 0)
        return 65;
    length = 99;
    if (byteLabel(label_input, 1, output, sizeof output, &length,
                  share_scratch, 16384) != 0 || length != sizeof label_expected)
        return 66;
    for (size_t i = 0; i < sizeof label_expected; ++i) {
        if (output[i] != label_expected[i])
            return 67;
    }
    output[0] = 0xa5;
    share_scratch[1024] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (byteLabel(label_input, 1, output, sizeof output, &length,
                  share_scratch, 1024) != 2 || length != 99 || output[0] != 0xa5 ||
        share_scratch[1024] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 68;
    static const uint8_t bounds_expected[] = {255, 254, 253};
    length = 99;
    if (traceBounds(label_input, 1, output, sizeof output, &length,
                    share_scratch, 16384) != 0 || length != sizeof bounds_expected)
        return 69;
    for (size_t i = 0; i < sizeof bounds_expected; ++i) {
        if (output[i] != bounds_expected[i])
            return 70;
    }
    return 0;
}
