// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int addKey(const uint8_t *input, size_t input_len, uint32_t key,
                  uint8_t *output, size_t output_cap, size_t *output_len,
                  uint64_t *scratch, size_t scratch_words);
extern int order(const uint8_t *input, size_t input_len, uint32_t a, uint32_t b,
                 uint8_t *output, size_t output_cap, size_t *output_len,
                 uint64_t *scratch, size_t scratch_words);

extern int reverseBytes(const uint8_t *input, size_t input_len, uint8_t *output,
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
extern int firstByte(const uint8_t *input, size_t input_len, uint8_t *output,
                     size_t output_cap, size_t *output_len, uint64_t *scratch,
                     size_t scratch_words);
extern int copyBytes(const uint8_t *input, size_t input_len, uint8_t *output,
                     size_t output_cap, size_t *output_len, uint64_t *scratch,
                     size_t scratch_words);
extern int escapeProgram(const uint8_t *input, size_t input_len, uint8_t *output,
                         size_t output_cap, size_t *output_len, uint64_t *scratch,
                         size_t scratch_words);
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
extern int nestedStop(const uint8_t *input, size_t input_len, uint8_t *output,
                      size_t output_cap, size_t *output_len, uint64_t *scratch,
                      size_t scratch_words);
extern int sumStop(const uint8_t *input, size_t input_len, uint8_t *output,
                   size_t output_cap, size_t *output_len, uint64_t *scratch,
                   size_t scratch_words);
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

int main(void) {
    const uint8_t input[] = {1, 2, 3, 4};
    static const uint8_t zeros[256] = {0};
    static uint64_t large_scratch[16384];
    uint8_t output[8] = {0xa5};
    uint64_t scratch[1024];
    size_t length = 99;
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
    const uint8_t keyed[] = {2, 3, 4, 5};
    if (addKey(input, 4, 1, output, 8, &length, scratch, 1024) != 0 ||
        length != 4 || memcmp(output, keyed, 4) != 0)
        return 101;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (addKey(input, 4, 1, output, 8, &length, scratch, 1) != 2 ||
        length != 99 || output[0] != 0xa5)
        return 102;
    for (size_t words = 5; words < 128; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        scratch[words] = UINT64_MAX;
        int status = addKey(input, 4, 1, output, 8, &length, scratch, words);
        if (scratch[words] != UINT64_MAX)
            return 105;
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 106;
        } else if (status != 0 || length != 4 ||
                   memcmp(output, keyed, 4) != 0) {
            return 107;
        }
    }
    length = 99;
    if (addKey(input, 0, 42, output, 8, &length, scratch, 1024) != 0 ||
        length != 0)
        return 103;
    length = 99;
    if (order(input, 4, 0x12345678u, 0x02345678u, output, 8,
              &length, scratch, 1024) != 0 || length != 5 ||
        output[0] != 16 || memcmp(output + 1, input, 4) != 0)
        return 104;
    if (reverseBytes(input, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || output[0] != 4 || output[1] != 3 ||
        output[2] != 2 || output[3] != 1)
        return 1;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (reverseBytes(input, 4, output, 2, &length, scratch, 512) != 3 ||
        length != 4 || output[0] != 0xa5)
        return 2;
    length = 99;
    if (reverseBytes(input, 4, output, 8, &length, scratch, 8) != 2 ||
        length != 99 || output[0] != 0xa5)
        return 3;
    length = 99;
    if (reverseBytes(input, 0, output, 8, &length, scratch, 512) != 0 ||
        length != 0)
        return 4;
    for (size_t words = 5; words < 128; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        int status = reverseBytes(input, 4, output, 8, &length, scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 5;
        } else if (status != 0 || length != 4 || output[0] != 4 ||
                   output[1] != 3 || output[2] != 2 || output[3] != 1) {
            return 6;
        }
    }
    uint8_t in_place[] = {1, 2, 3, 4};
    length = 99;
    if (reverseBytes(in_place, 4, in_place, 4, &length, scratch, 512) != 0 ||
        length != 4 || in_place[0] != 4 || in_place[1] != 3 ||
        in_place[2] != 2 || in_place[3] != 1)
        return 7;
    length = 99;
    if (firstByte(input, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 1 || output[0] != 1)
        return 8;
    length = 99;
    if (firstByte(input, 0, output, 8, &length, scratch, 512) != 0 ||
        length != 0)
        return 9;
    length = 99;
    if (copyBytes(input, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || memcmp(input, output, 4) != 0)
        return 10;
    const uint8_t escaped_input[] = {0, 128, 0};
    const uint8_t escaped_expected[] = {0, 0, 128, 0, 0};
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (escapeProgram(escaped_input, 3, output, 8, &length, scratch, 512) != 0 ||
        length != 5 || memcmp(output, escaped_expected, 5) != 0)
        return 11;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (escapeProgram(escaped_input, 3, output, 4, &length, scratch, 512) != 3 ||
        length != 5 || output[0] != 0xa5)
        return 12;
    for (size_t words = 5; words < 128; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        int status = escapeProgram(escaped_input, 3, output, 8, &length,
                                   scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 13;
        } else if (status != 0 || length != 5 ||
                   memcmp(output, escaped_expected, 5) != 0) {
            return 14;
        }
    }
    const uint8_t untidy[] = {65, 10, 10, 66};
    const uint8_t tidy[] = {65, 10, 66, 10};
    length = 99;
    if (tidyProgram(untidy, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || memcmp(output, tidy, 4) != 0)
        return 15;
    length = 99;
    if (tidyProgram(untidy, 0, output, 8, &length, scratch, 512) != 0 ||
        length != 0)
        return 16;
    const uint8_t choices[] = {0, 2, 0, 255};
    const uint8_t chosen[] = {42, 3, 3, 0};
    length = 99;
    if (chooseOperand(choices, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || memcmp(output, chosen, 4) != 0)
        return 17;
    const uint8_t optional[] = {0, 3, 0, 4};
    const uint8_t kept[] = {3, 0, 4};
    length = 99;
    if (optionChoice(optional, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 3 || memcmp(output, kept, 3) != 0)
        return 18;
    const uint8_t some_input[] = {5, 3, 0};
    length = 99;
    if (optionChoice(some_input, 3, output, 8, &length, scratch, 512) != 0 ||
        length != 3 || memcmp(output, some_input, 3) != 0)
        return 25;
    length = 99;
    if (filterZeros(optional, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 2 || output[0] != 3 || output[1] != 4)
        return 26;
    length = 99;
    if (filterZeros(optional, 0, output, 8, &length, scratch, 512) != 0 ||
        length != 0)
        return 27;
    const uint8_t high_bytes[] = {0, 255, 128, 0};
    length = 99;
    if (filterZeros(high_bytes, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 2 || output[0] != 255 || output[1] != 128)
        return 30;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (filterZeros(optional, 4, output, 1, &length, scratch, 512) != 3 ||
        length != 2 || output[0] != 0xa5 || output[7] != 0xa5)
        return 31;
    memset(output, 0xa5, sizeof output);
    scratch[32] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (filterZeros(optional, 4, output, 8, &length, scratch, 32) != 2 ||
        length != 99 || scratch[32] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 32;
    for (size_t i = 0; i < sizeof output; ++i) {
        if (output[i] != 0xa5)
            return 33;
    }
    for (size_t words = 5; words < 160; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        int status = optionChoice(optional, 4, output, 8, &length,
                                  scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 19;
        } else if (status != 0 || length != 3 ||
                   memcmp(output, kept, 3) != 0) {
            return 20;
        }
    }
    for (size_t words = 5; words < 160; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        int status = filterZeros(optional, 4, output, 8, &length,
                                 scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 28;
        } else if (status != 0 || length != 2 ||
                   output[0] != 3 || output[1] != 4) {
            return 29;
        }
    }
    const uint8_t field_input[] = {3, 0};
    const uint8_t field_output[] = {3, 9, 3, 0};
    length = 99;
    if (variantFields(field_input, 2, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || memcmp(output, field_output, 4) != 0)
        return 21;
    length = 99;
    if (variantFields(optional, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || output[0] != 1 || output[1] != 3 ||
        output[2] != 0 || output[3] != 4)
        return 22;
    for (size_t words = 5; words < 160; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        int status = variantFields(field_input, 2, output, 8, &length,
                                   scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 23;
        } else if (status != 0 || length != 4 ||
                   memcmp(output, field_output, 4) != 0) {
            return 24;
        }
    }
    const uint8_t scalar_input[] = {0, 255, 128};
    const uint8_t scalar_output[] = {1, 0, 129};
    length = 99;
    if (variantScalar(scalar_input, 3, output, 8, &length, scratch, 512) != 0 ||
        length != 3 || memcmp(output, scalar_output, 3) != 0)
        return 34;
    length = 99;
    if (variantScalar(scalar_input, 1, output, 8, &length, scratch, 44) != 0 ||
        length != 1 || output[0] != 1)
        return 35;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (variantScalar(scalar_input + 1, 1, output, 8, &length,
                      scratch, 44) != 2 || length != 99 || output[0] != 0xa5)
        return 36;
    const uint8_t float_input[] = {0, 1};
    const uint8_t float_output[] = {55, 77, 11, 33, 66, 88, 22, 44};
    length = 99;
    if (floatProgram(float_input, sizeof float_input, output, sizeof output,
                     &length, scratch, 512) != 0 || length != sizeof float_output ||
        memcmp(output, float_output, sizeof float_output) != 0)
        return 37;
    length = 99;
    if (treeProgram(input, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 4 || memcmp(output, input, 4) != 0)
        return 38;
    length = 99;
    if (treeProgram(input, 0, output, 8, &length, scratch, 512) != 0 ||
        length != 0)
        return 39;
    for (size_t words = 5; words < 512; ++words) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        int status = treeProgram(input, 4, output, 8, &length, scratch, words);
        if (status == 2) {
            if (length != 99 || output[0] != 0xa5)
                return 40;
        } else if (status != 0 || length != 4 ||
                   memcmp(output, input, 4) != 0) {
            return 41;
        }
    }
    uint8_t shared_input[20] = {0};
    length = 99;
    if (leftmostProgram(shared_input, sizeof shared_input, output, 8,
                        &length, scratch, 512) != 0 || length != 1 ||
        output[0] != 7)
        return 42;
    length = 99;
    if (rightmostProgram(input, 4, output, 8, &length, scratch, 512) != 0 ||
        length != 1 || output[0] != 1)
        return 43;
    length = 99;
    if (rightmostProgram(input, 0, output, 8, &length, scratch, 512) != 0 ||
        length != 1 || output[0] != 7)
        return 44;
    const uint8_t record_input[] = {0, 1, 2, 255};
    const uint8_t record_expected[] = {0, 3, 5, 255};
    length = 99;
    if (recordChoice(record_input, 4, output, 8, &length, scratch, 1024) != 0 ||
        length != 4 || memcmp(output, record_expected, 4) != 0)
        return 45;
    for (size_t words = 5; words < 1024; ++words) {
        memset(output, 0xa5, sizeof output);
        scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = recordChoice(record_input, 4, output, 8, &length,
                                  scratch, words);
        if (scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 49;
        if (status == 2) {
            if (length != 99)
                return 46;
            for (size_t i = 0; i < sizeof output; ++i) {
                if (output[i] != 0xa5)
                    return 47;
            }
        } else if (status != 0 || length != 4 ||
                   memcmp(output, record_expected, 4) != 0) {
            return 48;
        }
    }
    const uint8_t partial_input[] = {3, 5, 6};
    length = 99;
    if (partialFamily(partial_input, sizeof partial_input, output, 8, &length,
                      scratch, 1024) != 0 || length != 2 ||
        output[0] != 5 || output[1] != 6)
        return 208;
    const uint8_t partial_stop[] = {0, 5};
    length = 99;
    if (partialFamily(partial_stop, sizeof partial_stop, output, 8, &length,
                      scratch, 1024) != 0 || length != 0)
        return 209;
    for (size_t words = 5; words < 1024; ++words) {
        memset(output, 0xa5, sizeof output);
        scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = partialFamily(partial_input, sizeof partial_input, output,
                                   8, &length, scratch, words);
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
    length = 99;
    if (shareScalar(input, 4, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 1 || output[0] != 190)
        return 50;
    uint8_t share_input[20];
    memset(share_input, 1, sizeof share_input);
    length = 99;
    if (shareScalar(share_input, sizeof share_input, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 1 || output[0] != 254)
        return 51;
    const uint8_t made_input[] = {0, 1, 0, 2};
    length = 99;
    if (filterMade(made_input, sizeof made_input, output, 8, &length,
                   share_scratch, 4096) != 0 || length != 4 ||
        output[0] != 1 || output[1] != 1 || output[2] != 2 || output[3] != 2)
        return 52;
    length = 99;
    if (filterMade(made_input, 0, output, 8, &length,
                   share_scratch, 4096) != 0 || length != 0)
        return 53;
    const uint8_t key_input[] = {0, 1, 2};
    const uint8_t key_expected[] = {2, 1, 2};
    length = 99;
    if (dynamicKey(key_input, sizeof key_input, output, 8, &length,
                   share_scratch, 4096) != 0 || length != sizeof key_expected ||
        memcmp(output, key_expected, sizeof key_expected) != 0)
        return 54;
    length = 99;
    if (branchShare(share_input, sizeof share_input, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 1 || output[0] != 20)
        return 55;
    uint8_t branch_input[40];
    memset(branch_input, 1, sizeof branch_input);
    length = 99;
    if (branchShare(branch_input, sizeof branch_input, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 1 || output[0] != 40)
        return 56;
    uint8_t stop_input[201] = {0};
    memset(stop_input + 1, 1, sizeof stop_input - 1);
    length = 99;
    if (stopAtZero(stop_input, sizeof stop_input, output, 8, &length,
                   scratch, 1024) != 0 || length != 0)
        return 213;
    length = 99;
    if (stopSpecialized(stop_input, sizeof stop_input, output, 8, &length,
                        scratch, 1024) != 0 || length != 0)
        return 217;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (nestedStop(stop_input, sizeof stop_input, output, 8, &length,
                   scratch, 1024) != 0 || length != 0 || output[0] != 0xa5)
        return 230;
    const uint8_t nested_input[] = {1, 2, 0, 9};
    length = 99;
    if (nestedStop(nested_input, sizeof nested_input, output, 8, &length,
                   scratch, 1024) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 2)
        return 231;
    const uint8_t nested_shared_input[] = {2, 3, 0, 9};
    length = 99;
    if (nestedStop(nested_shared_input, sizeof nested_shared_input, output, 8, &length,
                   scratch, 1024) != 0 || length != 2 ||
        output[0] != 2 || output[1] != 3)
        return 235;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (sumStop(stop_input, sizeof stop_input, output, 8, &length,
                scratch, 1024) != 0 || length != 1 ||
        output[0] != 0 || output[1] != 0xa5)
        return 232;
    length = 99;
    if (sumStop(nested_input, sizeof nested_input, output, 8, &length,
                scratch, 1024) != 0 || length != 1 || output[0] != 3)
        return 233;
    const uint8_t wrapping_input[] = {255, 2};
    length = 99;
    if (sumStop(wrapping_input, sizeof wrapping_input, output, 8, &length,
                scratch, 1024) != 0 || length != 1 || output[0] != 1)
        return 234;
    const uint8_t stop_mixed[] = {3, 5, 0, 9};
    length = 99;
    if (stopAtZero(stop_mixed, sizeof stop_mixed, output, 8, &length,
                   scratch, 1024) != 0 || length != 2 ||
        output[0] != 3 || output[1] != 5)
        return 214;
    length = 99;
    if (stopSpecialized(stop_mixed, sizeof stop_mixed, output, 8, &length,
                        scratch, 1024) != 0 || length != 2 ||
        output[0] != 3 || output[1] != 5)
        return 218;
    memset(output, 0xa5, sizeof output);
    scratch[64] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (stopAtZero(stop_input, sizeof stop_input, output, 8, &length,
                   scratch, 64) != 2 || length != 99 || output[0] != 0xa5 ||
        scratch[64] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 215;
    for (size_t i = 1; i < sizeof output; ++i)
        if (output[i] != 0xa5)
            return 216;
    length = 99;
    if (scalarShare(share_input, sizeof share_input, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 1 || output[0] != 255)
        return 61;
    length = 99;
    if (scalarShare(input, 4, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 1 || output[0] != 175)
        return 62;
    length = 99;
    if (olderShare(share_input, sizeof share_input, output, 8, &length,
                   share_scratch, 4096) != 0 || length != 1 || output[0] != 40)
        return 63;
    length = 99;
    if (olderShare(input, 4, output, 8, &length,
                   share_scratch, 4096) != 0 || length != 1 || output[0] != 20)
        return 64;
    for (size_t words = 5; words < 512; ++words) {
        memset(output, 0xa5, sizeof output);
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = branchShare(input, 4, output, 8, &length,
                                 share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 57;
        if (status == 2) {
            if (length != 99)
                return 58;
            for (size_t i = 0; i < sizeof output; ++i) {
                if (output[i] != 0xa5)
                    return 59;
            }
        } else if (status != 0 || length != 1 || output[0] != 10) {
            return 60;
        }
    }
    for (size_t n = 0; n <= sizeof branch_input; ++n) {
        output[0] = 0xa5;
        length = 99;
        if (natLength(branch_input, n, output, 8, &length,
                      share_scratch, 4096) != 0 || length != (n == 0 ? 0 : 1) ||
            (n != 0 && output[0] != (n == 1 ? 1 : 2)))
            return 65;
    }
    static const uint8_t closed_input[] = {0, 1, 2, 3};
    for (size_t i = 0; i < sizeof closed_input; ++i) {
        length = 99;
        if (closedNaturals(closed_input + i, 1, output, sizeof output,
                           &length, share_scratch, 4096) != 0 ||
            length != 1 || output[0] != 47 - i)
            return 121;
    }
    output[0] = 0xa5;
    length = 99;
    if (closedNaturals(closed_input, 1, output, sizeof output, &length,
                       share_scratch, 8) != 2 || length != 99 ||
        output[0] != 0xa5)
        return 122;
    for (uint8_t b = 0; b < 2; ++b) {
        length = 99;
        if (wideNat(&b, 1, output, sizeof output, &length,
                    share_scratch, 1024) != 0 || length != 1 ||
            output[0] != (b == 0 ? 7 : 1))
            return 123;
    }
    output[0] = 0xa5;
    length = 99;
    if (wideNat(closed_input, 1, output, sizeof output, &length,
                share_scratch, 64) != 2 || length != 99 || output[0] != 0xa5)
        return 124;
    static const uint8_t state_input[] = {3, 0, 2};
    length = 99;
    if (stateFold(state_input, 0, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 1 || output[0] != 1)
        return 123;
    length = 99;
    if (stateFold(state_input, 3, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 4 ||
        output[0] != 1 || output[1] != 3 || output[2] != 0 || output[3] != 2)
        return 124;
    output[0] = 0xa5;
    length = 99;
    const uint8_t high_byte = 255;
    share_scratch[300] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    if (stateFold(&high_byte, 1, output, sizeof output, &length,
                  share_scratch, 300) != 2 || length != 99 || output[0] != 0xa5 ||
        share_scratch[300] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 125;
    length = 99;
    if (lookalike(state_input, 1, output, sizeof output, &length,
                  share_scratch, 4096) != 0 || length != 1 || output[0] != 7)
        return 126;
    length = 99;
    if (stateFold(&high_byte, 1, output, sizeof output, &length,
                  share_scratch, 16384) != 0 || length != 2 ||
        output[0] != 1 || output[1] != 255)
        return 127;
    length = 99;
    if (vecFirst(input, 4, output, 8, &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 1)
        return 66;
    length = 99;
    if (vecFirst(input, 0, output, 8, &length, share_scratch, 4096) != 0 ||
        length != 0)
        return 67;
    output[0] = 0xa5;
    length = 99;
    if (vecFirst(input, 4, output, 0, &length, share_scratch, 4096) != 3 ||
        length != 1 || output[0] != 0xa5)
        return 68;
    length = 99;
    if (vecRoundTrip(input, 4, output, 8, &length, share_scratch, 4096) != 0 ||
        length != 4 || memcmp(input, output, 4) != 0)
        return 69;
    length = 99;
    if (vecRoundTrip(input, 0, output, 8, &length, share_scratch, 4096) != 0 ||
        length != 0)
        return 70;
    length = 99;
    if (vecNonempty(input, 4, output, 8, &length, share_scratch, 4096) != 0 ||
        length != 5 || output[0] != 43 || memcmp(input, output + 1, 4) != 0)
        return 71;
    length = 99;
    if (vecNonempty(input, 0, output, 8, &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 42)
        return 72;
    const uint8_t nested[] = {9, 5, 6};
    const uint8_t expected[4][6] = {
        {0}, {7, 9}, {3, 7, 5, 9}, {3, 3, 7, 6, 5, 9}
    };
    for (size_t n = 0; n <= sizeof nested; ++n) {
        memset(output, 0xa5, sizeof output);
        length = 99;
        if (functionChild(nested, n, output, 8, &length, share_scratch,
                          4096) != 0 || length != 2 * n ||
            memcmp(output, expected[n], length) != 0)
            return 73;
    }
    const uint8_t missed[] = {1, 0, 1};
    length = 99;
    const uint8_t missed_expected[] = {3, 3, 7, 1, 0, 1};
    if (functionChild(missed, sizeof missed, output, 8, &length,
                      share_scratch, 4096) != 0 || length != 6 ||
        memcmp(output, missed_expected, 6) != 0)
        return 74;
    for (size_t words = 5; words < 512; ++words) {
        memset(output, 0xa5, sizeof output);
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = functionChild(nested, sizeof nested, output, 8, &length,
                                   share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 75;
        if (status == 2) {
            if (length != 99)
                return 76;
            for (size_t i = 0; i < sizeof output; ++i) {
                if (output[i] != 0xa5)
                    return 76;
            }
        } else if (status != 0 || length != 6 ||
                   memcmp(output, expected[3], 6) != 0)
            return 77;
    }
    const uint8_t record_child_expected[] = {9, 5, 6, 7};
    length = 99;
    if (recordFunctionChild(nested, sizeof nested, output, 8, &length,
                            share_scratch, 4096) != 0 || length != 4 ||
        memcmp(output, record_child_expected, 4) != 0)
        return 140;
    int record_child_exhausted = 0;
    for (size_t words = 5; words < 512; ++words) {
        memset(output, 0xa5, sizeof output);
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = recordFunctionChild(nested, sizeof nested, output, 8,
                                         &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 141;
        if (status == 2) {
            record_child_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 142;
        } else if (status != 0 || length != 4 ||
                   memcmp(output, record_child_expected, 4) != 0)
            return 143;
    }
    if (!record_child_exhausted)
        return 144;
    const uint8_t direct_expected[] = {9, 9, 9, 5, 5, 5, 6, 6, 6, 42};
    uint8_t direct_output[16];
    length = 99;
    if (directRecordChild(nested, sizeof nested, direct_output, sizeof direct_output,
                          &length, share_scratch, 4096) != 0 ||
        length != sizeof direct_expected ||
        memcmp(direct_output, direct_expected, sizeof direct_expected) != 0)
        return 160;
    length = 99;
    if (directRecordChild(nested, 0, direct_output, sizeof direct_output,
                          &length, share_scratch, 4096) != 0 ||
        length != 1 || direct_output[0] != 42)
        return 161;
    int direct_exhausted = 0;
    int direct_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        memset(direct_output, 0xa5, sizeof direct_output);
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
        } else if (status == 0 && length == sizeof direct_expected &&
                   memcmp(direct_output, direct_expected, sizeof direct_expected) == 0) {
            direct_completed = 1;
        } else {
            return 164;
        }
    }
    if (!direct_exhausted || !direct_completed)
        return 165;
    const uint8_t grouped_expected[] = {9, 5, 6, 42};
    length = 99;
    if (groupedRecordChild(nested, sizeof nested, output, sizeof output,
                           &length, share_scratch, 4096) != 0 ||
        length != sizeof grouped_expected ||
        memcmp(output, grouped_expected, sizeof grouped_expected) != 0)
        return 170;
    length = 99;
    if (groupedRecordChild(nested, 0, output, sizeof output,
                           &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 42)
        return 171;
    int grouped_exhausted = 0;
    int grouped_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        memset(output, 0xa5, sizeof output);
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
        } else if (status == 0 && length == sizeof grouped_expected &&
                   memcmp(output, grouped_expected, sizeof grouped_expected) == 0) {
            grouped_completed = 1;
        } else {
            return 174;
        }
    }
    if (!grouped_exhausted || !grouped_completed)
        return 175;
    const uint8_t grouped_function_expected[] = {9, 4, 9, 4, 9, 4, 7};
    length = 99;
    if (groupedFunctionChild(nested, sizeof nested, output, sizeof output,
                             &length, share_scratch, 4096) != 0 ||
        length != sizeof grouped_function_expected ||
        memcmp(output, grouped_function_expected, sizeof grouped_function_expected) != 0)
        return 180;
    length = 99;
    if (groupedFunctionChild(nested, 0, output, sizeof output,
                             &length, share_scratch, 4096) != 0 ||
        length != 1 || output[0] != 7)
        return 181;
    int grouped_function_exhausted = 0;
    int grouped_function_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        memset(output, 0xa5, sizeof output);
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
        } else if (status == 0 && length == sizeof grouped_function_expected &&
                   memcmp(output, grouped_function_expected,
                          sizeof grouped_function_expected) == 0) {
            grouped_function_completed = 1;
        } else {
            return 184;
        }
    }
    if (!grouped_function_exhausted || !grouped_function_completed)
        return 185;
    const uint8_t free_expected[] = {7, 6, 10};
    length = 99;
    if (freeReverse(nested, sizeof nested, output, 8, &length,
                    share_scratch, 4096) != 0 || length != sizeof free_expected ||
        memcmp(output, free_expected, sizeof free_expected) != 0)
        return 145;
    length = 99;
    if (freeReverse(nested, 0, output, 8, &length,
                    share_scratch, 4096) != 0 || length != 0)
        return 146;
    int free_exhausted = 0;
    for (size_t words = 5; words < 512; ++words) {
        memset(output, 0xa5, sizeof output);
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = freeReverse(nested, sizeof nested, output, 8,
                                 &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 147;
        if (status == 2) {
            free_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 148;
        } else if (status != 0 || length != sizeof free_expected ||
                   memcmp(output, free_expected, sizeof free_expected) != 0)
            return 149;
    }
    if (!free_exhausted)
        return 150;
    const uint8_t bound_expected[] = {9, 9, 10, 7, 6};
    length = 99;
    if (freeBound(nested, sizeof nested, output, 8, &length,
                  share_scratch, 4096) != 0 || length != sizeof bound_expected ||
        memcmp(output, bound_expected, sizeof bound_expected) != 0)
        return 151;
    length = 99;
    if (freeBound(nested, 0, output, 8, &length,
                  share_scratch, 4096) != 0 || length != 0)
        return 152;
    length = 99;
    if (freeBound(nested, 1, output, 8, &length,
                  share_scratch, 4096) != 0 || length != 1 || output[0] != 10)
        return 154;
    const uint8_t bound_distinct[] = {200, 255, 20};
    const uint8_t bound_distinct_expected[] = {200, 200, 201, 21, 0};
    length = 99;
    if (freeBound(bound_distinct, sizeof bound_distinct, output, 8, &length,
                  share_scratch, 4096) != 0 || length != sizeof bound_distinct_expected ||
        memcmp(output, bound_distinct_expected, sizeof bound_distinct_expected) != 0)
        return 155;
    int bound_exhausted = 0;
    int bound_completed = 0;
    for (size_t words = 64; words <= 2048; words *= 2) {
        memset(output, 0xa5, sizeof output);
        share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
        length = 99;
        int status = freeBound(nested, sizeof nested, output, 8,
                               &length, share_scratch, words);
        if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
            return 153;
        if (status == 2) {
            bound_exhausted = 1;
            if (length != 99 || output[0] != 0xa5)
                return 156;
        } else if (status == 0 && length == sizeof bound_expected &&
                   memcmp(output, bound_expected, sizeof bound_expected) == 0) {
            bound_completed = 1;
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
    memset(share_scratch, 0xa5, sizeof share_scratch);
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
    const uint8_t surplus[] = {7, 1, 9, 99};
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
        memset(output, 0xa5, sizeof output);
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
    const uint8_t result_ok[] = {'a', 'b'};
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (checkedFilter(result_ok, sizeof result_ok, output, 8, &length,
                      share_scratch, 4096) != 0 || length != 2 ||
        memcmp(output, result_ok, 2) != 0)
        return 78;
    const uint8_t result_err[] = {'a', 0, 'b'};
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (checkedFilter(result_err, sizeof result_err, output, 8, &length,
                      share_scratch, 4096) != 4 || length != 1 || output[0] != '?')
        return 79;
    output[0] = 0xa5;
    length = 99;
    if (checkedFilter(result_err, sizeof result_err, output, 0, &length,
                      share_scratch, 4096) != 3 || length != 1 || output[0] != 0xa5)
        return 80;
    for (size_t which = 0; which < 2; ++which) {
        const uint8_t *source = which == 0 ? result_ok : result_err;
        size_t source_len = which == 0 ? sizeof result_ok : sizeof result_err;
        int expected_status = which == 0 ? 0 : 4;
        size_t expected_len = which == 0 ? 2 : 1;
        const uint8_t *expected_bytes = which == 0 ? result_ok : (const uint8_t *)"?";
        int saw_exhausted = 0;
        int saw_complete = 0;
        for (size_t words = 5; words < 512; ++words) {
            memset(output, 0xa5, sizeof output);
            share_scratch[words] = UINT64_C(0xa5a5a5a5a5a5a5a5);
            length = 99;
            int status = checkedFilter(source, source_len, output, 8, &length,
                                       share_scratch, words);
            if (share_scratch[words] != UINT64_C(0xa5a5a5a5a5a5a5a5))
                return 81;
            if (status == 2) {
                saw_exhausted = 1;
                if (length != 99)
                    return 81;
                for (size_t i = 0; i < sizeof output; ++i) {
                    if (output[i] != 0xa5)
                        return 81;
                }
            } else {
                saw_complete = 1;
                if (status != expected_status || length != expected_len ||
                    memcmp(output, expected_bytes, expected_len) != 0)
                    return 81;
            }
        }
        if (!saw_exhausted || !saw_complete)
            return 81;
    }
    length = 99;
    if (checkedFilter(result_ok, 0, output, 8, &length,
                      share_scratch, 4096) != 0 || length != 0)
        return 82;
    output[0] = 0xa5;
    length = 99;
    if (errorTwice(NULL, 0, NULL, 0, &length,
                   share_scratch, 4096) != 4 || length != 0 || output[0] != 0xa5)
        return 83;
    uint8_t overlap_error[] = {5, 6, 0xa5, 0xa5};
    length = 99;
    if (errorTwice(overlap_error, 2, overlap_error, 4, &length,
                   share_scratch, 4096) != 4 || length != 4 ||
        overlap_error[0] != 5 || overlap_error[1] != 5 ||
        overlap_error[2] != 6 || overlap_error[3] != 6)
        return 84;
    const uint8_t decrease_input[] = {1, 2, 3, 4, 5, 6, 7, 8, 9};
    for (size_t n = 0; n <= sizeof decrease_input; ++n) {
        length = 99;
        if (decreaseProgram(decrease_input, n, output, sizeof output, &length,
                            share_scratch, 4096) != 0 ||
            length != 1 || output[0] != (uint8_t)((n + 1) / 2))
            return 85;
    }
    output[0] = 0xa5;
    length = 99;
    if (decreaseProgram(decrease_input, 5, output, sizeof output, &length,
                        share_scratch, 5) != 2 || length != 99 || output[0] != 0xa5)
        return 86;
    uint64_t byte_scratch[16384];
    const uint8_t label_input[] = {'A'};
    const uint8_t label_expected[] = {0, 255, 'd', 'a', 't', 'a', '\n'};
    length = 99;
    if (byteLabel(label_input, 0, output, sizeof output, &length,
                  byte_scratch, 16384) != 0 || length != 0)
        return 87;
    length = 99;
    if (byteLabel(label_input, 1, output, sizeof output, &length,
                  byte_scratch, 16384) != 0 || length != sizeof label_expected ||
        memcmp(output, label_expected, sizeof label_expected) != 0)
        return 88;
    memset(output, 0xa5, sizeof output);
    length = 99;
    if (byteLabel(label_input, 1, output, sizeof output, &length,
                  byte_scratch, 16) != 2 || length != 99 || output[0] != 0xa5)
        return 89;
    byte_scratch[1024] = UINT64_C(0xa5a5a5a5a5a5a5a5);
    length = 99;
    if (byteLabel(label_input, 1, output, sizeof output, &length,
                  byte_scratch, 1024) != 2 || length != 99 || output[0] != 0xa5 ||
        byte_scratch[1024] != UINT64_C(0xa5a5a5a5a5a5a5a5))
        return 90;
    const uint8_t bounds_expected[] = {255, 254, 253};
    length = 99;
    if (traceBounds(label_input, 1, output, sizeof output, &length,
                    byte_scratch, 16384) != 0 || length != sizeof bounds_expected ||
        memcmp(output, bounds_expected, sizeof bounds_expected) != 0)
        return 91;
    return 0;
}
