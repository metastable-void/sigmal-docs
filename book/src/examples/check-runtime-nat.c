// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

#define CHECK(condition) do { if (!(condition)) return __LINE__; } while (0)

static void fill(uint8_t *bytes, size_t length, uint8_t value) {
    for (size_t i = 0; i < length; ++i) bytes[i] = value;
}

static int equal(const uint8_t *left, const uint8_t *right, size_t length) {
    for (size_t i = 0; i < length; ++i) {
        if (left[i] != right[i]) return 0;
    }
    return 1;
}

typedef uint32_t (*nat_entry)(const uint8_t *, size_t, uint8_t *, size_t,
                              size_t *, uint8_t *, size_t);
extern uint32_t runtimeIdentity(const uint8_t *, size_t, uint8_t *, size_t,
                                size_t *, uint8_t *, size_t);
extern uint32_t runtimePred(const uint8_t *, size_t, uint8_t *, size_t,
                           size_t *, uint8_t *, size_t);
extern uint32_t runtimePredPlus1(const uint8_t *, size_t, uint8_t *, size_t,
                                size_t *, uint8_t *, size_t);
extern uint32_t runtimePredPlus2(const uint8_t *, size_t, uint8_t *, size_t,
                                size_t *, uint8_t *, size_t);
extern uint32_t runtimePredPlus256(const uint8_t *, size_t, uint8_t *, size_t,
                                  size_t *, uint8_t *, size_t);
extern uint32_t runtimeSquare(const uint8_t *, size_t, uint8_t *, size_t,
                             size_t *, uint8_t *, size_t);
extern uint32_t runtimeSquarePlus511(const uint8_t *, size_t, uint8_t *, size_t,
                                    size_t *, uint8_t *, size_t);
extern uint32_t runtimeSquareAffine(const uint8_t *, size_t, uint8_t *, size_t,
                                    size_t *, uint8_t *, size_t);
extern uint32_t runtimePlus1(const uint8_t *, size_t, uint8_t *, size_t,
                             size_t *, uint8_t *, size_t);
extern uint32_t runtimePlus256(const uint8_t *, size_t, uint8_t *, size_t,
                               size_t *, uint8_t *, size_t);
extern uint32_t runtimePlus257(const uint8_t *, size_t, uint8_t *, size_t,
                               size_t *, uint8_t *, size_t);
extern uint32_t runtimeDouble(const uint8_t *, size_t, uint8_t *, size_t,
                              size_t *, uint8_t *, size_t);
extern uint32_t runtimeTriple5(const uint8_t *, size_t, uint8_t *, size_t,
                               size_t *, uint8_t *, size_t);
extern uint32_t runtimeStride257(const uint8_t *, size_t, uint8_t *, size_t,
                                 size_t *, uint8_t *, size_t);
extern uint32_t runtimeWideScale(const uint8_t *, size_t, uint8_t *, size_t,
                                 size_t *, uint8_t *, size_t);
extern uint32_t runtimeTwice(const uint8_t *, size_t, uint8_t *, size_t,
                             size_t *, uint8_t *, size_t);
extern uint32_t runtimeFourfold(const uint8_t *, size_t, uint8_t *, size_t,
                                size_t *, uint8_t *, size_t);
extern uint32_t runtimeThreePlus1(const uint8_t *, size_t, uint8_t *, size_t,
                                  size_t *, uint8_t *, size_t);
extern uint32_t runtimeNinePlus20(const uint8_t *, size_t, uint8_t *, size_t,
                                  size_t *, uint8_t *, size_t);
extern uint32_t runtimeFourPlus2(const uint8_t *, size_t, uint8_t *, size_t,
                                 size_t *, uint8_t *, size_t);
extern uint32_t runtimePlusMax(const uint8_t *, size_t, uint8_t *, size_t,
                               size_t *, uint8_t *, size_t);
extern uint32_t runtimeConstant0(const uint8_t *, size_t, uint8_t *, size_t,
                                 size_t *, uint8_t *, size_t);
extern uint32_t runtimeConstant5(const uint8_t *, size_t, uint8_t *, size_t,
                                 size_t *, uint8_t *, size_t);
extern uint32_t runtimeUniform(const uint8_t *, size_t, uint8_t *, size_t,
                               size_t *, uint8_t *, size_t);
extern uint32_t runtimeChoice(const uint8_t *, size_t, uint8_t *, size_t,
                              size_t *, uint8_t *, size_t);
extern uint32_t runtimeChooseInput(const uint8_t *, size_t, uint8_t *, size_t,
                                   size_t *, uint8_t *, size_t);
extern uint32_t runtimeNestedChoice(const uint8_t *, size_t, uint8_t *, size_t,
                                    size_t *, uint8_t *, size_t);
extern uint32_t runtimeConstant64(const uint8_t *, size_t, uint8_t *, size_t,
                                  size_t *, uint8_t *, size_t);
extern uint32_t runtimeConstant300(const uint8_t *, size_t, uint8_t *, size_t,
                                   size_t *, uint8_t *, size_t);

static size_t encode(uint32_t number, uint8_t *bytes) {
    size_t length = 0;
    while (number) {
        bytes[length++] = (uint8_t)number;
        number >>= 8;
    }
    return length;
}

static int succeeds(nat_entry entry, const uint8_t *input, size_t input_len,
                    const uint8_t *expected, size_t expected_len) {
    uint8_t output[320], scratch[320];
    size_t length = 999;
    fill(output, sizeof output, 0xa5);
    fill(scratch, sizeof scratch, 0x5a);
    CHECK(entry(input, input_len, output, sizeof output, &length,
                scratch, sizeof scratch) == 0);
    CHECK(length == expected_len);
    CHECK(equal(output, expected, expected_len));
    CHECK(output[expected_len] == 0xa5);
    CHECK(scratch[expected_len] == 0x5a);
    return 0;
}

static int pred_succeeds(const uint8_t *input, size_t input_len,
                         const uint8_t *expected, size_t expected_len) {
    uint8_t output[320], scratch[320];
    size_t length = 999;
    fill(output, sizeof output, 0xa5);
    fill(scratch, sizeof scratch, 0x5a);
    CHECK(runtimePred(input, input_len, output, sizeof output, &length,
                      scratch, sizeof scratch) == 0);
    CHECK(length == expected_len);
    CHECK(equal(output, expected, expected_len));
    CHECK(output[expected_len] == 0xa5);
    CHECK(scratch[input_len] == 0x5a);
    return 0;
}

static int square_succeeds(nat_entry entry, const uint8_t *input,
                           size_t input_len, const uint8_t *expected,
                           size_t expected_len) {
    uint8_t output[604], scratch[604];
    size_t length = 999;
    size_t staged = 2 * input_len;
    if (staged < expected_len) staged = expected_len;
    CHECK(staged < sizeof scratch && expected_len < sizeof output);
    fill(output, sizeof output, 0xa5);
    fill(scratch, sizeof scratch, 0x5a);
    CHECK(entry(input, input_len, output, sizeof output, &length,
                scratch, sizeof scratch) == 0);
    CHECK(length == expected_len && equal(output, expected, expected_len));
    CHECK(output[expected_len] == 0xa5 && scratch[staged] == 0x5a);
    return 0;
}

int check_runtime_nat(void) {
    uint8_t one[] = {1}, two_fifty_six[] = {0, 1};
    CHECK(succeeds(runtimeIdentity, NULL, 0, NULL, 0) == 0);
    CHECK(pred_succeeds(NULL, 0, NULL, 0) == 0);
    CHECK(pred_succeeds(one, 1, NULL, 0) == 0);
    uint8_t two[] = {2}, ff_pred[] = {255}, two_fifty_seven[] = {1, 1};
    CHECK(pred_succeeds(two, 1, one, 1) == 0);
    CHECK(pred_succeeds(two_fifty_six, 2, ff_pred, 1) == 0);
    CHECK(pred_succeeds(two_fifty_seven, 2, two_fifty_six, 2) == 0);
    CHECK(succeeds(runtimePredPlus1, NULL, 0, one, 1) == 0);
    CHECK(succeeds(runtimePredPlus1, one, 1, one, 1) == 0);
    CHECK(succeeds(runtimePredPlus1, two_fifty_six, 2,
                   two_fifty_six, 2) == 0);
    CHECK(succeeds(runtimePredPlus2, NULL, 0, two, 1) == 0);
    CHECK(succeeds(runtimePredPlus2, ff_pred, 1,
                   two_fifty_six, 2) == 0);
    CHECK(succeeds(runtimePredPlus256, NULL, 0,
                   two_fifty_six, 2) == 0);
    CHECK(succeeds(runtimePredPlus256, one, 1,
                   two_fifty_six, 2) == 0);
    uint8_t five_ten[] = {254, 1};
    CHECK(succeeds(runtimePredPlus256, ff_pred, 1,
                   five_ten, 2) == 0);
    CHECK(succeeds(runtimeConstant0, NULL, 0, NULL, 0) == 0);
    uint8_t five[] = {5};
    CHECK(succeeds(runtimeConstant5, NULL, 0, five, 1) == 0);
    uint8_t seven[] = {7};
    CHECK(succeeds(runtimeUniform, NULL, 0, seven, 1) == 0);
    CHECK(square_succeeds(runtimeChoice, NULL, 0, one, 1) == 0);
    CHECK(square_succeeds(runtimeChoice, one, 1, NULL, 0) == 0);
    CHECK(square_succeeds(runtimeChoice, two_fifty_six, 2, ff_pred, 1) == 0);
    CHECK(square_succeeds(runtimeChooseInput, NULL, 0, one, 1) == 0);
    CHECK(square_succeeds(runtimeChooseInput, two_fifty_six, 2,
                          two_fifty_six, 2) == 0);
    uint8_t shifted[] = {1, 2, 3, 99}, choice_scratch[16], short_output[] = {99, 99};
    size_t choice_length = 88;
    CHECK(runtimeChooseInput(shifted, 3, shifted + 1, 3, &choice_length,
                             choice_scratch, sizeof choice_scratch) == 0);
    CHECK(choice_length == 3 && shifted[0] == 1 && shifted[1] == 1 &&
          shifted[2] == 2 && shifted[3] == 3);
    choice_length = 88;
    CHECK(runtimeChoice(two_fifty_six, 2, short_output, 0, &choice_length,
                        choice_scratch, 0) == 2);
    CHECK(choice_length == 88 && short_output[0] == 99 && short_output[1] == 99);
    CHECK(runtimeChoice(two_fifty_six, 2, short_output, 0, &choice_length,
                        choice_scratch, sizeof choice_scratch) == 3);
    CHECK(choice_length == 1 && short_output[0] == 99 && short_output[1] == 99);
    choice_length = 88;
    uint8_t invalid_choice[] = {1, 0};
    CHECK(runtimeChoice(invalid_choice, 2, short_output, 0, &choice_length,
                        choice_scratch, 0) == 1);
    for (uint8_t n = 0; n < 5; ++n) {
        uint8_t result[2] = {99, 99};
        size_t result_len = 88;
        const uint8_t expected[] = {0, 1, 0, 1, 2};
        CHECK(runtimeNestedChoice(&n, n != 0, result, sizeof result,
                                  &result_len, choice_scratch,
                                  sizeof choice_scratch) == 0);
        CHECK(result_len == (expected[n] != 0) &&
              (!result_len || result[0] == expected[n]));
    }
    CHECK(succeeds(runtimePlus1, NULL, 0, one, 1) == 0);
    CHECK(succeeds(runtimePlus256, NULL, 0, two_fifty_six, 2) == 0);
    uint8_t scale_output[8], scale_scratch[32];
    size_t scale_length = 777;
    fill(scale_output, sizeof scale_output, 0xa5);
    CHECK(runtimeWideScale(one, 1, scale_output, sizeof scale_output,
                           &scale_length, scale_scratch, 13) == 2);
    CHECK(scale_length == 777 && scale_output[0] == 0xa5);
    CHECK(runtimeWideScale(one, 1, scale_output, sizeof scale_output,
                           &scale_length, scale_scratch, 14) == 0);
    const uint8_t scaled[] = {1, 4, 6, 4, 1};
    CHECK(scale_length == sizeof scaled &&
          equal(scale_output, scaled, sizeof scaled) &&
          scale_output[sizeof scaled] == 0xa5);
    uint8_t carry = 255;
    const uint8_t scaled_carry[] = {255, 252, 253, 1, 3, 1};
    fill(scale_output, sizeof scale_output, 0xa5);
    CHECK(runtimeWideScale(&carry, 1, scale_output, sizeof scale_output,
                           &scale_length, scale_scratch,
                           sizeof scale_scratch) == 0);
    CHECK(scale_length == sizeof scaled_carry &&
          equal(scale_output, scaled_carry, sizeof scaled_carry) &&
          scale_output[sizeof scaled_carry] == 0xa5);
    CHECK(succeeds(runtimeIdentity, two_fifty_six, 2, two_fifty_six, 2) == 0);
    uint8_t ff[] = {255}, five_twelve[] = {0, 2};
    CHECK(succeeds(runtimePlus257, ff, 1, five_twelve, 2) == 0);
    uint8_t plus256_input[] = {0, 255}, plus256_result[] = {0, 0, 1};
    CHECK(succeeds(runtimePlus256, plus256_input, 2,
                   plus256_result, 3) == 0);
    for (uint32_t n = 0; n <= 1023; ++n) {
        uint8_t small[4], twice[4], triple[4], stride257[4], four[4], three1[4];
        uint8_t nine20[4], four2[4];
        size_t length = encode(n, small);
        CHECK(succeeds(runtimeDouble, small, length,
                       twice, encode(2 * n, twice)) == 0);
        CHECK(succeeds(runtimeTriple5, small, length,
                       triple, encode(3 * n + 5, triple)) == 0);
        CHECK(succeeds(runtimeStride257, small, length,
                       stride257, encode(257 * n, stride257)) == 0);
        CHECK(succeeds(runtimeTwice, small, length,
                       twice, encode(2 * n, twice)) == 0);
        CHECK(succeeds(runtimeFourfold, small, length,
                       four, encode(4 * n, four)) == 0);
        CHECK(succeeds(runtimeThreePlus1, small, length,
                       three1, encode(3 * n + 1, three1)) == 0);
        CHECK(succeeds(runtimeNinePlus20, small, length,
                       nine20, encode(9 * n + 20, nine20)) == 0);
        CHECK(succeeds(runtimeFourPlus2, small, length,
                       four2, encode(4 * n + 2, four2)) == 0);
        uint8_t square[4], square_plus511[4];
        CHECK(square_succeeds(runtimeSquare, small, length,
                              square, encode(n * n, square)) == 0);
        CHECK(square_succeeds(runtimeSquarePlus511, small, length,
                              square_plus511, encode(n * n + 511, square_plus511)) == 0);
        CHECK(square_succeeds(runtimeSquareAffine, small, length,
                              square, encode(n * n + n, square)) == 0);
    }
    uint8_t wide_double[301], wide_triple[301];
    fill(wide_double, sizeof wide_double, 0xff);
    wide_double[0] = 0xfe;
    wide_double[300] = 1;
    fill(wide_triple, sizeof wide_triple, 0);
    wide_triple[0] = 2;
    wide_triple[300] = 3;
    uint8_t wide_fourfold[301], wide_three_plus1[301];
    fill(wide_fourfold, sizeof wide_fourfold, 0xff);
    wide_fourfold[0] = 0xfc;
    wide_fourfold[300] = 3;
    fill(wide_three_plus1, sizeof wide_three_plus1, 0xff);
    wide_three_plus1[0] = 0xfe;
    wide_three_plus1[300] = 2;
    uint8_t wide_nine20[301], wide_four2[301], wide_plus_max[301];
    fill(wide_nine20, sizeof wide_nine20, 0);
    wide_nine20[0] = 11;
    wide_nine20[300] = 9;
    fill(wide_four2, sizeof wide_four2, 0xff);
    wide_four2[0] = 0xfe;
    wide_four2[300] = 3;
    fill(wide_plus_max, sizeof wide_plus_max, 0);
    wide_plus_max[0] = 0xfe;
    fill(wide_plus_max + 1, 7, 0xff);
    wide_plus_max[300] = 1;
    uint8_t wide_stride257[302];
    fill(wide_stride257, sizeof wide_stride257, 0xff);
    wide_stride257[1] = 0xfe;
    wide_stride257[300] = 0;
    wide_stride257[301] = 1;
    size_t empty_length = 999;
    CHECK(runtimeIdentity(NULL, 0, NULL, 0, &empty_length, NULL, 0) == 0);
    CHECK(empty_length == 0);

    uint8_t input[300], expected[301];
    fill(input, sizeof input, 0xff);
    fill(expected, sizeof expected, 0);
    expected[300] = 1;
    CHECK(succeeds(runtimePlus1, input, sizeof input, expected, sizeof expected) == 0);
    CHECK(succeeds(runtimeDouble, input, sizeof input,
                   wide_double, sizeof wide_double) == 0);
    CHECK(succeeds(runtimeTriple5, input, sizeof input,
                   wide_triple, sizeof wide_triple) == 0);
    CHECK(succeeds(runtimeStride257, input, sizeof input,
                   wide_stride257, sizeof wide_stride257) == 0);
    CHECK(succeeds(runtimeTwice, input, sizeof input,
                   wide_double, sizeof wide_double) == 0);
    CHECK(succeeds(runtimeFourfold, input, sizeof input,
                   wide_fourfold, sizeof wide_fourfold) == 0);
    CHECK(succeeds(runtimeThreePlus1, input, sizeof input,
                   wide_three_plus1, sizeof wide_three_plus1) == 0);
    CHECK(succeeds(runtimeNinePlus20, input, sizeof input,
                   wide_nine20, sizeof wide_nine20) == 0);
    CHECK(succeeds(runtimeFourPlus2, input, sizeof input,
                   wide_four2, sizeof wide_four2) == 0);
    CHECK(succeeds(runtimePlusMax, input, sizeof input,
                   wide_plus_max, sizeof wide_plus_max) == 0);
    CHECK(succeeds(runtimeConstant0, input, sizeof input, NULL, 0) == 0);
    CHECK(succeeds(runtimeConstant5, input, sizeof input, five, 1) == 0);
    CHECK(succeeds(runtimeUniform, input, sizeof input, seven, 1) == 0);
    uint8_t wide_pred[300];
    fill(wide_pred, sizeof wide_pred, 0xff);
    wide_pred[0] = 0xfe;
    CHECK(pred_succeeds(input, sizeof input, wide_pred, sizeof wide_pred) == 0);
    CHECK(succeeds(runtimePredPlus1, input, sizeof input,
                   input, sizeof input) == 0);
    CHECK(succeeds(runtimePredPlus2, input, sizeof input,
                   expected, sizeof expected) == 0);
    uint8_t power[17], power_pred[16];
    fill(power, sizeof power, 0);
    power[16] = 1;
    fill(power_pred, sizeof power_pred, 0xff);
    CHECK(pred_succeeds(power, sizeof power, power_pred, sizeof power_pred) == 0);
    CHECK(succeeds(runtimePredPlus1, power, sizeof power,
                   power, sizeof power) == 0);
    uint8_t eight_ff[8];
    fill(eight_ff, sizeof eight_ff, 0xff);
    CHECK(succeeds(runtimePlusMax, NULL, 0, eight_ff, sizeof eight_ff) == 0);
    CHECK(succeeds(runtimeConstant64, input, sizeof input,
                   eight_ff, sizeof eight_ff) == 0);
    uint8_t constant300[301];
    fill(constant300, sizeof constant300, 0);
    constant300[300] = 1;
    CHECK(succeeds(runtimeConstant300, input, sizeof input,
                   constant300, sizeof constant300) == 0);
    uint8_t wide_square[600];
    fill(wide_square, sizeof wide_square, 0);
    wide_square[0] = 1;
    wide_square[300] = 0xfe;
    fill(wide_square + 301, 299, 0xff);
    CHECK(square_succeeds(runtimeSquare, input, sizeof input,
                          wide_square, sizeof wide_square) == 0);
    wide_square[0] = 0;
    wide_square[1] = 2;
    CHECK(square_succeeds(runtimeSquarePlus511, input, sizeof input,
                          wide_square, sizeof wide_square) == 0);
    for (size_t i = 0; i < 300; ++i) wide_square[i] = 0;
    for (size_t i = 300; i < 600; ++i) wide_square[i] = 255;
    CHECK(square_succeeds(runtimeSquareAffine, input, sizeof input,
                          wide_square, sizeof wide_square) == 0);

    uint8_t output[302], scratch[302];
    size_t length = 777;
    fill(output, sizeof output, 0xa5);
    uint8_t invalid[] = {1, 0};
    CHECK(runtimeConstant0(invalid, sizeof invalid, NULL, 0, &length,
                           NULL, 0) == 1);
    CHECK(length == 777);
    CHECK(runtimeConstant5(invalid, sizeof invalid, output, 1, &length,
                           scratch, 1) == 1);
    CHECK(runtimeUniform(invalid, sizeof invalid, output, 1, &length,
                         scratch, 1) == 1);
    CHECK(runtimePred(invalid, sizeof invalid, output, 1, &length,
                      scratch, 1) == 1);
    CHECK(runtimePredPlus1(invalid, sizeof invalid, output, 1, &length,
                           scratch, 1) == 1);
    CHECK(runtimeSquare(invalid, sizeof invalid, output, 1, &length,
                        scratch, 1) == 1);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeSquare(one, 1, output, 1, &length, scratch, 1) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeSquare(one, 1, output, 0, &length, scratch, 2) == 3);
    CHECK(length == 1 && output[0] == 0xa5);
    CHECK(runtimeSquare(one, 1, output, 1, &length, scratch, 2) == 0);
    CHECK(length == 1 && output[0] == 1 && output[1] == 0xa5);
    length = 777;
    output[0] = 0xa5;
    CHECK(runtimeSquarePlus511(NULL, 0, output, 2, &length, scratch, 1) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeSquarePlus511(NULL, 0, output, 2, &length, scratch, 2) == 0);
    CHECK(length == 2 && output[0] == 255 && output[1] == 1);
    length = 777;
    output[0] = 0xa5;
    uint8_t ff_square[] = {255};
    CHECK(runtimeSquarePlus511(ff_square, 1, output, 3,
                               &length, scratch, 2) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    uint8_t square_overlap[] = {255, 0xa5, 0xa5, 0xa5};
    CHECK(runtimeSquarePlus511(square_overlap, 1, square_overlap, 3,
                               &length, scratch, 3) == 0);
    CHECK(length == 3 && square_overlap[0] == 0 &&
          square_overlap[1] == 0 && square_overlap[2] == 1 &&
          square_overlap[3] == 0xa5);
    length = 777;
    fill(output, sizeof output, 0xa5);
    CHECK(runtimeSquareAffine(invalid, sizeof invalid, output, 2,
                              &length, scratch, 2) == 1);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeSquareAffine(ff_pred, 1, output, 2,
                              &length, scratch, 1) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeSquareAffine(ff_pred, 1, output, 1,
                              &length, scratch, 2) == 3);
    CHECK(length == 2 && output[0] == 0xa5);
    uint8_t affine_overlap[] = {255, 0xa5, 0xa5};
    CHECK(runtimeSquareAffine(affine_overlap, 1, affine_overlap, 2,
                              &length, scratch, 2) == 0);
    CHECK(length == 2 && affine_overlap[0] == 0 &&
          affine_overlap[1] == 255 && affine_overlap[2] == 0xa5);
    length = 777;
    fill(output, sizeof output, 0xa5);
    CHECK(runtimePred(two_fifty_six, 2, output, 1, &length,
                      scratch, 1) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimePred(two_fifty_six, 2, output, 0, &length,
                      scratch, 2) == 3);
    CHECK(length == 1 && output[0] == 0xa5);
    CHECK(runtimePred(two_fifty_six, 2, output, 1, &length,
                      scratch, 2) == 0);
    CHECK(length == 1 && output[0] == 255 && output[1] == 0xa5);
    output[0] = 0xa5;
    length = 777;
    CHECK(runtimePred(one, 1, output, 0, &length, scratch, 0) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    uint8_t inplace[] = {0, 1};
    CHECK(runtimePred(inplace, 2, inplace, 2, &length, scratch, 2) == 0);
    CHECK(length == 1 && inplace[0] == 255);
    length = 777; output[0] = 0xa5;
    CHECK(runtimePredPlus1(NULL, 0, output, 1, &length,
                           NULL, 0) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimePredPlus1(NULL, 0, output, 0, &length,
                           scratch, 1) == 3);
    CHECK(length == 1 && output[0] == 0xa5);
    length = 777;
    CHECK(runtimePredPlus2(ff_pred, 1, output, 2, &length,
                           scratch, 1) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimePredPlus2(ff_pred, 1, output, 1, &length,
                           scratch, 2) == 3);
    CHECK(length == 2 && output[0] == 0xa5);
    CHECK(runtimePredPlus2(ff_pred, 1, output, 2, &length,
                           scratch, 2) == 0);
    CHECK(length == 2 && equal(output, two_fifty_six, 2));
    uint8_t shared_power[17];
    for (size_t i = 0; i < sizeof shared_power; ++i) shared_power[i] = power[i];
    CHECK(runtimePredPlus1(shared_power, sizeof shared_power, shared_power,
                           sizeof shared_power, &length, scratch, sizeof scratch) == 0);
    CHECK(length == sizeof shared_power && equal(shared_power, power, sizeof power));
    uint8_t inplace_growth[3] = {255, 0xa5, 0xa5};
    CHECK(runtimePredPlus2(inplace_growth, 1, inplace_growth, 2, &length,
                           scratch, 2) == 0);
    CHECK(length == 2 && equal(inplace_growth, two_fifty_six, 2));
    CHECK(inplace_growth[2] == 0xa5);
    fill(output, sizeof output, 0xa5);
    length = 777;
    CHECK(runtimeConstant5(input, sizeof input, output, 1, &length,
                           scratch, 0) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeConstant5(input, sizeof input, output, 0, &length,
                           scratch, 1) == 3);
    CHECK(length == 1 && output[0] == 0xa5);
    CHECK(runtimeConstant5(input, sizeof input, output, 1, &length,
                           scratch, 1) == 0);
    CHECK(length == 1 && output[0] == 5 && output[1] == 0xa5);
    CHECK(runtimeConstant0(input, sizeof input, NULL, 0, &length,
                           NULL, 0) == 0);
    CHECK(length == 0);
    length = 777;
    output[0] = 0xa5;
    CHECK(runtimeConstant64(input, sizeof input, output, 8, &length,
                            scratch, 7) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeConstant64(input, sizeof input, output, 7, &length,
                            scratch, 8) == 3);
    CHECK(length == 8 && output[0] == 0xa5);
    CHECK(runtimeConstant64(input, sizeof input, output, 8, &length,
                            scratch, 8) == 0);
    CHECK(length == 8 && equal(output, eight_ff, 8) && output[8] == 0xa5);
    fill(output, sizeof output, 0xa5);
    length = 777;
    CHECK(runtimeConstant300(input, sizeof input, output, 301, &length,
                             scratch, 300) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimeConstant300(input, sizeof input, output, 300, &length,
                             scratch, 301) == 3);
    CHECK(length == 301 && output[0] == 0xa5);
    CHECK(runtimeConstant300(input, sizeof input, output, 301, &length,
                             scratch, 301) == 0);
    CHECK(length == 301 && equal(output, constant300, 301) && output[301] == 0xa5);
    length = 777;
    output[0] = 0xa5;
    CHECK(runtimePlus1(invalid, sizeof invalid, output, 0, &length,
                       scratch, 0) == 1);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimePlus1(input, sizeof input, output, sizeof output, &length,
                       scratch, 300) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimePlus1(input, sizeof input, output, 0, &length,
                       scratch, 300) == 2);
    CHECK(length == 777 && output[0] == 0xa5);
    CHECK(runtimePlus1(input, sizeof input, output, 300, &length,
                       scratch, sizeof scratch) == 3);
    CHECK(length == 301 && output[0] == 0xa5);
    CHECK(runtimePlus1(input, sizeof input, output, sizeof output, &length,
                       scratch, 301) == 0);
    CHECK(length == 301 && equal(output, expected, 301));
    fill(output, sizeof output, 0xa5);

    uint8_t overlap[8] = {255, 255, 5, 7};
    length = 777;
    CHECK(runtimePlus1(overlap, 4, overlap + 1, 4, &length,
                       scratch, sizeof scratch) == 0);
    CHECK(length == 4);
    CHECK(overlap[0] == 255 && overlap[1] == 0 && overlap[2] == 0 &&
          overlap[3] == 6 && overlap[4] == 7);

    uint8_t zero[] = {0};
    length = 777;
    CHECK(runtimeIdentity(zero, 1, output, sizeof output, &length,
                          scratch, sizeof scratch) == 1);
    CHECK(length == 777);
    return 0;
}

int main(void) { return check_runtime_nat(); }
