// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#include <stddef.h>
#include <stdint.h>

#ifdef TEST_WIN64_ABI
#define VARIANT_ABI __attribute__((ms_abi))
#else
#define VARIANT_ABI
#endif

extern uint32_t VARIANT_ABI variantScore(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI evalExpr(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI foldList(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI all42(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, _Bool *out);
extern uint32_t VARIANT_ABI rightPath(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI choosePath(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI chooseBool(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, _Bool *out);
extern uint32_t VARIANT_ABI searchTree(
    const uint64_t *nodes, size_t word_count, uint32_t key,
    uint64_t *scratch, size_t scratch_cap, _Bool *out);
extern uint32_t VARIANT_ABI keyedFold(
    const uint64_t *nodes, size_t word_count, uint32_t key,
    uint64_t *scratch, size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI mapExpr(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI bumpNat(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI chooseResult(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI rewriteTree(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI rewriteTreePermuted(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI rewriteScalar(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI selectedAnswer(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI selectedResult(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI toChain(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI isZero(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *output, size_t output_cap,
    size_t *output_len);
extern uint32_t VARIANT_ABI wideSum(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint64_t *out);
extern uint32_t VARIANT_ABI boolFold(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, _Bool *out);

int main(void) {
    uint64_t scratch[4] = {0};
    uint32_t out = 99;
    const uint64_t list[] = {0, 1, 3, 0, 1, 2, 1, 1, 1, 2};
    if (foldList(list, 10, scratch, 4, &out) != 0 || out != 7123)
        return 85;
    out = 99;
    if (foldList(list, 10, scratch, 3, &out) != 2 || out != 99)
        return 86;
    const uint64_t empty_list[] = {0};
    if (foldList(empty_list, 1, scratch, 1, &out) != 0 || out != 7)
        return 87;
    const uint64_t unused_node[] = {0, 1, 3, 0, 1, 9, 1, 1, 1, 1};
    if (foldList(unused_node, 10, scratch, 4, &out) != 0 || out != 713)
        return 88;
    out = 99;
    const uint64_t invalid_unused[] = {0, 1, UINT64_C(0x100000000), 0, 1, 1, 0};
    if (foldList(invalid_unused, 7, scratch, 3, &out) != 1 || out != 99)
        return 89;
    if (foldList(0, 0, scratch, 4, &out) != 1 || out != 99)
        return 90;
    struct { unsigned char before; _Bool value; unsigned char after; } fold_flag = {0xa5, 0, 0x5a};
    const uint64_t is42[] = {0, 1, 2, 0};
    if (all42(is42, 4, scratch, 2, &fold_flag.value) != 0 || !fold_flag.value ||
        fold_flag.before != 0xa5 || fold_flag.after != 0x5a)
        return 91;
    const uint64_t is43[] = {0, 1, 3, 0};
    if (all42(is43, 4, scratch, 2, &fold_flag.value) != 0 || fold_flag.value ||
        fold_flag.before != 0xa5 || fold_flag.after != 0x5a)
        return 92;
    const uint64_t right_tree[] = {0, 1, 0, 2, 1, 0, 5, 1};
    if (rightPath(right_tree, 8, scratch, 3, &out) != 0 || out != 77)
        return 93;
    const uint64_t choose_right[] = {0, 1, 0, 2, 1, 0, 1, 1};
    const uint64_t choose_left[] = {0, 1, 0, 2, 1, 0, 1, 0};
    if (choosePath(choose_right, 8, scratch, 3, &out) != 0 || out != 22)
        return 94;
    if (choosePath(choose_left, 8, scratch, 3, &out) != 0 || out != 111)
        return 95;
    const uint64_t two_forks[] = {0, 1, 0, 2, 1, 0, 1, 1, 1, 0, 2, 1};
    if (choosePath(two_forks, 12, scratch, 4, &out) != 0 || out != 77)
        return 100;
    out = 99;
    if (choosePath(choose_right, 8, scratch, 2, &out) != 2 || out != 99)
        return 96;
    const uint64_t bad_unused_branch[] = {0, UINT64_C(0x100000000), 0, 2, 0, 3, 1, 1, 2, 1};
    if (choosePath(bad_unused_branch, 10, scratch, 4, &out) != 1 || out != 99)
        return 97;
    const uint64_t bad_other_child[] = {0, 1, 0, 2, 1, 7, 1, 1};
    if (choosePath(bad_other_child, 8, scratch, 3, &out) != 1 || out != 99)
        return 101;
    const uint64_t bool_right[] = {0, 0, 0, 1, 1, 0, 1, 1};
    const uint64_t bool_left[] = {0, 0, 0, 1, 1, 0, 1, 0};
    if (chooseBool(bool_right, 8, scratch, 3, &fold_flag.value) != 0 || !fold_flag.value ||
        fold_flag.before != 0xa5 || fold_flag.after != 0x5a)
        return 98;
    if (chooseBool(bool_left, 8, scratch, 3, &fold_flag.value) != 0 || fold_flag.value ||
        fold_flag.before != 0xa5 || fold_flag.after != 0x5a)
        return 99;
    const uint64_t search_tree[] = {0, 5, 0, 9, 1, 0, 7, 1};
    if (searchTree(search_tree, 8, 5, scratch, 3, &fold_flag.value) != 0 || !fold_flag.value)
        return 102;
    if (searchTree(search_tree, 8, 9, scratch, 3, &fold_flag.value) != 0 || !fold_flag.value)
        return 103;
    if (searchTree(search_tree, 8, 7, scratch, 3, &fold_flag.value) != 0 || fold_flag.value)
        return 104;
    fold_flag.value = 1;
    if (searchTree(search_tree, 8, 5, scratch, 2, &fold_flag.value) != 2 || !fold_flag.value)
        return 105;
    const uint64_t invalid_search_child[] = {0, 5, 0, 9, 1, 0, 7, 9};
    if (searchTree(invalid_search_child, 8, 5, scratch, 3, &fold_flag.value) != 1 ||
        !fold_flag.value || fold_flag.before != 0xa5 || fold_flag.after != 0x5a)
        return 106;
    uint32_t keyed_result = 0;
    if (keyedFold(search_tree, 8, 100, scratch, 3, &keyed_result) != 0 || keyed_result != 321)
        return 107;
    if (keyedFold(search_tree, 8, 1, scratch, 3, &keyed_result) != 0 || keyed_result != 24)
        return 108;
    const uint64_t high_tree[] = {0, UINT32_C(0x7fffffff), 0, UINT32_C(0x80000001),
                                  1, 0, UINT32_C(0x80000000), 1};
    if (searchTree(high_tree, 8, UINT32_C(0x7fffffff), scratch, 3, &fold_flag.value) != 0 ||
        !fold_flag.value)
        return 109;
    const uint64_t blue[] = {2, 41, 1};
    const uint64_t float_bits[] = {3, UINT64_C(0x7fc01234)};
    const uint64_t tree[] = {0, 50, 0, 8, 1, 0, 1};
    const uint64_t picked[] = {0, 5, 0, 9, 2, 1, 0, 37, 1};
    const uint64_t bad_child[] = {0, 50, 1, 1, 0};
    const uint64_t wide_tree[] = {0, UINT64_C(0x100000000), 0, 7, 1, 0, 1};
    uint64_t wide_out = 99;
    if (wideSum(wide_tree, 7, scratch, 3, &wide_out) != 0 ||
        wide_out != UINT64_C(0x100000007) ||
        scratch[2] != UINT64_C(0x100000007))
        return 80;
    wide_out = 99;
    if (wideSum(wide_tree, 7, scratch, 2, &wide_out) != 2 || wide_out != 99)
        return 81;
    struct { unsigned char before; _Bool value; unsigned char after; } flag = {0xa5, 0, 0x5a};
    const uint64_t scalar_zero[] = {0, 0};
    const uint64_t scalar_nonzero[] = {0, 7};
    const uint64_t scalar_true[] = {1, 1};
    const uint64_t scalar_false[] = {1, 0};
    const uint64_t scalar_wrap_zero[] = {0, 0, 2, 0};
    const uint64_t scalar_wrap_nonzero[] = {0, 7, 2, 0};
    const uint64_t scalar_wrap_twice[] = {0, 0, 2, 0, 2, 1};
    const uint64_t scalar_nonadjacent[] = {0, 0, 0, 7, 2, 0};
    _Static_assert(sizeof(_Bool) == 1, "the variant Bool ABI uses one byte");
    const uint64_t *scalar_cases[] = {
        scalar_zero, scalar_nonzero, scalar_true, scalar_false,
        scalar_wrap_zero, scalar_wrap_nonzero, scalar_wrap_twice, scalar_nonadjacent,
    };
    const size_t scalar_lengths[] = {2, 2, 2, 2, 4, 4, 6, 6};
    const size_t scalar_roots[] = {0, 0, 0, 0, 1, 1, 2, 2};
    const int scalar_expected[] = {1, 0, 1, 0, 0, 1, 1, 0};
    for (size_t i = 0; i < sizeof scalar_cases / sizeof scalar_cases[0]; ++i) {
        for (size_t j = 0; j < 4; ++j) scratch[j] = UINT64_MAX;
        flag.value = !scalar_expected[i];
        if (boolFold(scalar_cases[i], scalar_lengths[i], scratch, 4, &flag.value) != 0 ||
            *(const unsigned char *)&flag.value != scalar_expected[i] ||
            scratch[scalar_roots[i]] != (uint64_t)scalar_expected[i] ||
            flag.before != 0xa5 || flag.after != 0x5a)
            return 82;
    }
    const uint64_t scalar_bad_tag[] = {3, 0};
    const uint64_t scalar_bad_flag[] = {1, 2};
    const uint64_t scalar_bad_word[] = {0, UINT64_C(0x100000000)};
    const uint64_t scalar_bad_child[] = {0, 0, 2, 1};
    const uint64_t scalar_bad_wide_child[] = {0, 0, 2, UINT64_C(0x100000000)};
    const uint64_t scalar_truncated[] = {0, 0, 2};
    const uint64_t *scalar_invalid[] = {
        scalar_bad_flag, scalar_bad_word, scalar_bad_child,
        scalar_bad_wide_child, scalar_truncated, scalar_bad_tag, NULL,
    };
    const size_t scalar_invalid_lengths[] = {2, 2, 4, 4, 3, 2, 0};
    flag.value = 1;
    for (size_t i = 0; i < sizeof scalar_invalid / sizeof scalar_invalid[0]; ++i)
        if (boolFold(scalar_invalid[i], scalar_invalid_lengths[i], scratch, 4, &flag.value) != 1 ||
            *(const unsigned char *)&flag.value != 1 || flag.before != 0xa5 || flag.after != 0x5a)
            return 83;
    if (boolFold(scalar_wrap_zero, 4, scratch, 1, &flag.value) != 2 ||
        *(const unsigned char *)&flag.value != 1 ||
        flag.before != 0xa5 || flag.after != 0x5a)
        return 84;

    if (variantScore(blue, 3, scratch, 3, &out) != 0 || out != 42)
        return 1;
    if (variantScore(float_bits, 2, scratch, 3, &out) != 0 ||
        out != UINT32_C(0x7fc01234))
        return 2;
    if (evalExpr(tree, 7, scratch, 3, &out) != 0 || out != 42 ||
        scratch[0] != 50 || scratch[1] != 8 || scratch[2] != 42)
        return 3;
    if (evalExpr(picked, 9, scratch, 3, &out) != 0 || out != 42)
        return 6;
    out = 99;
    if (evalExpr(bad_child, 5, scratch, 3, &out) != 1 || out != 99)
        return 4;
    if (evalExpr(tree, 7, scratch, 2, &out) != 2 || out != 99)
        return 5;
    uint64_t map_scratch[6] = {0};
    uint64_t mapped[12] = {0};
    size_t mapped_len = 99;
    if (mapExpr(tree, 7, map_scratch, 6, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 7 || mapped[0] != 0 || mapped[1] != 51 ||
        mapped[2] != 0 || mapped[3] != 9 || mapped[4] != 1 ||
        mapped[5] != 0 || mapped[6] != 1 ||
        evalExpr(mapped, mapped_len, scratch, 3, &out) != 0 || out != 42)
        return 7;
    const uint64_t wrapped_leaf[] = {0, 7, 1, 0};
    const uint64_t expected_chain[] = {1, 0, 7, 0, 0, 9, 0, 0, 7, 2};
    mapped_len = 99;
    if (toChain(wrapped_leaf, 4, map_scratch, 4, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 10)
        return 40;
    for (size_t i = 0; i < mapped_len; ++i)
        if (mapped[i] != expected_chain[i]) return 41;
    mapped_len = 99;
    if (toChain(wrapped_leaf, 4, map_scratch, 4, mapped, 9, &mapped_len) != 3 ||
        mapped_len != 99)
        return 42;
    if (toChain(wrapped_leaf, 4, map_scratch, 2, mapped, 12, &mapped_len) != 2 ||
        mapped_len != 99)
        return 43;
    const uint64_t bad_wrapped_leaf[] = {0, 7, 1, 1};
    if (toChain(bad_wrapped_leaf, 4, map_scratch, 4, mapped, 12, &mapped_len) != 1 ||
        mapped_len != 99)
        return 44;
    const uint64_t zero_leaf[] = {0, 0};
    const uint64_t nonzero_leaf[] = {0, 7};
    const uint64_t true_flag[] = {1, 1};
    const uint64_t false_flag[] = {1, 0};
    const uint64_t bad_flag[] = {1, 2};
    const uint64_t wrapped_zero[] = {0, 0, 2, 0};
    const uint64_t wrapped_nonzero[] = {0, 7, 2, 0};
    const uint64_t wide_leaf[] = {0, UINT64_C(0x100000000)};
    mapped_len = 99;
    if (isZero(zero_leaf, 2, map_scratch, 2, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 1 || mapped[0] != 0)
        return 45;
    if (isZero(nonzero_leaf, 2, map_scratch, 2, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 1 || mapped[0] != 1)
        return 46;
    if (isZero(true_flag, 2, map_scratch, 2, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 1 || mapped[0] != 0)
        return 47;
    if (isZero(false_flag, 2, map_scratch, 2, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 1 || mapped[0] != 1)
        return 52;
    if (isZero(wrapped_zero, 4, map_scratch, 4, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 2 || mapped[0] != 0 || mapped[1] != 1)
        return 48;
    if (isZero(wrapped_nonzero, 4, map_scratch, 4, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 2 || mapped[0] != 1 || mapped[1] != 0)
        return 53;
    mapped_len = 99;
    if (isZero(bad_flag, 2, map_scratch, 2, mapped, 12, &mapped_len) != 1 ||
        mapped_len != 99)
        return 49;
    if (isZero(wide_leaf, 2, map_scratch, 2, mapped, 12, &mapped_len) != 1 ||
        mapped_len != 99)
        return 54;
    if (isZero(zero_leaf, 2, map_scratch, 2, mapped, 0, &mapped_len) != 3 ||
        mapped_len != 99)
        return 50;
    if (isZero(zero_leaf, 2, map_scratch, 1, mapped, 12, &mapped_len) != 2 ||
        mapped_len != 99)
        return 51;
    const uint64_t earlier[] = {0, 5, 0, 9, 2, 0, 1, 37, 0};
    if (mapExpr(earlier, 9, map_scratch, 6, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 2 || mapped[0] != 0 || mapped[1] != 6 ||
        evalExpr(mapped, mapped_len, scratch, 3, &out) != 0 || out != 6)
        return 8;
    const uint64_t nested[] = {0, 5, 0, 9, 2, 1, 0, 37, 1};
    for (size_t cap = 0; cap < 9; ++cap) {
        mapped[cap] = UINT64_C(0x5a5aa5a55a5aa5a5);
        mapped_len = 99;
        if (mapExpr(nested, 9, map_scratch, 6, mapped, cap, &mapped_len) != 3 ||
            mapped_len != 99 || mapped[cap] != UINT64_C(0x5a5aa5a55a5aa5a5))
            return 13;
    }
    if (mapExpr(nested, 9, map_scratch, 6, mapped, 12, &mapped_len) != 0 ||
        mapped_len != 9 || mapped[4] != 0 || mapped[5] != 37 ||
        mapped[6] != 1 || mapped[7] != 0 || mapped[8] != 2 ||
        evalExpr(mapped, mapped_len, scratch, 4, &out) != 0 ||
        out != UINT32_MAX - 30)
        return 9;
    mapped_len = 99;
    if (mapExpr(bad_child, 5, map_scratch, 6, mapped, 12, &mapped_len) != 1 ||
        mapped_len != 99)
        return 10;
    if (mapExpr(tree, 7, map_scratch, 2, mapped, 12, &mapped_len) != 2 ||
        mapped_len != 99)
        return 11;
    if (mapExpr(tree, 7, map_scratch, 6, mapped, 1, &mapped_len) != 3 ||
        mapped_len != 99)
        return 12;
    const uint64_t late_bad_tag[] = {0, 5, 99};
    if (mapExpr(late_bad_tag, 3, map_scratch, 6, mapped, 1, &mapped_len) != 3 ||
        mapped_len != 99)
        return 16;
    const uint64_t two[] = {0, 1, 0, 1, 1};
    const uint64_t three[] = {0, 1, 0, 1, 1, 1, 2};
    uint64_t nat_output[8] = {0};
    size_t nat_len = 99;
    if (bumpNat(two, 5, map_scratch, 6, nat_output, 8, &nat_len) != 0 ||
        nat_len != 7)
        return 14;
    for (size_t i = 0; i < nat_len; ++i)
        if (nat_output[i] != three[i]) return 15;
    const uint64_t choose_true[] = {0, 1, 42};
    const uint64_t choose_false[] = {0, 0, 42};
    for (uint64_t flag = 0; flag < 2; ++flag) {
        const uint64_t *input = flag ? choose_true : choose_false;
        const size_t expected_len = flag ? 2 : 4;
        mapped_len = 99;
        if (chooseResult(input, 3, map_scratch, 2, mapped, expected_len, &mapped_len) != 0 ||
            mapped_len != expected_len || mapped[0] != 1 || mapped[1] != (flag ? 42 : 7) ||
            (!flag && (mapped[2] != 2 || mapped[3] != 0)))
            return 17;
        mapped_len = 99;
        if (chooseResult(input, 3, map_scratch, 2, mapped, expected_len - 1, &mapped_len) != 3 ||
            mapped_len != 99)
            return 18;
        const uint64_t nested_choice[] = {0, flag, 42, 2, 0};
        mapped_len = 99;
        if (chooseResult(nested_choice, 5, map_scratch, 4, mapped, expected_len + 2, &mapped_len) != 0 ||
            mapped_len != expected_len + 2 || mapped[expected_len] != 2 ||
            mapped[expected_len + 1] != (flag ? 0 : 1))
            return 19;
    }
    uint64_t tree_scratch[130] = {0};
    uint64_t tree_output[260] = {0};
    size_t tree_len = 99;
    const uint64_t wrapped[] = {0, 5, 1, 0};
    tree_len = 99;
    if (rewriteScalar(wrapped, 4, tree_scratch, 4, tree_output, 16, &tree_len) != 0 ||
        tree_len != 6 || tree_output[2] != 0 || tree_output[3] != 6 ||
        tree_output[4] != 1 || tree_output[5] != 1)
        return 30;
    const uint64_t nested_scalar[] = {0, 5, 1, 0, 1, 1};
    tree_len = 99;
    if (rewriteScalar(nested_scalar, 6, tree_scratch, 6, tree_output, 16, &tree_len) != 0 ||
        tree_len != 10 || tree_output[6] != 0 || tree_output[7] != 11 ||
        tree_output[8] != 1 || tree_output[9] != 3)
        return 31;
    for (uint64_t flag = 0; flag < 2; ++flag) {
        const uint64_t selected[] = {0, 3, 0, 7, 1, flag, 0, 1};
        tree_len = 99;
        if (selectedAnswer(selected, 8, tree_scratch, 6, tree_output, 6, &tree_len) != 0 ||
            tree_len != 6 || tree_output[4] != 0 || tree_output[5] != (flag ? 3 : 7))
            return 32;
        const uint64_t result_input[] = {0, 1, 0, 2, 2, flag, 0, 1};
        tree_len = 99;
        if (selectedResult(result_input, 8, tree_scratch, 6, tree_output, 8, &tree_len) != 0 ||
            tree_len != (flag ? 2 : 4) ||
            tree_output[tree_len - 2] != 0 || tree_output[tree_len - 1] != (flag ? 1 : 2))
            return 33;
    }
    const uint64_t chosen_wrap[] = {0, 5, 1, 0, 0, 7, 2, 1, 1, 2};
    tree_len = 99;
    if (selectedResult(chosen_wrap, 10, tree_scratch, 8, tree_output, 10, &tree_len) != 0 ||
        tree_len != 10 || tree_output[6] != 2 || tree_output[7] != 1 ||
        tree_output[8] != 1 || tree_output[9] != 0)
        return 34;
    const uint64_t chosen_again[] = {0, 5, 1, 0, 0, 7, 2, 1, 1, 2, 2, 1, 3, 0};
    tree_len = 99;
    if (selectedResult(chosen_again, 14, tree_scratch, 10, tree_output, 12, &tree_len) != 0 ||
        tree_len != 12 || tree_output[10] != 1 || tree_output[11] != 3)
        return 35;
    if (rewriteTree(wrapped, 4, tree_scratch, 4, tree_output, 4, &tree_len) != 0 ||
        tree_len != 4 || tree_output[0] != 0 || tree_output[1] != 5 ||
        tree_output[2] != 1 || tree_output[3] != 0)
        return 20;
    const uint64_t grandchild[] = {0, 5, 1, 0, 1, 1};
    if (rewriteTree(grandchild, 6, tree_scratch, 6, tree_output, 4, &tree_len) != 0 ||
        tree_len != 2 || tree_output[0] != 0 || tree_output[1] != 5)
        return 21;
    tree_len = 99;
    if (rewriteTree(grandchild, 6, tree_scratch, 6, tree_output, 3, &tree_len) != 3 ||
        tree_len != 99)
        return 22;
    const uint64_t duplicate[] = {0, 1, 0, 2, 2, 0, 1, 1, 2};
    const uint64_t expected_duplicate[] = {0, 1, 0, 2, 0, 1, 2, 2, 1, 2, 2, 2};
    tree_len = 99;
    if (rewriteTree(duplicate, 9, tree_scratch, 8, tree_output, 12, &tree_len) != 0 ||
        tree_len != 12)
        return 23;
    for (size_t i = 0; i < tree_len; ++i)
        if (tree_output[i] != expected_duplicate[i]) return 24;
    uint64_t replay_input[12];
    for (size_t i = 0; i < 12; ++i) replay_input[i] = tree_output[i];
    tree_len = 99;
    if (rewriteTree(replay_input, 12, tree_scratch, 10,
                    tree_output, 260, &tree_len) != 0 ||
        tree_len < 3 || tree_output[tree_len - 3] != 2)
        return 29;
    tree_len = 99;
    if (rewriteTree(duplicate, 9, tree_scratch, 8, tree_output, 11, &tree_len) != 3 ||
        tree_len != 99)
        return 25;
    const uint64_t permuted_duplicate[] = {1, 1, 1, 2, 0, 0, 1, 2, 2};
    const uint64_t expected_permuted[] = {1, 1, 1, 2, 1, 1, 0, 2, 1, 0, 2, 2};
    tree_len = 99;
    if (rewriteTreePermuted(permuted_duplicate, 9, tree_scratch, 8,
                            tree_output, 12, &tree_len) != 0 || tree_len != 12)
        return 27;
    for (size_t i = 0; i < tree_len; ++i)
        if (tree_output[i] != expected_permuted[i]) return 28;
    uint64_t chain[130] = {0, 5};
    for (size_t i = 0; i < 64; ++i) {
        chain[2 + 2 * i] = 1;
        chain[3 + 2 * i] = i;
    }
    tree_len = 99;
    if (rewriteTree(chain, 130, tree_scratch, 130, tree_output, 66, &tree_len) != 0 ||
        tree_len != 2 || tree_output[0] != 0 || tree_output[1] != 5)
        return 26;
    return 0;
}
