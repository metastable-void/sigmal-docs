// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int dependentWindow(const uint8_t *, size_t, uint32_t, uint8_t *,
                           size_t, size_t *, uint64_t *, size_t);
extern int dependentRecursiveWindow(const uint8_t *, size_t, uint32_t, uint8_t *,
                                    size_t, size_t *, uint64_t *, size_t);
extern int dependentListWindow(const uint8_t *, size_t, uint32_t, uint8_t *,
                               size_t, size_t *, uint64_t *, size_t);
extern int dependentSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                                size_t, size_t *, uint64_t *, size_t);

static uint64_t scratch[4194305];
static uint8_t window_proof[65536];
static uint8_t whole_proof[65536];
static const uint8_t prefix[] =
    "\0\1nNat=.n;id=\\ (A:$ {0}) (x:A)->A=x;";
static const uint8_t recursive_prefix[] = "\0\1nNat=.n;";
static const uint8_t list_prefix[] = "\1\1n\1lNat=.n;List=.l;";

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

static int same_recursive_proof(const char *definition) {
    size_t size = strlen(definition);
    uint8_t whole[256];
    if (sizeof(recursive_prefix) - 1 + size > sizeof(whole))
        return 1;
    memcpy(whole, recursive_prefix, sizeof(recursive_prefix) - 1);
    memcpy(whole + sizeof(recursive_prefix) - 1, definition, size);
    scratch[4194304] = UINT64_C(0x9aa73ef715c204db);
    size_t whole_size = 0;
    int whole_status = dependentSourceCheck(
        whole, sizeof(recursive_prefix) - 1 + size, 8192, whole_proof,
        sizeof(whole_proof), &whole_size, scratch, 4194304);
    if (whole_status != 0)
        return whole_status == 4 && whole_size == 1 ? 20 + whole_proof[0] : 3;
    size_t window_size = 0;
    int status = dependentRecursiveWindow((const uint8_t *)definition, size,
                                          8192, window_proof,
                                          sizeof(window_proof), &window_size,
                                          scratch, 4194304);
    if (status != 0)
        return status == 4 && window_size == 1 ? 10 + window_proof[0] : 2;
    if (scratch[4194304] != UINT64_C(0x9aa73ef715c204db))
        return 5;
    return whole_size == window_size &&
           memcmp(window_proof, whole_proof, whole_size) == 0 ? 0 : 4;
}

static int recursive_error(const char *definition) {
    uint8_t answer[8];
    size_t answer_size = 0;
    int status = dependentRecursiveWindow((const uint8_t *)definition,
                                          strlen(definition), 8192, answer,
                                          sizeof(answer), &answer_size, scratch,
                                          4194304);
    return status == 4 && answer_size == 1 ? answer[0] : 200;
}

static int whole_recursive_error(const char *definition) {
    size_t size = strlen(definition);
    uint8_t whole[256];
    if (sizeof(recursive_prefix) - 1 + size > sizeof(whole))
        return 200;
    memcpy(whole, recursive_prefix, sizeof(recursive_prefix) - 1);
    memcpy(whole + sizeof(recursive_prefix) - 1, definition, size);
    size_t answer_size = 0;
    int status = dependentSourceCheck(whole,
                                      sizeof(recursive_prefix) - 1 + size,
                                      8192, whole_proof, sizeof(whole_proof),
                                      &answer_size, scratch, 4194304);
    return status == 4 && answer_size == 1 ? whole_proof[0] : 200;
}

static int same_list_result(const char *definition, int expected_status,
                            uint8_t expected_error) {
    size_t size = strlen(definition);
    uint8_t whole[256];
    if (sizeof(list_prefix) - 1 + size > sizeof(whole))
        return 1;
    memcpy(whole, list_prefix, sizeof(list_prefix) - 1);
    memcpy(whole + sizeof(list_prefix) - 1, definition, size);
    size_t window_size = 0;
    scratch[4194304] = UINT64_C(0x9aa73ef715c204db);
    int window_status = dependentListWindow(
        (const uint8_t *)definition, size, 8192, window_proof,
        sizeof(window_proof), &window_size, scratch, 4194304);
    size_t whole_size = 0;
    int whole_status = dependentSourceCheck(
        whole, sizeof(list_prefix) - 1 + size, 8192,
        whole_proof, sizeof(whole_proof), &whole_size, scratch, 4194304);
    return scratch[4194304] == UINT64_C(0x9aa73ef715c204db) &&
           window_status == expected_status && whole_status == expected_status &&
           (expected_status != 4 ||
            (whole_size == 1 && whole_proof[0] == expected_error)) &&
           whole_size == window_size &&
           memcmp(window_proof, whole_proof, whole_size) == 0 ? 0 : 4;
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
    int recursive = same_recursive_proof(
        "pred=\\ (n:Nat)->Nat= ^ n {Zero=>0;S k=>pred k;};");
    if (recursive != 0)
        return 30 + recursive;
    if (same_recursive_proof(
            " pred=\\ (n:Nat)->Nat= ^ n {Zero=>0;S k=>pred k;};") != 0)
        return 34;
    if (same_recursive_proof("pred=\\ (pred:Nat)->Nat=pred;") != 0)
        return 35;
    if (recursive_error("pred=\\ (n:Nat)->Nat= missing n;") != 5)
        return 41;
    if (recursive_error("pred=pred;") != 5)
        return 43;
    static const char invalid_call_source[] =
        "pred=\\ (n:Nat)->Nat= ^ n {Zero=>0;S k=>pred n;};";
    int invalid_call = recursive_error(invalid_call_source);
    if (invalid_call != 8 ||
        whole_recursive_error(invalid_call_source) != invalid_call)
        return 40 + invalid_call;
    static const char header_self[] =
        "pred=\\ (x:pred)->Nat=0;";
    if (recursive_error(header_self) == 200 ||
        whole_recursive_error(header_self) == 200)
        return 44;
    if (same_list_result(
            "zeroOnList=\\ (xs:List Nat)->Nat= ^ xs {"
            "Nil=>0;Cons h t=>zeroOnList t;};", 0, 0) != 0)
        return 50;
    if (same_list_result(
            "zeroOnList=\\ (xs:List Nat)->Nat= ^ xs {"
            "Nil=>0;Cons h t=>zeroOnList xs;};", 4, 8) != 0)
        return 51;
    return 0;
}
