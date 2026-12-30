// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#ifdef SIGMAL_PROOF_OUTPUT
#include <stdio.h>
#endif
#include <string.h>

extern int dependentSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                                size_t, size_t *, uint64_t *, size_t);
extern int dependentProof(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                          size_t *, uint64_t *, size_t);

#define SOURCE_SCRATCH_WORDS 4194304
static uint64_t source_scratch[SOURCE_SCRATCH_WORDS + 1];
static uint64_t proof_scratch[1048577];
static const char identity_source[] =
    "\\ (A : $ { 0 }) (x : A) -> A = x";
static const char shifted_source[] =
    "\\ (B : $ { 0 }) -> $ { 1 } = $ { 0 } -> B";
static const char interior_source[] =
    "\\ (A : $ { 0 }) (f : A -> A) (x : A) -> A = f x";
static const char result_arrow_source[] =
    "\\ (A : $ { 0 }) -> A -> A = \\ (x : A) -> A = x";

static int source(const char *text, uint8_t *output, size_t capacity,
                  size_t *length) {
    uint8_t input[512] = {0, 0};
    size_t size = strlen(text);
    if (size > sizeof(input) - 2)
        return -1;
    memcpy(input + 2, text, size);
    source_scratch[SOURCE_SCRATCH_WORDS] = UINT64_C(0x1423b6e50ac9d778);
    int status = dependentSourceCheck(input, size + 2, 8192, output, capacity,
                                      length, source_scratch,
                                      SOURCE_SCRATCH_WORDS);
    return source_scratch[SOURCE_SCRATCH_WORDS] ==
                   UINT64_C(0x1423b6e50ac9d778)
               ? status
               : -1;
}

static int replays(const uint8_t *package, size_t length) {
    uint8_t answer[8], packet[4097];
    size_t answer_length = 0;
    if (length > sizeof(packet) - 1)
        return 0;
    packet[0] = 17;
    memcpy(packet + 1, package, length);
    proof_scratch[1048576] = UINT64_C(0x1423b6e50ac9d778);
    return dependentProof(packet, length + 1, 8192, answer, sizeof(answer),
                          &answer_length, proof_scratch, 1048576) == 0 &&
           answer_length == 1 && answer[0] == 1 &&
           proof_scratch[1048576] == UINT64_C(0x1423b6e50ac9d778);
}

int check_dependent_source(void) {
    static const char good_three[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (x : A) -> A = x";
    static const char bad[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (x : A) -> B = x";
    static const char nested_bad[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (a : A) -> A = "
        "(\\ (x : A) -> B = x) a";
    static const char bad_domain[] =
        "\\ (A : $ { 0 }) (x : A) -> $ { 0 } = x -> A";
    static const char bad_codomain[] =
        "\\ (A : $ { 0 }) (x : A) -> $ { 0 } = A -> x";
    static const char bad_argument[] =
        "\\ (A : $ { 0 }) (B : $ { 0 }) (f : A -> A) "
        "(b : B) -> A = f b";
    static const uint8_t prefix[] =
        "\x88\x6csigmal-proof\x02\x65" "first\x80\x82"
        "\x82\x67profile\x63Nat\x82\x67profile\x64Unit";
    static const uint8_t identity[] = {
        0x80,
        0x83, 3, 0x82, 2, 0, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 4, 0x82, 0, 0, 0x82, 0, 0,
    };
    static const uint8_t shifted[] = {
        0x80,
        0x83, 3, 0x82, 2, 0, 0x82, 2, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 3, 0x82, 2, 0, 0x82, 0, 1,
    };
    static const uint8_t interior[] = {
        0x80,
        0x83, 3, 0x82, 2, 0,
        0x83, 3, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 3, 0x82, 0, 1, 0x82, 0, 2,
        0x83, 4, 0x82, 2, 0,
        0x83, 4, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 0, 1,
        0x83, 5, 0x82, 0, 1, 0x82, 0, 0,
    };
    uint8_t package[4096], answer[8];
    size_t length = 0;
    int status = source(identity_source, package, sizeof(package), &length);
    if (status != 0 ||
        length != sizeof(prefix) - 1 + sizeof(identity) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, identity,
               sizeof(identity)) != 0)
        return 1;
    if (!replays(package, length))
        return 2;
    if (source(good_three, package, sizeof(package), &length) != 0 ||
        !replays(package, length))
        return 4;
    if (source(bad, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 3;
    if (source(nested_bad, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 5;
    if (source(shifted_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(shifted) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, shifted,
               sizeof(shifted)) != 0 || !replays(package, length))
        return 6;
    if (source(interior_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(interior) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, interior,
               sizeof(interior)) != 0 || !replays(package, length))
        return 7;
    if (source(result_arrow_source, package, sizeof(package), &length) != 0 ||
        length != sizeof(prefix) - 1 + sizeof(identity) ||
        memcmp(package, prefix, sizeof(prefix) - 1) != 0 ||
        memcmp(package + sizeof(prefix) - 1, identity,
               sizeof(identity)) != 0 || !replays(package, length))
        return 8;
    if (source(bad_domain, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 9;
    if (source(bad_codomain, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 10;
    if (source(bad_argument, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 11;
    return 0;
}

#if defined(SIGMAL_PROOF_OUTPUT)
int main(int argc, char **argv) {
    uint8_t package[4096];
    size_t length = 0;
    const char *text = identity_source;
    if (argc == 2 && strcmp(argv[1], "shifted") == 0)
        text = shifted_source;
    else if (argc == 2 && strcmp(argv[1], "interior") == 0)
        text = interior_source;
    else if (argc == 2 && strcmp(argv[1], "result-arrow") == 0)
        text = result_arrow_source;
    else if (argc != 1 && (argc != 2 || strcmp(argv[1], "identity") != 0))
        return 7;
    if (source(text, package, sizeof(package), &length) != 0)
        return 5;
    return fwrite(package, 1, length, stdout) == length ? 0 : 6;
}
#elif !defined(SIGMAL_WASM)
int main(void) { return check_dependent_source(); }
#endif
