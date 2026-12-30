// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int dependentItemStep(const uint8_t *, size_t, uint32_t, uint8_t *,
                             size_t, size_t *, uint64_t *, size_t);
extern int dependentSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                                size_t, size_t *, uint64_t *, size_t);

#define SCRATCH_WORDS 8388608
static uint64_t scratch[SCRATCH_WORDS];
static uint8_t output[65536], whole[65536];
static const uint8_t prefix[] = "\1\1n\1l";
static const char nat[] = "Nat=.n;";
static const char list[] = "List=.l;";
static const char alias[] = "Row=List Nat;";
static const char recursive[] =
    "zeroOnList=\\ (xs:Row)->Nat= ^ xs {Nil=>0;Cons h t=>zeroOnList t;};";
static const char final[] = "zeroOnList (List.Nil Nat)";

struct state {
    uint8_t count, names[2048], log[65536];
    size_t names_size, log_size;
    uint64_t cursor;
};

static void put64(uint8_t *to, uint64_t value) {
    for (unsigned i = 0; i < 8; ++i) {
        to[i] = (uint8_t)value;
        value >>= 8;
    }
}

static uint64_t get64(const uint8_t *from) {
    uint64_t value = 0;
    for (unsigned i = 8; i != 0; --i)
        value = (value << 8) | from[i - 1];
    return value;
}

static int step(const struct state *state, uint8_t tag, const char *source,
                size_t *answer_size) {
    uint8_t frame[131072];
    size_t source_size = strlen(source);
    size_t needed = 2 + 8 + state->names_size + 8 + state->log_size + source_size;
    if (needed > sizeof(frame))
        return -1;
    size_t at = 0;
    frame[at++] = tag;
    frame[at++] = state->count;
    put64(frame + at, state->cursor); at += 8;
    memcpy(frame + at, state->names, state->names_size);
    at += state->names_size;
    put64(frame + at, state->log_size); at += 8;
    memcpy(frame + at, state->log, state->log_size); at += state->log_size;
    memcpy(frame + at, source, source_size); at += source_size;
    memset(scratch, 0xa5, sizeof(scratch));
    return dependentItemStep(frame, at, 8192, output, sizeof(output),
                             answer_size, scratch, SCRATCH_WORDS);
}

static int definition(struct state *state, const char *source,
                      const char *expected_name) {
    size_t answer_size = 0;
    if (step(state, 1, source, &answer_size) != 0 || answer_size < 25)
        return 1;
    uint64_t next = get64(output), first = get64(output + 8);
    size_t name_size = output[16], expected_size = strlen(expected_name);
    if (next != state->cursor + strlen(source) ||
        first != state->cursor || name_size != expected_size ||
        answer_size < 25 + name_size ||
        memcmp(output + 17, expected_name, name_size) != 0)
        return 2;
    size_t entry_size = 9 + name_size;
    if (state->names_size + entry_size > sizeof(state->names))
        return 3;
    memmove(state->names + entry_size, state->names, state->names_size);
    put64(state->names, first);
    state->names[8] = (uint8_t)name_size;
    memcpy(state->names + 9, expected_name, name_size);
    state->names_size += entry_size;
    size_t log_at = 17 + name_size;
    uint64_t log_size = get64(output + log_at);
    if (log_size > sizeof(state->log) - state->log_size ||
        answer_size != log_at + 8 + (size_t)log_size)
        return 4;
    memcpy(state->log + state->log_size, output + log_at + 8, (size_t)log_size);
    state->log_size += (size_t)log_size;
    state->cursor = next;
    ++state->count;
    return 0;
}

static int whole_proof(size_t *proof_size) {
    uint8_t source[512];
    const char *items[] = {nat, list, alias, recursive, final};
    size_t at = 0;
    memcpy(source, prefix, sizeof(prefix) - 1);
    at += sizeof(prefix) - 1;
    for (size_t i = 0; i < sizeof(items) / sizeof(items[0]); ++i) {
        size_t n = strlen(items[i]);
        if (at + n > sizeof(source))
            return -1;
        memcpy(source + at, items[i], n);
        at += n;
    }
    memset(scratch, 0x5a, sizeof(scratch));
    return dependentSourceCheck(source, at, 8192, whole, sizeof(whole),
                                proof_size, scratch, SCRATCH_WORDS);
}

int main(int argc, char **argv) {
    struct state state = {.cursor = UINT64_C(0xfffffffd)};
    if (definition(&state, nat, "Nat") != 0)
        return 1;
    if (state.log_size != 7)
        return 9;
    static const uint8_t with_let[] = {
        0x82, 0x82, 2, 0, 0x84, 6, 0x82, 2, 0,
        0x82, 10, 0, 0x82, 0, 0,
    };
    struct state noncanonical = state;
    memcpy(noncanonical.log, with_let, sizeof(with_let));
    noncanonical.log_size = sizeof(with_let);
    size_t noncanonical_size = 0;
    if (step(&noncanonical, 1, list, &noncanonical_size) != 4 ||
        noncanonical_size != 1 || output[0] != 8)
        return 11;
    const size_t damaged[] = {0, 3, 6};
    const uint8_t replacement[] = {0x81, 1, 3};
    for (size_t i = 0; i < sizeof(damaged) / sizeof(damaged[0]); ++i) {
        struct state altered = state;
        altered.log[damaged[i]] = replacement[i];
        size_t error_size = 0;
        if (step(&altered, 1, list, &error_size) != 4 ||
            error_size != 1 || output[0] != 8)
            return 10;
    }
    if (definition(&state, list, "List") != 0 ||
        definition(&state, alias, "Row") != 0)
        return 1;
    struct state before_recursive = state;
    static const char bad_recursive[] =
        "zeroOnList=\\ (xs:Row)->Nat= ^ xs {Nil=>0;Cons h t=>zeroOnList xs;};";
    size_t size = 0;
    if (step(&before_recursive, 1, bad_recursive, &size) != 4 ||
        size != 1 || output[0] != 8)
        return 2;
    if (definition(&state, recursive, "zeroOnList") != 0)
        return 3;
    if (step(&state, 0, "zeroOnList 0", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 4;
    struct state altered = state;
    altered.log[altered.log_size++] = 0xff;
    if (step(&altered, 0, final, &size) != 4 ||
        size != 1 || output[0] != 8)
        return 5;
    if (step(&state, 0, final, &size) != 0)
        return 6;
    size_t expected_size = 0;
    if (whole_proof(&expected_size) != 0 || size != expected_size ||
        memcmp(output, whole, size) != 0)
        return 7;
    if (argc == 2 && strcmp(argv[1], "emit") == 0 &&
        fwrite(output, 1, size, stdout) != size)
        return 8;
    return 0;
}
