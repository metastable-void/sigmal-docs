// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#ifdef SIGMAL_PROOF_OUTPUT
#include <stdio.h>
#endif

extern int itemCheck(const uint8_t *, size_t, uint8_t *, size_t,
                     size_t *, uint64_t *, size_t);

#define SCRATCH_WORDS 4194304
static uint64_t scratch[SCRATCH_WORDS];
static uint8_t proof[4096];
static size_t proof_length;
static uint8_t function_proof[4096];
static size_t function_proof_length;
static uint8_t unit_proof[4096];
static size_t unit_proof_length;
static uint8_t older_proof[4096];
static size_t older_proof_length;

static void copy(uint8_t *to, const uint8_t *from, size_t length) {
    for (size_t i = 0; i < length; ++i)
        to[i] = from[i];
}

static void put_word(uint8_t *at, uint64_t value) {
    for (unsigned i = 0; i < 8; ++i) {
        at[i] = (uint8_t)value;
        value >>= 8;
    }
}

static uint64_t word(const uint8_t *at) {
    uint64_t value = 0;
    for (unsigned i = 8; i != 0; --i)
        value = (value << 8) | at[i - 1];
    return value;
}

static void row(uint8_t *at, uint8_t kind, uint64_t first, uint64_t end) {
    at[0] = kind;
    put_word(at + 1, first);
    put_word(at + 9, end);
}

static size_t frame(uint8_t *out, uint8_t mode, uint64_t count,
                    uint64_t previous, uint64_t base, uint64_t end,
                    const uint8_t *refs, size_t refs_length,
                    const uint8_t *rows, size_t rows_length,
                    const uint8_t *source, size_t source_length) {
    out[0] = mode;
    put_word(out + 1, count);
    put_word(out + 9, previous);
    put_word(out + 17, base);
    put_word(out + 25, end);
    put_word(out + 33, 4096);
    put_word(out + 41, refs_length);
    put_word(out + 49, rows_length);
    copy(out + 57, refs, refs_length);
    copy(out + 57 + refs_length, rows, rows_length);
    copy(out + 57 + refs_length + rows_length, source, source_length);
    return 57 + refs_length + rows_length + source_length;
}

static int fails(const uint8_t *input, size_t input_length, uint8_t code) {
    uint8_t output[16];
    size_t length = 0;
    return itemCheck(input, input_length, output, sizeof(output), &length,
                     scratch, SCRATCH_WORDS) == 4 &&
           length == 1 && output[0] == code;
}

struct binding {
    uint64_t key, slot;
    uint8_t kind, ty[64], definition[512];
    size_t type_length, definition_length;
};

static int parse_definition(const uint8_t *output, size_t length,
                            struct binding *binding) {
    if (length < 33 || word(output + 17) > sizeof(binding->ty) ||
        word(output + 25) > sizeof(binding->definition))
        return 0;
    binding->key = word(output);
    binding->slot = word(output + 8);
    binding->kind = output[16];
    binding->type_length = (size_t)word(output + 17);
    binding->definition_length = (size_t)word(output + 25);
    if (binding->type_length + binding->definition_length != length - 33)
        return 0;
    copy(binding->ty, output + 33, binding->type_length);
    copy(binding->definition, output + 33 + binding->type_length,
         binding->definition_length);
    return 1;
}

static size_t encode_bound(uint8_t *out, const struct binding *binding) {
    put_word(out, binding->key);
    put_word(out + 8, binding->slot);
    out[16] = binding->kind;
    put_word(out + 17, binding->type_length);
    copy(out + 25, binding->ty, binding->type_length);
    return 25 + binding->type_length;
}

static int assemble(const uint8_t *result, size_t length,
                    const struct binding *first, const struct binding *second,
                    uint8_t *out, size_t *out_length) {
    if (length < 16 || word(result) > 4096 || word(result + 8) > 4096)
        return 0;
    size_t head_length = (size_t)word(result);
    size_t tail_length = (size_t)word(result + 8);
    if (head_length + tail_length != length - 16 ||
        head_length + first->definition_length +
        second->definition_length + tail_length > 4096)
        return 0;
    copy(out, result + 16, head_length);
    copy(out + head_length, first->definition, first->definition_length);
    copy(out + head_length + first->definition_length,
         second->definition, second->definition_length);
    copy(out + head_length + first->definition_length +
         second->definition_length, result + 16 + head_length, tail_length);
    *out_length = head_length + first->definition_length +
                  second->definition_length + tail_length;
    return 1;
}

static int check_offset_zero(void) {
    static const uint8_t source[] = "Nat=.n;";
    uint8_t rows[68], input[256], output[256];
    size_t length = 0;
    struct binding first, empty = {0};
    row(rows, 10, 5, 0);
    row(rows + 17, 9, 0, 7);
    size_t size = frame(input, 0, 0, 0, 0, 7, rows, 0,
                        rows, 34, source, sizeof(source) - 1);
    if (itemCheck(input, size, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !parse_definition(output, length, &first) || first.key != 0)
        return 1;
    row(rows + 17, 9, 0, 0);
    size = frame(input, 0, 0, 0, 0, 7, rows, 0,
                 rows, 34, source, sizeof(source) - 1);
    if (!fails(input, size, 8))
        return 9;
    row(rows + 17, 9, 5, 7);
    size = frame(input, 0, 0, 0, 0, 7, rows, 0,
                 rows, 34, source, sizeof(source) - 1);
    if (!fails(input, size, 8))
        return 10;
    row(rows + 17, 9, 0, 7);
    size = frame(input, 0, 0, 0, 0, 7, rows, 0,
                 rows, 34, source, sizeof(source) - 1);
    if (!fails(input, 56, 8))
        return 2;
    put_word(input + 25, 0);
    if (!fails(input, size, 8))
        return 3;
    size = frame(input, 0, 0, 0, 0, 7, rows, 0,
                 rows, 33, source, sizeof(source) - 1);
    if (!fails(input, size, 8))
        return 8;
    size = frame(input, 1, 1, 0, 7, 7, rows, 0, rows, 0, rows, 0);
    if (!fails(input, size, 8))
        return 4;
    input[0] = 2;
    if (itemCheck(input, size, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !assemble(output, length, &first, &empty,
                  unit_proof, &unit_proof_length))
        return 5;
    row(rows + 34, 10, 9, 0);
    row(rows + 51, 9, 7, 12);
    static const uint8_t two[] = "Nat=.n;A=.n;";
    size = frame(input, 0, 0, 0, 0, 12, rows, 0, rows,
                 sizeof(rows), two, sizeof(two) - 1);
    if (!fails(input, size, 8))
        return 6;
    row(rows, 10, 12, 0);
    row(rows + 17, 9, 7, 14);
    size = frame(input, 0, UINT64_MAX, 0, 7, 14, rows, 0,
                 rows, 34, source, sizeof(source) - 1);
    return fails(input, size, 8) ? 0 : 7;
}

int check_item_calls(void) {
    static const uint8_t type_source[] = "Nat=.n;";
    static const uint8_t function_source[] = "id=\\ (x : Nat) -> Nat = x;";
    static const uint8_t final_source[] = "id 24";
    uint8_t type_rows[34], function_rows[102], final_rows[51];
    uint8_t input[512], output[2048], refs[128];
    size_t input_length, length = 0, refs_length;
    struct binding nat, identity;

    if (check_offset_zero() != 0)
        return 20;

    row(type_rows, 10, UINT64_C(0xfffffff5), 0);
    row(type_rows + 17, 9, UINT64_C(0xfffffff0), UINT64_C(0xfffffff7));
    input_length = frame(input, 0, 0, 0, UINT64_C(0xfffffff0),
                         UINT64_C(0xfffffff7), refs, 0, type_rows,
                         sizeof(type_rows), type_source, sizeof(type_source) - 1);
    output[0] = 91;
    if (itemCheck(input, input_length, output, 1, &length,
                  scratch, SCRATCH_WORDS) != 3 || length <= 1 || output[0] != 91)
        return 1;
    if (itemCheck(input, input_length, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !parse_definition(output, length, &nat) ||
        nat.key != UINT64_C(0xfffffff0) || nat.slot != 0 || nat.kind != 0 ||
        nat.type_length != 3 || nat.ty[0] != 0x82 || nat.ty[1] != 10 ||
        nat.ty[2] != 0)
        return 2;

    row(function_rows, 8, UINT64_C(0x100000001), nat.key);
    row(function_rows + 17, 6, UINT64_C(0xfffffffd), UINT64_C(0xfffffffe));
    row(function_rows + 34, 8, UINT64_C(0x100000009), nat.key);
    row(function_rows + 51, 8, UINT64_C(0x10000000f), UINT64_C(0xfffffffd));
    row(function_rows + 68, 7, UINT64_C(0xfffffffa), UINT64_C(0x100000010));
    row(function_rows + 85, 9, UINT64_C(0xfffffff7), UINT64_C(0x100000011));
    refs_length = encode_bound(refs, &nat);
    input_length = frame(input, 0, 1, nat.key, UINT64_C(0xfffffff7),
                         UINT64_C(0x100000011), refs, refs_length,
                         function_rows, sizeof(function_rows), function_source,
                         sizeof(function_source) - 1);
    if (itemCheck(input, input_length, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !parse_definition(output, length, &identity) ||
        identity.key != UINT64_C(0xfffffff7) || identity.slot != 1 ||
        identity.kind != 1 || identity.type_length != 8)
        return 3;
    input_length = frame(input, 0, 1, nat.key, UINT64_C(0xfffffff7),
                         UINT64_C(0x100000011), refs, 0,
                         function_rows, sizeof(function_rows), function_source,
                         sizeof(function_source) - 1);
    if (!fails(input, input_length, 8))
        return 21;
    input_length = frame(input, 0, 1, nat.key, UINT64_C(0xfffffff7),
                         UINT64_C(0x100000011), refs, refs_length,
                         function_rows, sizeof(function_rows), function_source,
                         sizeof(function_source) - 1);
    if (!fails(input, input_length - 1, 8))
        return 4;
    input[0] = 2;
    if (!fails(input, input_length, 8))
        return 12;
    input[0] = 3;
    if (!fails(input, input_length, 8))
        return 24;
    input[0] = 0;
    put_word(input + 9, identity.key);
    if (!fails(input, input_length, 8))
        return 5;
    put_word(input + 9, nat.key);
    input[57 + 16] = 1;
    if (!fails(input, input_length, 7))
        return 6;
    input[57 + 16] = 0;
    input[57 + 8] = 1;
    if (!fails(input, input_length, 8))
        return 7;
    input[57 + 8] = 0;
    input[57 + 19] = 1;
    if (!fails(input, input_length, 8))
        return 8;
    input[57 + 19] = 0;
    put_word(input + 41, UINT64_MAX);
    if (!fails(input, input_length, 8))
        return 13;
    put_word(input + 41, refs_length);
    put_word(input + 49, UINT64_MAX);
    if (!fails(input, input_length, 8))
        return 14;
    put_word(input + 49, sizeof(function_rows));
    put_word(input + 1, UINT64_MAX);
    if (!fails(input, input_length, 8))
        return 15;
    put_word(input + 1, 1);
    row(function_rows + 17, 6, 5, UINT64_C(0xfffffffe));
    input_length = frame(input, 0, 1, nat.key, UINT64_C(0xfffffff7),
                         UINT64_C(0x100000011), refs, refs_length,
                         function_rows, sizeof(function_rows), function_source,
                         sizeof(function_source) - 1);
    if (!fails(input, input_length, 8))
        return 16;
    row(function_rows + 17, 6, UINT64_C(0xfffffffd),
        UINT64_C(0xfffffffe));
    row(function_rows + 85, 9, UINT64_C(0x100000011),
        UINT64_C(0x100000011));
    input_length = frame(input, 0, 1, nat.key, UINT64_C(0xfffffff7),
                         UINT64_C(0x100000011), refs, refs_length,
                         function_rows, sizeof(function_rows), function_source,
                         sizeof(function_source) - 1);
    if (!fails(input, input_length, 8))
        return 22;
    row(function_rows + 85, 9, UINT64_C(0xfffffff7),
        UINT64_C(0x100000011));

    row(final_rows, 8, UINT64_C(0x100000011), identity.key);
    row(final_rows + 17, 2, UINT64_C(0x100000014), UINT64_C(0x100000016));
    row(final_rows + 34, 4, UINT64_C(0x100000011), UINT64_C(0x100000016));
    refs_length = encode_bound(refs, &identity);
    input_length = frame(input, 1, 2, identity.key, UINT64_C(0x100000011),
                         UINT64_C(0x100000016), refs, refs_length,
                         final_rows, sizeof(final_rows), final_source,
                         sizeof(final_source) - 1);
    if (itemCheck(input, input_length, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !assemble(output, length, &nat, &identity, proof, &proof_length))
        return 9;
    if (!fails(input, input_length - 1, 8))
        return 11;
    static const uint8_t function_final[] = "id";
    row(final_rows, 8, UINT64_C(0x100000011), identity.key);
    input_length = frame(input, 1, 2, identity.key, UINT64_C(0x100000011),
                         UINT64_C(0x100000013), refs, refs_length,
                         final_rows, 17, function_final,
                         sizeof(function_final) - 1);
    if (itemCheck(input, input_length, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !assemble(output, length, &nat, &identity,
                  function_proof, &function_proof_length))
        return 10;
    input_length = frame(input, 1, 2, identity.key, UINT64_C(0x100000011),
                         UINT64_C(0x100000016), refs, refs_length,
                         final_rows, 0, final_source,
                         sizeof(final_source) - 1);
    if (!fails(input, input_length, 8))
        return 17;
    put_word(refs + 8, 0);
    input_length = frame(input, 1, 2, identity.key, UINT64_C(0x100000011),
                         UINT64_C(0x100000016), refs, refs_length,
                         final_rows, sizeof(final_rows), final_source,
                         sizeof(final_source) - 1);
    if (!fails(input, input_length, 8))
        return 18;
    refs_length = encode_bound(refs, &nat);
    refs_length += encode_bound(refs + refs_length, &identity);
    input_length = frame(input, 1, 2, identity.key, UINT64_C(0x100000011),
                         UINT64_C(0x100000016), refs, refs_length,
                         final_rows, sizeof(final_rows), final_source,
                         sizeof(final_source) - 1);
    if (!fails(input, input_length, 8))
        return 19;
    static const uint8_t older_final[] = "Nat";
    refs_length = encode_bound(refs, &nat);
    row(final_rows, 8, UINT64_C(0x100000011), nat.key);
    input_length = frame(input, 1, 2, identity.key, UINT64_C(0x100000011),
                         UINT64_C(0x100000014), refs, refs_length,
                         final_rows, 17, older_final, sizeof(older_final) - 1);
    if (itemCheck(input, input_length, output, sizeof(output), &length,
                  scratch, SCRATCH_WORDS) != 0 ||
        !assemble(output, length, &nat, &identity,
                  older_proof, &older_proof_length))
        return 23;
    return 0;
}

#ifdef SIGMAL_PROOF_OUTPUT
int main(int argc, char **argv) {
    if (check_item_calls() != 0)
        return 1;
    const uint8_t *out = proof;
    size_t length = proof_length;
    if (argc == 2 && argv[1][0] == 'i' && argv[1][1] == 'd' &&
        argv[1][2] == '\0') {
        out = function_proof;
        length = function_proof_length;
    } else if (argc == 2 && argv[1][0] == 'u' && argv[1][1] == 'n' &&
               argv[1][2] == 'i' && argv[1][3] == 't' &&
               argv[1][4] == '\0') {
        out = unit_proof;
        length = unit_proof_length;
    } else if (argc == 2 && argv[1][0] == 'o' && argv[1][1] == 'l' &&
               argv[1][2] == 'd' && argv[1][3] == 'e' &&
               argv[1][4] == 'r' && argv[1][5] == '\0') {
        out = older_proof;
        length = older_proof_length;
    } else if (argc != 1) {
        return 1;
    }
    return fwrite(out, 1, length, stdout) == length ? 0 : 2;
}
#elif !defined(SIGMAL_WASM)
int main(void) {
    return check_item_calls();
}
#endif
