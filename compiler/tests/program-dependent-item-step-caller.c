// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int dependentItemStep(const uint8_t *, size_t, uint32_t, uint8_t *,
                             size_t, size_t *, uint64_t *, size_t);
extern int dependentSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                                size_t, size_t *, uint64_t *, size_t);
extern int rootSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                           size_t, size_t *, uint64_t *, size_t);

#define SCRATCH_WORDS 8388608
static uint64_t scratch[SCRATCH_WORDS];
static uint8_t output[65536], whole[65536];
static const uint8_t prefix[] = "\1\1n\1l";
static const char nat[] = "Nat=.n;";
static const char list[] = "List=.l;";
static const char alias[] = "Row=List Nat;";
static const char choice[] = "Choice = #{ Left; Right; };";
static const char pick[] =
    "pick=\\ (e:Choice)->Nat= ^ e {Left=>0;Right=>1;};";
static const char other[] = "Other = #{ Open; Right; };";
static const char both[] = "Both = #{ A; } -> #{ B; };";
static const char recursive[] =
    "zeroOnList=\\ (xs:Row)->Nat= ^ xs {Nil=>0;Cons h t=>zeroOnList t;};";
static const char final[] = "pick Choice.Left";

struct state {
    uint8_t count, family_count, profile, names[2048], log[65536],
            families[65536];
    size_t names_size, log_size, family_size;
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
    uint8_t mode = tag <= 1 ? 0 : tag <= 4 ? 1 : tag <= 6 ? 2 : 3;
    if (tag != 2 && mode != state->profile)
        return -1;
    uint8_t frame[131072];
    size_t source_size = strlen(source);
    size_t needed = 3 + 8 + state->names_size + 8 + state->log_size +
                    8 + state->family_size + source_size;
    if (needed > sizeof(frame))
        return -1;
    size_t at = 0;
    frame[at++] = tag;
    frame[at++] = state->count;
    frame[at++] = state->family_count;
    put64(frame + at, state->cursor); at += 8;
    memcpy(frame + at, state->names, state->names_size);
    at += state->names_size;
    put64(frame + at, state->log_size); at += 8;
    memcpy(frame + at, state->log, state->log_size); at += state->log_size;
    put64(frame + at, state->family_size); at += 8;
    memcpy(frame + at, state->families, state->family_size);
    at += state->family_size;
    memcpy(frame + at, source, source_size); at += source_size;
    memset(scratch, 0xa5, sizeof(scratch));
    return dependentItemStep(frame, at, 8192, output, sizeof(output),
                             answer_size, scratch, SCRATCH_WORDS);
}

static int definition_tag(struct state *state, uint8_t tag,
                          const char *source, const char *expected_name) {
    size_t answer_size = 0;
    if (step(state, tag, source, &answer_size) != 0 || answer_size < 34)
        return 1;
    uint64_t next = get64(output), first = get64(output + 8);
    size_t name_size = output[16], expected_size = strlen(expected_name);
    if (state->count == UINT8_MAX ||
        next != state->cursor + strlen(source) ||
        first != state->cursor || name_size != expected_size ||
        answer_size < 34 + name_size ||
        memcmp(output + 17, expected_name, name_size) != 0)
        return 2;
    size_t entry_size = 9 + name_size;
    if (state->names_size + entry_size > sizeof(state->names))
        return 3;
    size_t log_at = 17 + name_size;
    uint64_t log_size = get64(output + log_at);
    if (log_size > sizeof(state->log) - state->log_size ||
        answer_size < log_at + 17 + (size_t)log_size)
        return 4;
    size_t family_at = log_at + 8 + (size_t)log_size;
    uint8_t added = output[family_at];
    uint64_t family_size = get64(output + family_at + 1);
    if (added > UINT8_MAX - state->family_count ||
        (added == 0) != (family_size == 0) ||
        family_size > sizeof(state->families) - state->family_size ||
        answer_size != family_at + 9 + (size_t)family_size)
        return 4;
    memmove(state->names + entry_size, state->names, state->names_size);
    put64(state->names, first);
    state->names[8] = (uint8_t)name_size;
    memcpy(state->names + 9, expected_name, name_size);
    state->names_size += entry_size;
    memcpy(state->log + state->log_size, output + log_at + 8, (size_t)log_size);
    state->log_size += (size_t)log_size;
    memcpy(state->families + state->family_size,
           output + family_at + 9, (size_t)family_size);
    state->family_size += (size_t)family_size;
    state->family_count += added;
    state->cursor = next;
    ++state->count;
    return 0;
}

static int definition(struct state *state, const char *source,
                      const char *expected_name) {
    return definition_tag(state, 1, source, expected_name);
}

static int seed_definition(struct state *state, const char *source,
                           const char *const *expected, size_t count) {
    size_t answer_size = 0, at = 9;
    uint64_t prior_cursor = state->cursor;
    if (step(state, 7, source, &answer_size) != 0 || answer_size < at ||
        output[8] != count || count > (size_t)UINT8_MAX - state->count ||
        get64(output) != state->cursor + strlen(source))
        return 1;
    for (size_t i = 0; i < count; ++i) {
        if (at + 9 > answer_size)
            return 2;
        uint64_t first = get64(output + at);
        size_t length = output[at + 8];
        at += 9;
        if (at + length > answer_size || first < prior_cursor ||
            first - prior_cursor > strlen(source) ||
            length > strlen(source) - (size_t)(first - prior_cursor) ||
            strlen(expected[i]) != length ||
            memcmp(output + at, expected[i], length) != 0 ||
            memcmp(output + at, source + (first - prior_cursor), length) != 0)
            return 3;
        at += length;
    }
    size_t names_size = at - 9;
    if (state->names_size + names_size > sizeof(state->names) ||
        at + 8 > answer_size)
        return 4;
    uint64_t definitions = get64(output + at);
    at += 8;
    if (definitions > sizeof(state->log) - state->log_size ||
        definitions > answer_size - at)
        return 5;
    size_t family_at = at + (size_t)definitions;
    if (family_at + 9 > answer_size)
        return 6;
    uint8_t added = output[family_at];
    uint64_t families = get64(output + family_at + 1);
    if (added > UINT8_MAX - state->family_count ||
        families > sizeof(state->families) - state->family_size ||
        families != answer_size - family_at - 9)
        return 7;
    memmove(state->names + names_size, state->names, state->names_size);
    memcpy(state->names, output + 9, names_size);
    state->names_size += names_size;
    memcpy(state->log + state->log_size, output + at, (size_t)definitions);
    state->log_size += (size_t)definitions;
    memcpy(state->families + state->family_size, output + family_at + 9,
           (size_t)families);
    state->family_size += (size_t)families;
    state->family_count += added;
    state->count += (uint8_t)count;
    state->cursor = get64(output);
    return 0;
}

static int whole_proof(size_t *proof_size) {
    uint8_t source[1024];
    const char *items[] = {nat, list, alias, choice, recursive,
                           pick, other, both, final};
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
    size_t selection_error_size = 0;
    if (step(&state, 1, "&{ Nat; }=.n;", &selection_error_size) != 4 ||
        selection_error_size != 1 || output[0] != 2)
        return 59;
    if (definition(&state, nat, "Nat") != 0)
        return 1;
    if (state.log_size != 7)
        return 9;
    // The Nat atom tag 10 uses a nonminimal CBOR integer head.
    static const uint8_t nonminimal_nat[] = {
        0x82, 0x82, 2, 0, 0x82, 0x18, 10, 0,
    };
    struct state noncanonical = state;
    memcpy(noncanonical.log, nonminimal_nat, sizeof(nonminimal_nat));
    noncanonical.log_size = sizeof(nonminimal_nat);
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
    size_t duplicate_size = 0;
    if (step(&state, 1, "Choice = #{ Left; Left; };",
             &duplicate_size) != 4 ||
        duplicate_size != 1 || output[0] != 7)
        return 14;
    if (definition(&state, choice, "Choice") != 0 ||
        state.family_count != 1)
        return 1;
    struct state invalid_family = state;
    invalid_family.families[invalid_family.family_size++] = 0xff;
    size_t invalid_size = 0;
    if (step(&invalid_family, 1, recursive, &invalid_size) != 4 ||
        invalid_size != 1 || output[0] != 8)
        return 12;
    invalid_family = state;
    invalid_family.family_count = 2;
    if (step(&invalid_family, 1, recursive, &invalid_size) != 4 ||
        invalid_size != 1 || output[0] != 8)
        return 13;
    static const uint8_t forged_profile[] = {
        0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
        0x63, 'N', 'a', 't',
    };
    invalid_family = state;
    memcpy(invalid_family.families, forged_profile,
           sizeof(forged_profile));
    invalid_family.family_size = sizeof(forged_profile);
    if (step(&invalid_family, 1, recursive, &invalid_size) != 4 ||
        invalid_size != 1 || output[0] != 8)
        return 15;
    static const uint8_t field_family[] = {
        0x83, 0x80, 0x82, 2, 0, 0x81, 0x83, 0x82, 0,
        0x61, 'A', 0x81, 0x82, 10, 2, 0x82, 10, 3,
    };
    invalid_family = state;
    memcpy(invalid_family.families, field_family, sizeof(field_family));
    invalid_family.family_size = sizeof(field_family);
    if (step(&invalid_family, 1, recursive, &invalid_size) != 4 ||
        invalid_size != 1 || output[0] != 8)
        return 17;
    struct state before_recursive = state;
    static const char bad_recursive[] =
        "zeroOnList=\\ (xs:Row)->Nat= ^ xs {Nil=>0;Cons h t=>zeroOnList xs;};";
    size_t size = 0;
    if (step(&before_recursive, 1, bad_recursive, &size) != 4 ||
        size != 1 || output[0] != 8)
        return 2;
    if (definition(&state, recursive, "zeroOnList") != 0 ||
        definition(&state, pick, "pick") != 0 ||
        definition(&state, other, "Other") != 0 ||
        state.family_count != 2 ||
        definition(&state, both, "Both") != 0 ||
        state.family_count != 4)
        return 3;
    if (step(&state, 0, "pick (List.Nil Nat)", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 4;
    if (step(&state, 0, "pick Other.Open", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 16;
    if (step(&state, 0, "pick Other.Right", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 18;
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
    struct state field_state = {.cursor = UINT64_C(0xfffffffd)};
    static const char field_definition[] =
        "Row = #{ Apply; Name (first : Nat) (second : Nat); };";
    static const char field_pick[] =
        "pick = \\ (r : Row) -> Nat = ^ r { Apply => 0;"
        "Name a b => b; };";
    static const char field_final[] = "pick (Row.Name 3 5)";
    static const char field_source[] =
        "\1\1n\1lNat=.n;"
        "Row = #{ Apply; Name (first : Nat) (second : Nat); };"
        "pick = \\ (r : Row) -> Nat = ^ r { Apply => 0;"
        "Name a b => b; };pick (Row.Name 3 5)";
    if (definition(&field_state, nat, "Nat") != 0 ||
        definition(&field_state, field_definition, "Row") != 0 ||
        definition(&field_state, field_pick, "pick") != 0 ||
        field_state.family_count != 1 ||
        step(&field_state, 0, field_final, &size) != 0)
        return 23;
    if (dependentSourceCheck((const uint8_t *)field_source,
                             sizeof(field_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 24;
    struct state tree_state = {.cursor = UINT64_C(0xfffffffd)};
    static const char tree_definition[] =
        "Tree = #{ End; Node(child : Tree); };";
    static const char tree_final[] = "Tree.Node Tree.End";
    static const char tree_source[] =
        "\1\1n\1lTree = #{ End; Node(child : Tree); };"
        "Tree.Node Tree.End";
    static const char tree_match[] =
        "^ Tree.End { End => Tree.End; Node c => c; }";
    static const char tree_match_source[] =
        "\1\1n\1lTree = #{ End; Node(child : Tree); };"
        "^ Tree.End { End => Tree.End; Node c => c; }";
    if (definition(&tree_state, tree_definition, "Tree") != 0 ||
        tree_state.family_count != 1 ||
        step(&tree_state, 0, tree_final, &size) != 0)
        return 36;
    if (dependentSourceCheck((const uint8_t *)tree_source,
                             sizeof(tree_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 37;
    if (step(&tree_state, 0, tree_match, &size) != 0)
        return 38;
    if (dependentSourceCheck((const uint8_t *)tree_match_source,
                             sizeof(tree_match_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 39;
    struct state byte_state = {.cursor = UINT64_C(0xfffffffd), .profile = 1};
    static const char byte_type[] = "U8=.b;";
    static const char byte_list[] = "List=.l;";
    static const char byte_alias[] = "Bytes=List U8;";
    static const char byte_nil[] = "nil=List.Nil U8;";
    static const char byte_cons[] = "cons=List.Cons U8;";
    static const char byte_error[] =
        "error=\\ (code:U8)->Bytes=cons code nil;";
    static const char byte_seven[] = "seven=cons 7 nil;";
    static const char byte_flag[] = "Flag = #{No;Yes;};";
    static const char byte_final[] = "error 255";
    if (step(&byte_state, 1, byte_type, &size) != -1)
        return 22;
    if (definition_tag(&byte_state, 3, byte_type, "U8") != 0 ||
        definition_tag(&byte_state, 3, byte_list, "List") != 0 ||
        definition_tag(&byte_state, 3, byte_alias, "Bytes") != 0 ||
        definition_tag(&byte_state, 3, byte_nil, "nil") != 0 ||
        definition_tag(&byte_state, 3, byte_cons, "cons") != 0 ||
        definition_tag(&byte_state, 3, byte_error, "error") != 0 ||
        definition_tag(&byte_state, 3, byte_seven, "seven") != 0 ||
        definition_tag(&byte_state, 3, byte_flag, "Flag") != 0 ||
        byte_state.family_count != 1)
        return 19;
    if (step(&byte_state, 4, "error 256", &size) != 4 ||
        size != 1 || output[0] != 7 ||
        step(&byte_state, 4, byte_final, &size) != 0)
        return 21;
    static const char byte_source[] =
        "\3\1b\1lU8=.b;List=.l;Bytes=List U8;nil=List.Nil U8;"
        "cons=List.Cons U8;"
        "error=\\ (code:U8)->Bytes=cons code nil;"
        "seven=cons 7 nil;Flag = #{No;Yes;};error 255";
    if (dependentSourceCheck((const uint8_t *)byte_source,
                             sizeof(byte_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 20;
    struct state local_state = byte_state;
    static const char local_row[] = "R = &{ x : U8; };";
    static const char local_function[] =
        "f = \\ (r : R) -> U8 = r.x;";
    static const char local_final[] = "{ y = f (&{ x = 7; }); y }";
    static const char local_source[] =
        "\3\1b\1lU8=.b;List=.l;Bytes=List U8;nil=List.Nil U8;"
        "cons=List.Cons U8;"
        "error=\\ (code:U8)->Bytes=cons code nil;"
        "seven=cons 7 nil;Flag = #{No;Yes;};"
        "R = &{ x : U8; };f = \\ (r : R) -> U8 = r.x;"
        "{ y = f (&{ x = 7; }); y }";
    if (definition_tag(&local_state, 3, local_row, "R") != 0 ||
        definition_tag(&local_state, 3, local_function, "f") != 0 ||
        step(&local_state, 4, local_final, &size) != 0)
        return 48;
    if (dependentSourceCheck((const uint8_t *)local_source,
                             sizeof(local_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 49;
    struct state all_state = {.cursor = UINT64_C(0xfffffffd), .profile = 2};
    static const char all_nat[] = "Nat=.n;";
    static const char all_length[] =
        "length=\\ (xs:Bytes)->Nat= ^ xs {Nil=>Nat.Zero;"
        "Cons h t=>Nat.S (length t);};";
    static const char all_final[] =
        "length (List.Cons U8 7 (List.Nil U8))";
    if (step(&byte_state, 5, all_nat, &size) != -1 ||
        step(&all_state, 3, byte_type, &size) != -1)
        return 25;
    if (definition_tag(&all_state, 5, byte_type, "U8") != 0 ||
        definition_tag(&all_state, 5, byte_list, "List") != 0 ||
        definition_tag(&all_state, 5, all_nat, "Nat") != 0 ||
        definition_tag(&all_state, 5, byte_alias, "Bytes") != 0 ||
        definition_tag(&all_state, 5, all_length, "length") != 0 ||
        step(&all_state, 6, all_final, &size) != 0)
        return 23;
    static const char all_source[] =
        "\5\1b\1l\1nU8=.b;List=.l;Nat=.n;Bytes=List U8;"
        "length=\\ (xs:Bytes)->Nat= ^ xs {Nil=>Nat.Zero;"
        "Cons h t=>Nat.S (length t);};"
        "length (List.Cons U8 7 (List.Nil U8))";
    if (dependentSourceCheck((const uint8_t *)all_source,
                             sizeof(all_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 24;
    struct state mixed_state = {.cursor = UINT64_C(0xfffffffd), .profile = 2};
    static const char mixed_row[] =
        "Row = #{ Pair (tag : U8) (value : Nat); };";
    static const char mixed_pick[] =
        "pick = \\ (r : Row) -> Nat = ^ r { Pair tag value => value; };";
    static const char mixed_final[] = "pick (Row.Pair 7 3)";
    if (definition_tag(&mixed_state, 5, byte_type, "U8") != 0 ||
        definition_tag(&mixed_state, 5, byte_list, "List") != 0 ||
        definition_tag(&mixed_state, 5, all_nat, "Nat") != 0 ||
        definition_tag(&mixed_state, 5, mixed_row, "Row") != 0 ||
        definition_tag(&mixed_state, 5, mixed_pick, "pick") != 0 ||
        step(&mixed_state, 6, mixed_final, &size) != 0)
        return 26;
    static const char mixed_source[] =
        "\5\1b\1l\1nU8=.b;List=.l;Nat=.n;"
        "Row = #{ Pair (tag : U8) (value : Nat); };"
        "pick = \\ (r : Row) -> Nat = ^ r { Pair tag value => value; };"
        "pick (Row.Pair 7 3)";
    if (dependentSourceCheck((const uint8_t *)mixed_source,
                             sizeof(mixed_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 27;
    struct state record_state = {.cursor = UINT64_C(0xfffffffd)};
    static const char binder_type[] =
        "Binder = &{ first : Nat; a : Nat; };";
    static const char inner_type[] =
        "Inner = &{ pad : Nat; b : Binder; };";
    static const char record_row[] = "Row = #{ Wrap (v : Inner); };";
    static const char record_pick[] =
        "pick = \\ (r : Row) -> Nat = ^ r { Wrap v => v.b.a; };";
    static const char record_call[] =
        "pick (Row.Wrap (&{ pad = 9; b = &{ first = 1; a = 5; }; }))";
    static const char record_final[] = "pick";
    static const char record_source[] =
        "\1\1n\1lNat=.n;"
        "Binder = &{ first : Nat; a : Nat; };"
        "Inner = &{ pad : Nat; b : Binder; };"
        "Row = #{ Wrap (v : Inner); };"
        "pick = \\ (r : Row) -> Nat = ^ r { Wrap v => v.b.a; };"
        "pick";
    if (definition(&record_state, nat, "Nat") != 0 ||
        definition(&record_state, binder_type, "Binder") != 0 ||
        definition(&record_state, inner_type, "Inner") != 0 ||
        record_state.family_count != 0)
        return 40;
    static const uint8_t invalid_record_family[] = {
        0x83, 0x80, 0x82, 0x02, 0x00, 0x81, 0x83, 0x82, 0x00, 0x61, 'A',
        0x81, 0x82, 0x07, 0x81, 0x82, 0x82, 0x00, 0x61, 'a', 0x83, 0x03,
        0x82, 0x0a, 0x00, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x0a, 0x00,
        0x82, 0x0a, 0x03,
    };
    struct state invalid_record = record_state;
    memcpy(invalid_record.families, invalid_record_family,
           sizeof(invalid_record_family));
    invalid_record.family_size = sizeof(invalid_record_family);
    invalid_record.family_count = 1;
    if (step(&invalid_record, 1, record_row, &size) != 4 ||
        size != 1 || output[0] != 8)
        return 45;
    struct state inline_state = record_state;
    static const char inline_row[] =
        "Inline = #{ Wrap (v : &{ a : Nat; b : Nat; }); };";
    static const char inline_pick[] =
        "pickInline = \\ (r : Inline) -> Nat = ^ r { Wrap v => v.b; };";
    static const char inline_call[] =
        "pickInline (Inline.Wrap (&{ a = 1; b = 7; }))";
    static const char inline_source[] =
        "\1\1n\1lNat=.n;"
        "Binder = &{ first : Nat; a : Nat; };"
        "Inner = &{ pad : Nat; b : Binder; };"
        "Inline = #{ Wrap (v : &{ a : Nat; b : Nat; }); };"
        "pickInline = \\ (r : Inline) -> Nat = ^ r { Wrap v => v.b; };"
        "pickInline";
    if (step(&inline_state, 1,
             "Bad = #{ Wrap (v : &{ child : Bad; }); };", &size) != 4 ||
        size != 1 || output[0] != 2)
        return 71;
    if (step(&inline_state, 1,
             "Bad = #{ Wrap (f : Nat -> &{ a : Nat; }); };", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 72;
    if (step(&inline_state, 1,
             "Bad = #{ Wrap (a : Nat) (v : &{ b : a; }); };", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 73;
    if (step(&inline_state, 1,
             "Bad = #{ Wrap (v : &{ a : Nat; b : a; }); };", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 74;
    if (step(&inline_state, 1,
             "Bad = #{ Wrap (v : &{ a = 0; }); };", &size) != 4 ||
        size != 1 || output[0] != 7)
        return 75;
    if (definition(&inline_state, inline_row, "Inline") != 0 ||
        inline_state.family_count != 1 ||
        definition(&inline_state, inline_pick, "pickInline") != 0)
        return 41;
    struct state inline_call_state = inline_state;
    if (step(&inline_call_state, 0, inline_call, &size) != 0 ||
        step(&inline_state, 0, "pickInline", &size) != 0 ||
        dependentSourceCheck((const uint8_t *)inline_source,
                             sizeof(inline_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 41;
    if (argc == 2 && strcmp(argv[1], "emit-inline") == 0 &&
        fwrite(output, 1, size, stdout) != size)
        return 47;
    if (definition(&record_state, record_row, "Row") != 0 ||
        record_state.family_count != 1 ||
        step(&record_state, 1,
             "bad = \\ (r : Row) -> Nat = ^ r { Wrap v => v.b.missing; };",
             &size) != 4 || size != 1 || output[0] != 7 ||
        definition(&record_state, record_pick, "pick") != 0 ||
        step(&record_state, 0, record_call, &size) != 0 ||
        step(&record_state, 0, record_final, &size) != 0)
        return 42;
    if (dependentSourceCheck((const uint8_t *)record_source,
                             sizeof(record_source) - 1, 8192, whole,
                             sizeof(whole), &expected_size, scratch,
                             SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 43;
    if (argc == 2 && strcmp(argv[1], "emit-record") == 0 &&
        fwrite(output, 1, size, stdout) != size)
        return 44;
    static const char seed_select[] =
        "&{ Bool; List; Result; } = .seed.core;";
    static const char seed_value[] = "v = Bool.True;";
    static const char seed_full[] =
        "&{ Bool; List; Result; } = .seed.core;v = Bool.True;v";
    static const char *const selected_names[] = {"Result", "List", "Bool"};
    static const char *const value_name[] = {"v"};
    struct state seed_state = {
        .profile = 3, .cursor = UINT64_C(0xfffffffd)
    };
    if (seed_definition(&seed_state, seed_select, selected_names, 3) != 0)
        return 60;
    if (step(&seed_state, 7, "&{ U8; U8; } = .seed.machine;", &size) != 4 ||
        size != 1 || output[0] != 6 ||
        step(&seed_state, 8, "&{ U8; } = .seed.machine;", &size) != 4 ||
        size != 1 || output[0] != 1)
        return 65;
    if (step(&seed_state, 7, "&{ Bool; } = .seed.core;", &size) != 4 ||
        size != 1 || output[0] != 6)
        return 61;
    if (seed_definition(&seed_state, seed_value, value_name, 1) != 0)
        return 62;
    if (step(&seed_state, 8, "v", &size) != 0)
        return 63;
    uint8_t root_input[sizeof(seed_full) + 6];
    root_input[0] = 0;
    root_input[1] = 4;
    memcpy(root_input + 2, "seed", 4);
    memcpy(root_input + 6, seed_full, sizeof(seed_full) - 1);
    if (rootSourceCheck(root_input, 6 + sizeof(seed_full) - 1, 8192,
                        whole, sizeof(whole), &expected_size, scratch,
                        SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 64;
    static const char machine_select[] =
        "\n&{ U8; U64; } = .seed.machine;";
    static const char machine_full[] =
        "\n&{ U8; U64; } = .seed.machine;U64";
    static const char *const machine_names[] = {"U64", "U8"};
    struct state leading_space = {
        .profile = 3, .cursor = UINT64_C(0xfffffffd)
    };
    if (seed_definition(&leading_space, machine_select,
                        machine_names, 2) != 0 ||
        step(&leading_space, 8, "U64", &size) != 0)
        return 67;
    uint8_t machine_input[sizeof(machine_full) + 6];
    machine_input[0] = 0;
    machine_input[1] = 4;
    memcpy(machine_input + 2, "seed", 4);
    memcpy(machine_input + 6, machine_full, sizeof(machine_full) - 1);
    if (rootSourceCheck(machine_input, sizeof(machine_full) + 5, 8192,
                        whole, sizeof(whole), &expected_size, scratch,
                        SCRATCH_WORDS) != 0 ||
        size != expected_size || memcmp(output, whole, size) != 0)
        return 68;
    static const char long_suffix[] = "=.seed.core;";
    char long_name[256 + sizeof(long_suffix)];
    memset(long_name, 'a', 256);
    memcpy(long_name + 256, long_suffix, sizeof(long_suffix));
    struct state seed_empty = {.profile = 3};
    if (step(&seed_empty, 7, long_name, &size) != 4 ||
        size != 1 || output[0] != 2)
        return 66;
    return 0;
}
