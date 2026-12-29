// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#ifdef SIGMAL_PROOF_OUTPUT
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#endif

extern int unitStore(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                     uint64_t *, size_t);
extern int tokenReplay(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
#if defined(SIGMAL_PROOF_OUTPUT) || defined(SIGMAL_WASM)
extern int unitLogProof(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                        uint64_t *, size_t);
#endif

enum {
    SCRATCH_WORDS = 524288,
    MAX_DEFINITIONS = 512,
    MAX_SOURCE = 8192,
    MAX_TOKENS = 17 * (4 * MAX_DEFINITIONS + 2),
    ROW_BYTES = 64,
    STATE_BYTES = 136,
    PREFIX_BYTES = 1 + STATE_BYTES,
    MAX_LOG = ROW_BYTES * MAX_DEFINITIONS
};
static uint64_t scratch[SCRATCH_WORDS + 1];
static uint64_t scan_scratch[32768];
static uint8_t source[MAX_SOURCE], tokens[MAX_TOKENS], log_rows[MAX_LOG];
static uint8_t input[256], output[256];
static const struct {
    const char *text;
    uint64_t value;
} distinct_literals[] = {
    {"0", 0}, {"23", 23}, {"24", 24}, {"255", 255},
    {"256", 256}, {"65535", 65535}, {"65536", 65536},
    {"4294967295", UINT64_C(4294967295)},
    {"4294967296", UINT64_C(4294967296)},
    {"18446744073709551615", UINT64_MAX},
    {"100", 100}, {"101", 101}, {"102", 102}, {"103", 103},
    {"104", 104}, {"105", 105}, {"106", 106}, {"107", 107},
    {"108", 108}, {"109", 109}, {"110", 110}, {"111", 111},
    {"112", 112}, {"113", 113}, {"114", 114},
};
#ifdef SIGMAL_PROOF_OUTPUT
static size_t last_source_len;
static uint8_t last_completion[25];
#endif

static void copy_bytes(uint8_t *target, const uint8_t *source_bytes,
                       size_t count) {
    for (size_t i = 0; i < count; ++i)
        target[i] = source_bytes[i];
}

static void fill_bytes(uint8_t *target, uint8_t byte, size_t count) {
    for (size_t i = 0; i < count; ++i)
        target[i] = byte;
}

static int equal_bytes(const uint8_t *left, const uint8_t *right,
                       size_t count) {
    for (size_t i = 0; i < count; ++i)
        if (left[i] != right[i])
            return 0;
    return 1;
}

// DECISION(2026-12-30): Store each checked term in its name row and retry writes at that offset. Why: a lost reply cannot split two logs. Rejected: a separate proof log (partial commits can diverge).
static int write_row(uint64_t offset, const uint8_t *row, size_t *length) {
    if (offset > MAX_LOG - ROW_BYTES)
        return 1;
    if (offset == *length) {
        copy_bytes(log_rows + *length, row, ROW_BYTES);
        *length += ROW_BYTES;
        return 0;
    }
    return offset + ROW_BYTES == *length &&
           equal_bytes(log_rows + (size_t)offset, row, ROW_BYTES) ? 0 : 1;
}

static uint64_t word(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static void put_word(uint8_t *bytes, uint64_t value) {
    for (unsigned i = 0; i < 8; ++i)
        bytes[i] = (uint8_t)(value >> (8 * i));
}

static void token(size_t index, uint8_t kind, uint64_t first, uint64_t end) {
    uint8_t *bytes = tokens + 17 * index;
    bytes[0] = kind;
    put_word(bytes + 1, first);
    put_word(bytes + 9, end);
}

static size_t name(unsigned index, int long_names, uint8_t *bytes) {
    if (long_names < 0) {
        bytes[0] = '+';
        return 1;
    }
    if (long_names == 2) {
        static const char *spellings[] = {
            "abcdefgh", "abcdefghi", "abcdefghj"
        };
        const char *spelling = spellings[index % 3];
        size_t length = index % 3 == 0 ? 8 : 9;
        copy_bytes(bytes, (const uint8_t *)spelling, length);
        return length;
    }
    if (long_names) {
        fill_bytes(bytes, 'a', 72);
        bytes[72] = index == 1 ? '2' : '1';
        return 73;
    }
    bytes[0] = 'v';
    bytes[1] = (uint8_t)('0' + (index / 100) % 10);
    bytes[2] = (uint8_t)('0' + (index / 10) % 10);
    bytes[3] = (uint8_t)('0' + index % 10);
    return 4;
}

static int scan_source(size_t source_len, uint64_t source_base,
                       size_t expected_tokens) {
    uint8_t state[18] = {0};
    uint8_t frame[18 + 1 + 13], result[4096];
    size_t seen = 0;
    put_word(state, source_base);
    put_word(state + 8, source_base);
    for (size_t pos = 0; pos <= source_len;) {
        size_t count = source_len - pos < 13 ? source_len - pos : 13;
        copy_bytes(frame, state, sizeof state);
        frame[18] = pos == source_len ? 0 : 1;
        if (count)
            copy_bytes(frame + 19, source + pos, count);
        size_t result_len = 0;
        int status = tokenReplay(frame, 19 + count, result, sizeof result,
                                 &result_len, scan_scratch, 32768);
        if (status != 0 || result_len < 18 || (result_len - 18) % 17 != 0 ||
            result_len - 18 > expected_tokens - seen ||
            !equal_bytes(result + 18, tokens + seen, result_len - 18))
            return 1;
        copy_bytes(state, result, sizeof state);
        copy_bytes(tokens + seen, result + 18, result_len - 18);
        seen += result_len - 18;
        if (pos == source_len)
            return seen != expected_tokens;
        pos += count;
    }
    return 1;
}

static int build_literal(unsigned definitions, int duplicate, int long_names,
                         int final_expr, uint64_t source_base,
                         const char *literal, int references,
                         size_t *source_len) {
    if (definitions > MAX_DEFINITIONS)
        return 1;
    size_t length = 0;
    for (unsigned i = 0; i < definitions; ++i) {
        const char *item_literal = literal ? literal :
            distinct_literals[i % (sizeof distinct_literals /
                                   sizeof distinct_literals[0])].text;
        int is_reference = references &&
            (i != 0 || references == 3 || references == 4);
        unsigned referenced = references == 3 ? i : references == 4 ? i + 1 :
            references == 5 ? 999 :
            references == 2 && i + 1 == definitions ? 0 : i - 1;
        unsigned selected = duplicate >= 0 && i + 1 == definitions ?
                            (unsigned)duplicate : i;
        uint8_t spelling[73];
        size_t name_len = name(selected, long_names, spelling);
        size_t literal_len = 0;
        if (is_reference)
            literal_len = name(referenced, long_names, spelling);
        else
            while (item_literal[literal_len] != '\0')
                ++literal_len;
        if (literal_len > MAX_SOURCE)
            return 2;
        size_t item_len = name_len + (long_names < 0 ? 1 : 0) +
                          2 + literal_len;
        if (item_len > MAX_SOURCE - length)
            return 2;
        size_t count = name(selected, long_names, source + length);
        uint64_t first = source_base + length;
        token(4 * i, long_names < 0 ? 3 : 1, first, first + count);
        length += count;
        if (long_names < 0)
            source[length++] = ' ';
        uint64_t after_name = source_base + length;
        source[length++] = '=';
        token(4 * i + 1, 61, after_name, after_name + 1);
        if (is_reference)
            name(referenced, long_names, source + length);
        else
            copy_bytes(source + length, (const uint8_t *)item_literal,
                       literal_len);
        length += literal_len;
        token(4 * i + 2, is_reference ? (long_names < 0 ? 3 : 1) : 2,
              after_name + 1, after_name + 1 + literal_len);
        source[length++] = ';';
        token(4 * i + 3, 59, after_name + 1 + literal_len,
              after_name + 2 + literal_len);
    }
    if (final_expr) {
        const char *spelling = final_expr == 2 ?
            literal ? literal : "1" : "v000";
        size_t final_len = 0;
        uint8_t final_name[73];
        if (final_expr == 3) {
            if (definitions == 0)
                return 3;
            final_len = name(definitions - 1, long_names, final_name);
        } else {
            while (spelling[final_len] != '\0')
                ++final_len;
        }
        if (length + final_len > MAX_SOURCE)
            return 3;
        size_t first = length;
        copy_bytes(source + length, final_expr == 3 ? final_name :
                   (const uint8_t *)spelling, final_len);
        length += final_len;
        token(4 * definitions, final_expr == 2 ? 2 :
              long_names < 0 && final_expr == 3 ? 3 : 1,
              source_base + first, source_base + length);
    }
    token(4 * definitions + (final_expr != 0), 5, source_base + length,
          source_base + length);
    *source_len = length;
    return scan_source(length, source_base,
                       17 * (4 * definitions + (final_expr != 0) + 1));
}

static int build(unsigned definitions, int duplicate, int long_names,
                 int final_expr, uint64_t source_base, size_t *source_len) {
    return build_literal(definitions, duplicate, long_names, final_expr,
                         source_base, "1", 0, source_len);
}

static int source_read(uint64_t base, size_t source_len, uint64_t offset,
                       size_t size, const uint8_t **data) {
    if (offset < base || offset - base > source_len ||
        size > source_len - (size_t)(offset - base))
        return 1;
    *data = source + (size_t)(offset - base);
    return 0;
}

static int run_literal(unsigned definitions, int duplicate, int long_names,
                       int final_expr, uint64_t source_base,
                       const char *literal, uint64_t expected,
                       uint8_t expected_error, int references) {
    size_t source_len;
    if (build_literal(definitions, duplicate, long_names, final_expr,
                      source_base, literal, references, &source_len))
        return 10;
#ifdef SIGMAL_PROOF_OUTPUT
    last_source_len = source_len;
#endif
    size_t token_len = 17 * (4 * definitions + (final_expr != 0) + 1);
    size_t log_len = 0;
    input[0] = 0;
    put_word(input + 1, source_base);
    put_word(input + 9, source_base + token_len);
    put_word(input + 17, source_base + source_len);
    size_t input_len = 25;
    scratch[SCRATCH_WORDS] = UINT64_C(0x123456789abcdef0);
    for (unsigned step = 0; step < definitions * (2 * definitions + 20) + 100;
         ++step) {
        size_t output_len = 0;
        int status = unitStore(input, input_len, output, sizeof output,
                               &output_len, scratch, SCRATCH_WORDS);
        if (scratch[SCRATCH_WORDS] != UINT64_C(0x123456789abcdef0))
            return 11;
        if (status == 4)
            return ((expected_error != 0 && output_len == 1 &&
                     output[0] == expected_error &&
                     log_len == (final_expr ? definitions :
                                 references == 5 ? definitions - 1 : 0) *
                                ROW_BYTES) ||
                    (duplicate >= 0 && output_len == 1 && output[0] == 6 &&
                     log_len == (definitions - 1) * ROW_BYTES)) ? 0 : 12;
        if (status != 0)
            return 13 + status;
        if (output_len == 25 && output[0] == 8) {
            if (expected_error != 0 || duplicate >= 0 ||
                word(output + 1) != log_len ||
                log_len != definitions * ROW_BYTES ||
                word(output + 9) != (final_expr == 0 ? 2U :
                                    final_expr == 2 ? 0U : 1U) ||
                word(output + 17) != (final_expr == 1 ? 0U :
                                     final_expr == 3 ? definitions - 1U :
                                     final_expr == 2 ? expected : 0U))
                return 18;
#ifdef SIGMAL_PROOF_OUTPUT
            copy_bytes(last_completion, output, sizeof last_completion);
#endif
            return 0;
        }
        if (output_len < PREFIX_BYTES || output_len > sizeof output)
            return 19;
        const uint8_t phase = output[0];
        const uint8_t *state = output + 1;
        uint64_t token_pos = word(state);
        uint64_t token_end = word(state + 8);
        uint64_t log_end = word(state + 24);
        uint64_t first = word(state + 32);
        uint64_t end = word(state + 40);
        uint64_t mode = word(state + 128);
        if (mode == 2) {
            first = word(state + 96);
            end = word(state + 104);
        }
        uint64_t scan = word(state + 56);
        uint64_t prior_first = word(state + 64);
        uint64_t compared = word(state + 80);
        const uint8_t *data = NULL;
        size_t size = 0;
        if (phase == 1) {
            size = token_end - token_pos == 17 ? 17 :
                   token_end - token_pos == 34 ? 34 : 68;
            if (token_pos < source_base || token_pos - source_base > token_len ||
                size > token_len - (size_t)(token_pos - source_base))
                return 20;
            data = tokens + (size_t)(token_pos - source_base);
        } else if (phase == 2) {
            size = end - first < 8 ? (size_t)(end - first) : 8;
            if (source_read(source_base, source_len, first, size, &data))
                return 21;
        } else if (phase == 3) {
            size = ROW_BYTES;
            if (scan > log_len || size > log_len - (size_t)scan)
                return 22;
            data = log_rows + scan;
        } else if (phase == 4 || phase == 5) {
            uint64_t remaining = end - first - compared;
            size = remaining < 32 ? (size_t)remaining : 32;
            uint64_t offset = (phase == 4 ? first : prior_first) + compared;
            if (source_read(source_base, source_len, offset, size, &data))
                return 23;
        } else if (phase == 6) {
            size_t index = (size_t)(log_end / ROW_BYTES);
            int is_reference = references &&
                (index != 0 || references == 3 || references == 4);
            uint64_t wanted = is_reference ?
                (references == 3 ? index : references == 4 ? index + 1 :
                 references == 5 ? 999 :
                 references == 2 && index + 1 == definitions ? 0 : index - 1) :
                literal ? expected :
                distinct_literals[(log_end / ROW_BYTES) %
                    (sizeof distinct_literals /
                     sizeof distinct_literals[0])].value;
            if (output_len != PREFIX_BYTES + ROW_BYTES ||
                word(output + PREFIX_BYTES + 24) != (uint64_t)is_reference ||
                word(output + PREFIX_BYTES + 32) != wanted)
                return 24;
            if (write_row(log_end, output + PREFIX_BYTES, &log_len) ||
                (log_end == 0 &&
                 write_row(log_end, output + PREFIX_BYTES, &log_len)))
                return 24;
        } else if (phase == 7) {
            uint64_t digit_at = word(state + 96);
            uint64_t digit_end = word(state + 104);
            if (digit_end <= digit_at)
                return 28;
            uint64_t remaining = digit_end - digit_at;
            size = remaining < 32 ? (size_t)remaining : 32;
            if (source_read(source_base, source_len, digit_at, size, &data))
                return 29;
        } else {
            return 25;
        }
        if (output_len + 1 + size > sizeof input)
            return 26;
        copy_bytes(input, output, output_len);
        input[output_len] = 0;
        if (size)
            copy_bytes(input + output_len + 1, data, size);
        input_len = output_len + 1 + size;
    }
    return 27;
}

static int run(unsigned definitions, int duplicate, int long_names,
               int final_expr, uint64_t source_base) {
    return run_literal(definitions, duplicate, long_names, final_expr,
                       source_base, "1", 1, 0, 0);
}

static int check_retries(void) {
    size_t source_len;
    if (build(1, -1, 0, 0, 0, &source_len))
        return 1;
    input[0] = 0;
    put_word(input + 1, 0);
    put_word(input + 9, 85);
    put_word(input + 17, source_len);
    fill_bytes(output, 0xa5, sizeof output);
    size_t output_len = 0;
    if (unitStore(input, 25, output, STATE_BYTES, &output_len,
                  scratch, SCRATCH_WORDS) != 3 || output_len != PREFIX_BYTES)
        return 2;
    for (size_t i = 0; i < STATE_BYTES; ++i)
        if (output[i] != 0xa5)
            return 3;
    if (unitStore(input, 25, output, sizeof output, &output_len,
                  scratch, SCRATCH_WORDS) != 0 || output_len != PREFIX_BYTES ||
        output[0] != 1)
        return 4;
    copy_bytes(input, output, output_len);
    input[output_len] = 1;
    size_t failed_len = 0;
    if (unitStore(input, output_len + 1, output, sizeof output,
                  &failed_len, scratch, SCRATCH_WORDS) != 4 ||
        failed_len != 1 || output[0] != 251)
        return 5;
    input[output_len] = 0;
    copy_bytes(input + output_len + 1, tokens, 68);
    if (unitStore(input, output_len + 69, output, sizeof output,
                  &failed_len, scratch, SCRATCH_WORDS) != 0 ||
        failed_len != PREFIX_BYTES || output[0] != 7)
        return 6;
    copy_bytes(input, output, failed_len);
    input[failed_len] = 0;
    input[failed_len + 1] = 'x';
    if (unitStore(input, failed_len + 2, output, sizeof output,
                  &output_len, scratch, SCRATCH_WORDS) != 4 ||
        output_len != 1 || output[0] != 1)
        return 7;
    if (unitStore(input, failed_len + 1, output, sizeof output,
                  &output_len, scratch, SCRATCH_WORDS) != 4 ||
        output_len != 1 || output[0] != 253)
        return 8;
    input[failed_len] = 1;
    if (unitStore(input, failed_len + 1, output, sizeof output,
                  &output_len, scratch, SCRATCH_WORDS) != 4 ||
        output_len != 1 || output[0] != 251)
        return 9;
    input[failed_len] = 0;
    input[failed_len + 1] = '1';
    if (unitStore(input, failed_len + 2, output, sizeof output,
                  &output_len, scratch, SCRATCH_WORDS) != 0 ||
        output_len != PREFIX_BYTES || output[0] != 2)
        return 10;
    return 0;
}

int check_unit_store(void) {
    if (check_retries() != 0)
        return 11;
    if (run(0, -1, 0, 0, 0) != 0)
        return 12;
    if (run(1, -1, 0, 0, 0) != 0)
        return 1;
    if (run(32, -1, 0, 0, 0) != 0)
        return 2;
    if (run(50, -1, 0, 0, 0) != 0)
        return 3;
#ifndef SIGMAL_WASM
    if (run(512, -1, 0, 0, 0) != 0)
        return 4;
#endif
    if (run(33, 0, 0, 0, 0) != 0)
        return 5;
    if (run(33, 16, 0, 0, 0) != 0)
        return 6;
    if (run(33, 31, 0, 0, 0) != 0)
        return 7;
    if (run(2, -1, 1, 0, 0) != 0)
        return 8;
    if (run(3, 0, 1, 0, 0) != 0)
        return 9;
    if (run(3, 0, 1, 0, UINT64_C(0xffffffff)) != 0)
        return 10;
    if (run(1, -1, 0, 1, 0) != 0)
        return 13;
    if (run(25, -1, 0, 1, 0) != 0)
        return 45;
    if (run_literal(25, -1, 0, 3, 0, "1", 1, 0, 0) != 0 ||
        run_literal(1, -1, -1, 3, 0, "1", 1, 0, 0) != 0 ||
        run_literal(2, -1, 1, 3, 0, "1", 1, 0, 0) != 0)
        return 43;
    if (run_literal(2, -1, 1, 1, 0, "1", 1, 5, 0) != 0)
        return 46;
    if (run_literal(0, -1, 0, 1, 0, "1", 1, 5, 0) != 0 ||
        run_literal(0, -1, 0, 2, 0, "18446744073709551615",
                    UINT64_MAX, 0, 0) != 0)
        return 42;
    if (run_literal(0, -1, 0, 2, 0, "18446744073709551616",
                    0, 2, 0) != 0 ||
        run(1, -1, 0, 1, UINT64_C(0x100000000)) != 0)
        return 44;
    if (run(1, -1, -1, 0, 0) != 0)
        return 14;
    static const struct {
        const char *text;
        uint64_t value;
        uint8_t error;
    } numerals[] = {
        {"0", 0, 0}, {"23", 23, 0}, {"24", 24, 0},
        {"255", 255, 0}, {"256", 256, 0},
        {"65535", 65535, 0}, {"65536", 65536, 0},
        {"4294967295", UINT64_C(4294967295), 0},
        {"4294967296", UINT64_C(4294967296), 0},
        {"18446744073709551615", UINT64_MAX, 0},
        {"18446744073709551616", 0, 2},
        {"00000000000000000000000000000000000000001", 1, 0},
    };
    for (size_t i = 0; i < sizeof numerals / sizeof numerals[0]; ++i)
        if (run_literal(1, -1, 0, 0, 0, numerals[i].text,
                        numerals[i].value, numerals[i].error, 0) != 0)
            return 15 + (int)i;
    char edge[34];
    for (size_t i = 0; i < 33; ++i)
        edge[i] = '0';
    edge[31] = '1';
    edge[32] = '\0';
    if (run_literal(1, -1, 0, 0, 0, edge, 1, 0, 0) != 0)
        return 30;
    edge[31] = '0';
    edge[32] = '1';
    edge[33] = '\0';
    if (run_literal(1, -1, 0, 0, 0, edge, 1, 0, 0) != 0)
        return 31;
    char overflow[53];
    for (size_t i = 0; i < 32; ++i)
        overflow[i] = '0';
    const char *past_u64 = "18446744073709551616";
    for (size_t i = 0; i < 20; ++i)
        overflow[32 + i] = past_u64[i];
    overflow[52] = '\0';
    if (run_literal(1, -1, 0, 0, 0, overflow, 0, 2, 0) != 0)
        return 32;
    if (run_literal(2, -1, 0, 0, 0, "1", 1, 0, 1) != 0)
        return 33;
    if (run_literal(3, -1, 0, 0, 0, "1", 1, 0, 2) != 0)
        return 34;
    if (run_literal(2, -1, 1, 0, 0, "1", 1, 0, 1) != 0)
        return 35;
    if (run_literal(3, -1, 2, 0, 0, "1", 1, 0, 1) != 0)
        return 40;
    if (run_literal(2, -1, 0, 0, UINT64_C(0x100000000),
                    "1", 1, 0, 1) != 0)
        return 36;
    if (run_literal(1, -1, 0, 0, 0, "1", 1, 5, 3) != 0)
        return 37;
    if (run_literal(2, -1, 0, 0, 0, "1", 1, 5, 4) != 0)
        return 38;
    if (run_literal(2, -1, 0, 0, 0, "1", 1, 5, 5) != 0)
        return 41;
    if (run_literal(2, 0, 0, 0, 0, "1", 1, 0, 1) != 0)
        return 39;
    return 0;
}

#ifdef SIGMAL_WASM
static uint64_t wasm_proof_scratch[65536];

int check_unit_log_proof(void) {
    static const uint8_t suffix[] = {
        0x82, 10, 1, 0x83, 11, 1, 0x82, 0, 0x64, 'u', 'n', 'i', 't'
    };
    uint8_t start[26] = {0, 8}, step[1 + 40 + 1 + ROW_BYTES] = {0};
    uint8_t result[256];
    size_t length = 0;
    put_word(start + 2, 2 * ROW_BYTES);
    put_word(start + 10, 2);
    if (unitLogProof(start, sizeof start, result, sizeof result, &length,
                     wasm_proof_scratch, 65536) != 0 ||
        length < 49 || result[0] != 1 || word(result + 1) != 0 ||
        word(result + 9) != 2 * ROW_BYTES || word(result + 25) != 0)
        return 1;
    uint64_t next_out = word(result + 17);
    step[0] = 1;
    copy_bytes(step + 1, result + 1, 24);
    copy_bytes(step + 25, result + 33, 16);
    step[41] = 0;
    put_word(step + 42, 0);
    put_word(step + 50, 4);
    put_word(step + 58, 0);
    put_word(step + 74, 1);
    if (unitLogProof(step, sizeof step, result, sizeof result, &length,
                     wasm_proof_scratch, 65536) != 0 ||
        length <= 49 || result[0] != 1 ||
        word(result + 25) != next_out || result[49] != 0x82)
        return 2;
    next_out = word(result + 17);
    copy_bytes(step + 1, result + 1, 24);
    put_word(step + 42, 5);
    put_word(step + 50, 9);
    put_word(step + 66, 1);
    put_word(step + 74, 0);
    if (unitLogProof(step, sizeof step, result, sizeof result, &length,
                     wasm_proof_scratch, 65536) != 0 ||
        length < 49 + sizeof suffix || result[0] != 2 ||
        word(result + 25) != next_out || result[49] != 0x82 ||
        !equal_bytes(result + length - sizeof suffix, suffix, sizeof suffix))
        return 3;
    return 0;
}
#endif

#ifdef SIGMAL_PROOF_OUTPUT
static uint64_t proof_scratch[65536];
static uint8_t proof_bytes[32768];

static int emit_proof(unsigned definitions, size_t *proof_len) {
    uint8_t frame[1 + 40 + 1 + ROW_BYTES];
    uint8_t result[256];
    size_t frame_len = 26, written = 0;
    frame[0] = 0;
    copy_bytes(frame + 1, last_completion, sizeof last_completion);
    for (unsigned step = 0; step <= definitions; ++step) {
        size_t result_len = 0;
        if (unitLogProof(frame, frame_len, result, sizeof result,
                         &result_len, proof_scratch, 65536) != 0 ||
            result_len < 49)
            return 1;
        uint8_t phase = result[0];
        uint64_t at = word(result + 1), end = word(result + 9);
        uint64_t next_out = word(result + 17), write_at = word(result + 25);
        size_t chunk_len = result_len - 49;
        if (end != (uint64_t)definitions * ROW_BYTES ||
            write_at != written || next_out < write_at ||
            next_out - write_at != chunk_len ||
            next_out > sizeof proof_bytes)
            return 2;
        copy_bytes(proof_bytes + written, result + 49, chunk_len);
        written = (size_t)next_out;
        if (phase == 2) {
            if (at != end)
                return 3;
            *proof_len = written;
            return 0;
        }
        if (phase != 1 || at > end || end - at < ROW_BYTES)
            return 4;
        frame[0] = 1;
        put_word(frame + 1, at);
        put_word(frame + 9, end);
        put_word(frame + 17, next_out);
        copy_bytes(frame + 25, last_completion + 9, 16);
        frame[41] = 0;
        copy_bytes(frame + 42, log_rows + (size_t)at, ROW_BYTES);
        frame_len = sizeof frame;
    }
    return 5;
}

static int check_proof_retries(void) {
    uint8_t frame[1 + 40 + 1 + ROW_BYTES] = {0};
    uint8_t result[256], again[256];
    size_t length = 0, again_len = 0;
    frame[1] = 8;
    put_word(frame + 2, 33);
    if (unitLogProof(frame, 26, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 6;
    frame[1] = 0;
    put_word(frame + 1, ROW_BYTES);
    if (unitLogProof(frame, 9, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 253)
        return 7;
    frame[1] = 8;
    put_word(frame + 2, ROW_BYTES);
    put_word(frame + 10, 2);
    if (unitLogProof(frame, 10, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 253)
        return 15;
    put_word(frame + 10, 3);
    if (unitLogProof(frame, 26, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 16;
    put_word(frame + 10, 1);
    put_word(frame + 18, 1);
    if (unitLogProof(frame, 26, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 17;
    put_word(frame + 10, 2);
    if (unitLogProof(frame, 26, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 18;
    put_word(frame + 18, 0);
    fill_bytes(result, 0xa5, sizeof result);
    if (unitLogProof(frame, 26, result, 48, &length,
                     proof_scratch, 65536) != 3 || length <= 32)
        return 1;
    for (size_t i = 0; i < 32; ++i)
        if (result[i] != 0xa5)
            return 2;
    if (unitLogProof(frame, 26, result, sizeof result, &length,
                     proof_scratch, 65536) != 0 ||
        length < 49 || result[0] != 1)
        return 3;
    frame[0] = 1;
    copy_bytes(frame + 1, result + 1, 24);
    copy_bytes(frame + 25, result + 33, 16);
    frame[41] = 1;
    if (unitLogProof(frame, 42, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 251)
        return 4;
    frame[41] = 0;
    copy_bytes(frame + 42, log_rows, ROW_BYTES);
    put_word(frame + 25, 3);
    if (unitLogProof(frame, sizeof frame, again, sizeof again,
                     &again_len, proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 19;
    put_word(frame + 25, 2);
    if (unitLogProof(frame, sizeof frame - 1, again, sizeof again,
                     &again_len, proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 253)
        return 8;
    frame[1] = 1;
    if (unitLogProof(frame, sizeof frame, again, sizeof again,
                     &again_len, proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 253)
        return 9;
    frame[1] = 0;
    put_word(frame + 17, UINT64_MAX);
    if (unitLogProof(frame, sizeof frame, again, sizeof again,
                     &again_len, proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 3)
        return 10;
    copy_bytes(frame + 17, result + 17, 8);
    put_word(frame + 50, word(frame + 42));
    if (unitLogProof(frame, sizeof frame, again, sizeof again,
                     &again_len, proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 11;
    copy_bytes(frame + 50, log_rows + 8, 8);
    if (unitLogProof(frame, sizeof frame, result, sizeof result, &length,
                     proof_scratch, 65536) != 0 || result[0] != 2 ||
        unitLogProof(frame, sizeof frame, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 0 ||
        again_len != length || !equal_bytes(result, again, length))
        return 5;
    put_word(frame + 66, 1);
    put_word(frame + 74, 0);
    if (unitLogProof(frame, sizeof frame, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 12;
    put_word(frame + 66, 2);
    if (unitLogProof(frame, sizeof frame, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 1)
        return 14;
    copy_bytes(frame + 42, log_rows, ROW_BYTES);
    frame[82] = 1;
    if (unitLogProof(frame, sizeof frame, again, sizeof again, &again_len,
                     proof_scratch, 65536) != 4 ||
        again_len != 1 || again[0] != 253)
        return 13;
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4)
        return 1;
    char *end;
    unsigned long count = strtoul(argv[2], &end, 10);
    if (*end != '\0' || count > MAX_DEFINITIONS)
        return 1;
    const char *literal = argc == 4 ? argv[3] : "1";
    int references = 0, long_names = 0, final_expr = 0;
    uint64_t parsed = 1;
    if (literal[0] == '\0')
        return 1;
    if (literal[0] == 'd' && literal[1] == '\0') {
        literal = NULL;
    } else if (literal[1] == '\0' &&
               (literal[0] == 'a' || literal[0] == 'n' ||
                literal[0] == 'z')) {
        final_expr = literal[0] == 'a' ? 1 :
                     literal[0] == 'n' ? 2 : 3;
        literal = "1";
    } else if (literal[1] == '\0' &&
               (literal[0] == 'r' || literal[0] == 'f' ||
                literal[0] == 'l' || literal[0] == 'v')) {
        references = literal[0] == 'f' ? 2 : 1;
        long_names = literal[0] == 'v' ? 2 : literal[0] == 'l' ? 1 : 0;
        literal = "1";
    } else {
        errno = 0;
        parsed = (uint64_t)strtoull(literal, &end, 10);
        if (errno != 0 || *end != '\0')
            return 1;
    }
    if (run_literal((unsigned)count, -1, long_names, final_expr, 0,
                    literal, parsed, 0, references) != 0)
        return 2;
    if (count != 0 && check_proof_retries() != 0)
        return 6;
    if (argv[1][0] == 's' && argv[1][1] == '\0')
        return fwrite(source, 1, last_source_len, stdout) ==
               last_source_len ? 0 : 3;
    if ((argv[1][0] == 'p' || argv[1][0] == 'm') &&
        argv[1][1] == '\0') {
        if (argv[1][0] == 'm') {
            if (count == 0)
                return 1;
            log_rows[32] ^= 1;
        }
        size_t proof_len = 0;
        if (emit_proof((unsigned)count, &proof_len) != 0)
            return 4;
        return fwrite(proof_bytes, 1, proof_len, stdout) == proof_len ? 0 : 5;
    }
    return 1;
}
#elif !defined(SIGMAL_WASM)
int main(void) { return check_unit_store(); }
#endif
