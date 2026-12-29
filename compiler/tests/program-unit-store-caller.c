// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int unitStore(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                     uint64_t *, size_t);
extern int tokenReplay(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);

enum {
    SCRATCH_WORDS = 524288,
    MAX_DEFINITIONS = 512,
    MAX_SOURCE = 8192,
    MAX_TOKENS = 17 * (4 * MAX_DEFINITIONS + 2),
    MAX_LOG = 24 * MAX_DEFINITIONS
};
static uint64_t scratch[SCRATCH_WORDS + 1];
static uint64_t scan_scratch[32768];
static uint8_t source[MAX_SOURCE], tokens[MAX_TOKENS], log_rows[MAX_LOG];
static uint8_t input[256], output[256];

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

static int build(unsigned definitions, int duplicate, int long_names,
                 int final_expr,
                 uint64_t source_base, size_t *source_len) {
    if (definitions > MAX_DEFINITIONS)
        return 1;
    size_t length = 0;
    for (unsigned i = 0; i < definitions; ++i) {
        unsigned selected = duplicate >= 0 && i + 1 == definitions ?
                            (unsigned)duplicate : i;
        if (length + (long_names ? 76 : 7) > MAX_SOURCE)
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
        source[length++] = '1';
        token(4 * i + 2, 2, after_name + 1, after_name + 2);
        source[length++] = ';';
        token(4 * i + 3, 59, after_name + 2, after_name + 3);
    }
    if (final_expr) {
        if (length + 4 > MAX_SOURCE)
            return 3;
        size_t first = length;
        source[length++] = 'v';
        source[length++] = '0';
        source[length++] = '0';
        source[length++] = '0';
        token(4 * definitions, 1, source_base + first, source_base + length);
    }
    token(4 * definitions + final_expr, 5, source_base + length,
          source_base + length);
    *source_len = length;
    return scan_source(length, source_base,
                       17 * (4 * definitions + final_expr + 1));
}

static int source_read(uint64_t base, size_t source_len, uint64_t offset,
                       size_t size, const uint8_t **data) {
    if (offset < base || offset - base > source_len ||
        size > source_len - (size_t)(offset - base))
        return 1;
    *data = source + (size_t)(offset - base);
    return 0;
}

static int run(unsigned definitions, int duplicate, int long_names,
               int final_expr,
               uint64_t source_base) {
    size_t source_len;
    if (build(definitions, duplicate, long_names, final_expr,
              source_base, &source_len))
        return 10;
    size_t token_len = 17 * (4 * definitions + final_expr + 1);
    size_t log_len = 0;
    input[0] = 0;
    put_word(input + 1, source_base);
    put_word(input + 9, source_base + token_len);
    put_word(input + 17, source_base + source_len);
    size_t input_len = 25;
    scratch[SCRATCH_WORDS] = UINT64_C(0x123456789abcdef0);
    for (unsigned step = 0; step < definitions * (definitions + 10) + 100; ++step) {
        size_t output_len = 0;
        int status = unitStore(input, input_len, output, sizeof output,
                               &output_len, scratch, SCRATCH_WORDS);
        if (scratch[SCRATCH_WORDS] != UINT64_C(0x123456789abcdef0))
            return 11;
        if (status == 4)
            return ((duplicate >= 0 && output_len == 1 && output[0] == 6 &&
                     log_len == (definitions - 1) * 24) ||
                    (final_expr && output_len == 1 && output[0] == 2 &&
                     log_len == definitions * 24)) ? 0 : 12;
        if (status != 0)
            return 13 + status;
        if (output_len == 1 && output[0] == 7)
            return duplicate < 0 && !final_expr &&
                   log_len == definitions * 24 ? 0 : 18;
        if (output_len < 97 || output_len > sizeof output)
            return 19;
        const uint8_t phase = output[0];
        const uint8_t *state = output + 1;
        uint64_t token_pos = word(state);
        uint64_t token_end = word(state + 8);
        uint64_t log_end = word(state + 24);
        uint64_t first = word(state + 32);
        uint64_t end = word(state + 40);
        uint64_t scan = word(state + 56);
        uint64_t prior_first = word(state + 64);
        uint64_t compared = word(state + 80);
        const uint8_t *data = NULL;
        size_t size = 0;
        if (phase == 1) {
            size = token_end - token_pos == 17 ? 17 : 68;
            if (token_pos < source_base || token_pos - source_base > token_len ||
                size > token_len - (size_t)(token_pos - source_base))
                return 20;
            data = tokens + (size_t)(token_pos - source_base);
        } else if (phase == 2) {
            size = end - first < 8 ? (size_t)(end - first) : 8;
            if (source_read(source_base, source_len, first, size, &data))
                return 21;
        } else if (phase == 3) {
            size = 24;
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
            if (log_end != log_len || output_len != 121 ||
                log_len > MAX_LOG - 24)
                return 24;
            copy_bytes(log_rows + log_len, output + 97, 24);
            log_len += 24;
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
    if (unitStore(input, 25, output, 96, &output_len,
                  scratch, SCRATCH_WORDS) != 3 || output_len != 97)
        return 2;
    for (size_t i = 0; i < 96; ++i)
        if (output[i] != 0xa5)
            return 3;
    if (unitStore(input, 25, output, sizeof output, &output_len,
                  scratch, SCRATCH_WORDS) != 0 || output_len != 97 ||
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
        failed_len != 97 || output[0] != 2)
        return 6;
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
    if (run(1, -1, -1, 0, 0) != 0)
        return 14;
    return 0;
}

#ifndef SIGMAL_WASM
int main(void) { return check_unit_store(); }
#endif
