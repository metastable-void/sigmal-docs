// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int tokenReplay(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
extern int itemOutline(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
extern int scanOutline(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);

enum { CHUNK = 13, SCRATCH_WORDS = 131072 };
static uint64_t scratch[SCRATCH_WORDS + 1];

static uint64_t little_u64(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static void write_u64(uint8_t *bytes, uint64_t value) {
    for (unsigned i = 0; i < 8; ++i)
        bytes[i] = (uint8_t)(value >> (8 * i));
}

static int record(const uint8_t *bytes, uint8_t kind, uint64_t start,
                  uint64_t end) {
    return bytes[0] == kind && little_u64(bytes + 1) == start &&
           little_u64(bytes + 9) == end;
}

// Commit both states only after both stateless exports deliver complete results.
static int step(uint8_t lexer[18], uint8_t outline[19], uint8_t tag,
                const uint8_t *data, size_t count, uint8_t *events,
                size_t capacity, size_t *event_len) {
    if (count > CHUNK)
        return -1;
    uint8_t lex_input[18 + 1 + CHUNK], lex_output[4096];
    memcpy(lex_input, lexer, 18);
    lex_input[18] = tag;
    if (count != 0)
        memcpy(lex_input + 19, data, count);
    size_t lex_len = 0;
    int lex_status = tokenReplay(lex_input, 19 + count, lex_output,
                                 sizeof lex_output, &lex_len, scratch,
                                 SCRATCH_WORDS);
    if (lex_status != 0 && lex_status != 4)
        return lex_status;
    if (lex_len < 18 || lex_len > sizeof lex_output || (lex_len - 18) % 17)
        return -2;
    uint8_t outline_input[19 + sizeof lex_output], outline_output[4096];
    memcpy(outline_input, outline, 19);
    memcpy(outline_input + 19, lex_output + 18, lex_len - 18);
    size_t outline_len = 0;
    size_t outline_cap = capacity < sizeof outline_output - 19
                             ? capacity + 19
                             : sizeof outline_output;
    int outline_status = itemOutline(outline_input, 19 + lex_len - 18,
                                     outline_output, outline_cap, &outline_len,
                                     scratch, SCRATCH_WORDS);
    if (outline_status != 0 && outline_status != 4)
        return outline_status;
    if (outline_len < 19 || outline_len > outline_cap ||
        (outline_len - 19) % 17)
        return -3;
    memcpy(lexer, lex_output, 18);
    memcpy(outline, outline_output, 19);
    *event_len = outline_len - 19;
    memcpy(events, outline_output + 19, *event_len);
    return lex_status == 4 || outline_status == 4 ? 4 : 0;
}

static int composed_step(uint8_t state[37], uint8_t tag,
                         const uint8_t *data, size_t count,
                         uint8_t *events, size_t *event_len) {
    if (count > CHUNK)
        return -1;
    uint8_t input[37 + 1 + CHUNK], output[4096];
    memcpy(input, state, 37);
    input[37] = tag;
    if (count != 0)
        memcpy(input + 38, data, count);
    size_t length = 0;
    int status = scanOutline(input, 38 + count, output, sizeof output,
                             &length, scratch, SCRATCH_WORDS);
    if ((status != 0 && status != 4) || length < 37 ||
        length > sizeof output || (length - 37) % 17)
        return status == 0 || status == 4 ? -2 : status;
    memcpy(state, output, 37);
    *event_len = length - 37;
    memcpy(events, output + 37, *event_len);
    return status;
}

static int run_text(const uint8_t *source, size_t size, uint8_t *events,
                    size_t *event_len) {
    uint8_t lexer[18] = {0}, outline[19] = {0}, part[4096];
    *event_len = 0;
    for (size_t pos = 0; pos < size;) {
        size_t count = size - pos < CHUNK ? size - pos : CHUNK;
        size_t length = 0;
        int status = step(lexer, outline, 1, source + pos, count, part,
                          sizeof part, &length);
        if (status != 0 || *event_len + length > 4096) {
            fprintf(stderr, "outline frame at %zu: status %d, length %zu\n",
                    pos, status, length);
            return 1;
        }
        memcpy(events + *event_len, part, length);
        *event_len += length;
        pos += count;
    }
    size_t length = 0;
    if (step(lexer, outline, 0, NULL, 0, part, sizeof part, &length) != 0 ||
        *event_len + length > 4096)
        return 2;
    memcpy(events + *event_len, part, length);
    *event_len += length;
    return 0;
}

int main(void) {
    uint8_t events[4096];
    size_t length = 0;
    scratch[SCRATCH_WORDS] = UINT64_C(0x123456789abcdef0);
    const uint8_t source[] = "a=1; b={x=2;}; c";
    int first_status = run_text(source, sizeof source - 1, events, &length);
    if (first_status != 0 || length != 51 ||
        !record(events, 59, 0, 4) || !record(events + 17, 59, 5, 14) ||
        !record(events + 34, 5, 15, 16)) {
        fprintf(stderr, "first outline: status %d, length %zu\n",
                first_status, length);
        for (size_t i = 0; i + 17 <= length; i += 17)
            fprintf(stderr, "  %u %llu..%llu\n", events[i],
                    (unsigned long long)little_u64(events + i + 1),
                    (unsigned long long)little_u64(events + i + 9));
        return 1;
    }
    const uint8_t brackets[] = "[ ];";
    if (run_text(brackets, sizeof brackets - 1, events, &length) != 0 ||
        length != 34 || !record(events, 59, 0, 4) ||
        !record(events + 17, 5, 4, 4))
        return 2;
    const uint8_t no_semicolon[] = "x=1";
    if (run_text(no_semicolon, sizeof no_semicolon - 1, events, &length) != 0 ||
        length != 17 || !record(events, 5, 0, 3))
        return 3;

    uint8_t lexer[18] = {0}, outline[19] = {0};
    const uint8_t mismatch[] = "(}";
    if (step(lexer, outline, 1, mismatch, sizeof mismatch - 1, events,
             sizeof events, &length) != 4 || length != 17 ||
        !record(events, 245, 1, 1) || outline[18] != 245)
        return 4;
    if (step(lexer, outline, 1, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 245, 1, 1))
        return 20;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    const uint8_t open[] = "{";
    if (step(lexer, outline, 1, open, sizeof open - 1, events,
             sizeof events, &length) != 0 || length != 0)
        return 5;
    if (step(lexer, outline, 0, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 246, 1, 1))
        return 6;
    if (step(lexer, outline, 1, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 246, 1, 1))
        return 21;

    uint8_t nested[129];
    memset(nested, '(', 64);
    memset(nested + 64, ')', 64);
    nested[128] = ';';
    if (run_text(nested, sizeof nested, events, &length) != 0 ||
        length != 34 || !record(events, 59, 0, 129) ||
        !record(events + 17, 5, 129, 129))
        return 7;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    uint8_t too_deep[65];
    memset(too_deep, '(', sizeof too_deep);
    for (size_t pos = 0; pos < sizeof too_deep; pos += CHUNK) {
        size_t count = sizeof too_deep - pos < CHUNK
                           ? sizeof too_deep - pos : CHUNK;
        int status = step(lexer, outline, 1, too_deep + pos, count, events,
                          sizeof events, &length);
        if (pos + count == sizeof too_deep) {
            if (status != 4 || length != 17 ||
                !record(events, 247, 64, 64))
                return 8;
        } else if (status != 0 || length != 0) {
            return 9;
        }
    }
    if (step(lexer, outline, 1, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 247, 64, 64))
        return 22;

    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    const uint8_t short_output[] = "a;";
    memset(events, 0xa5, 16);
    length = 99;
    if (step(lexer, outline, 1, short_output, sizeof short_output - 1,
             events, 16, &length) != 3 || length != 99)
        return 10;
    for (size_t i = 0; i < 16; ++i)
        if (events[i] != 0xa5)
            return 11;
    for (size_t i = 0; i < sizeof lexer; ++i)
        if (lexer[i] != 0)
            return 12;
    for (size_t i = 0; i < sizeof outline; ++i)
        if (outline[i] != 0)
            return 13;
    if (step(lexer, outline, 1, short_output, sizeof short_output - 1,
             events, sizeof events, &length) != 0 || length != 17 ||
        !record(events, 59, 0, 2))
        return 14;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    const uint8_t prefix[] = "a";
    if (step(lexer, outline, 1, prefix, sizeof prefix - 1, events,
             sizeof events, &length) != 0 || length != 0)
        return 15;
    uint8_t saved_lexer[18], saved_outline[19];
    memcpy(saved_lexer, lexer, sizeof lexer);
    memcpy(saved_outline, outline, sizeof outline);
    if (step(lexer, outline, 2, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 251, 1, 1) ||
        memcmp(lexer, saved_lexer, sizeof lexer) != 0 ||
        memcmp(outline, saved_outline, sizeof outline) != 0)
        return 16;
    const uint8_t retry[] = "=1;";
    if (step(lexer, outline, 1, retry, sizeof retry - 1, events,
             sizeof events, &length) != 0 || length != 17 ||
        !record(events, 59, 0, 4))
        return 17;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    const uint8_t active[] = "a;{b";
    if (step(lexer, outline, 1, active, sizeof active - 1, events,
             sizeof events, &length) != 0 || length != 17 ||
        !record(events, 59, 0, 2) || outline[8] != 1)
        return 33;
    memcpy(saved_lexer, lexer, sizeof lexer);
    memcpy(saved_outline, outline, sizeof outline);
    if (step(lexer, outline, 2, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 251, 4, 4) ||
        memcmp(lexer, saved_lexer, sizeof lexer) != 0 ||
        memcmp(outline, saved_outline, sizeof outline) != 0)
        return 34;
    const uint8_t close_item[] = "};";
    if (step(lexer, outline, 1, close_item, sizeof close_item - 1,
             events, sizeof events, &length) != 0 || length != 17 ||
        !record(events, 59, 2, 6))
        return 35;
    const uint64_t base = UINT64_C(0xffffffff);
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    write_u64(lexer, base);
    write_u64(lexer + 8, base);
    write_u64(outline, base);
    if (step(lexer, outline, 1, short_output, sizeof short_output - 1,
             events, sizeof events, &length) != 0 || length != 17 ||
        !record(events, 59, base, base + 2))
        return 18;
    const uint8_t trailing_comment[] = "x :: note\n";
    if (run_text(trailing_comment, sizeof trailing_comment - 1, events,
                 &length) != 0 || length != 17 ||
        !record(events, 5, 0, sizeof trailing_comment - 1))
        return 23;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    const uint8_t terminal[] = "a;\"";
    if (step(lexer, outline, 1, terminal, sizeof terminal - 1,
             events, sizeof events, &length) != 4 || length != 34 ||
        !record(events, 59, 0, 2) || !record(events + 17, 250, 2, 2))
        return 24;
    if (step(lexer, outline, 1, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 250, 2, 2))
        return 25;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    if (step(lexer, outline, 0, NULL, 0, events, sizeof events,
             &length) != 0 || length != 17 ||
        !record(events, 5, 0, 0) || outline[18] != 254)
        return 26;
    if (step(lexer, outline, 1, NULL, 0, events, sizeof events,
             &length) != 4 || length != 17 ||
        !record(events, 254, 0, 0))
        return 27;
    uint8_t malformed[20] = {0}, direct_output[4096];
    malformed[19] = 59;
    size_t direct_len = 0;
    if (itemOutline(malformed, sizeof malformed, direct_output,
                    sizeof direct_output, &direct_len, scratch,
                    SCRATCH_WORDS) != 4 || direct_len != 36 ||
        !record(direct_output + 19, 253, 0, 0))
        return 28;
    uint8_t after_eof[19 + 34] = {0};
    after_eof[19] = 5;
    after_eof[36] = 59;
    write_u64(after_eof + 37, 1);
    write_u64(after_eof + 45, 2);
    if (itemOutline(after_eof, sizeof after_eof, direct_output,
                    sizeof direct_output, &direct_len, scratch,
                    SCRATCH_WORDS) != 4 || direct_len != 53 ||
        !record(direct_output + 19, 5, 0, 0) ||
        !record(direct_output + 36, 253, 1, 1))
        return 29;
    uint8_t alternating[129];
    for (size_t i = 0; i < 64; ++i) {
        alternating[i] = i % 2 ? '{' : '(';
        alternating[127 - i] = i % 2 ? '}' : ')';
    }
    alternating[128] = ';';
    if (run_text(alternating, sizeof alternating, events, &length) != 0 ||
        length != 34 || !record(events, 59, 0, 129) ||
        !record(events + 17, 5, 129, 129))
        return 30;
    memset(lexer, 0, sizeof lexer);
    memset(outline, 0, sizeof outline);
    if (step(lexer, outline, 1, prefix, 1, events, sizeof events,
             &length) != 0 || length != 0)
        return 31;
    uint8_t semicolons[CHUNK];
    memset(semicolons, ';', sizeof semicolons);
    if (step(lexer, outline, 1, semicolons, sizeof semicolons,
             events, sizeof events, &length) != 0 || length != 13 * 17 ||
        !record(events, 59, 0, 2) ||
        !record(events + 12 * 17, 59, 13, 14))
        return 32;

    uint8_t combined[37] = {0}, part[4096];
    size_t combined_len = 0;
    for (size_t pos = 0; pos < sizeof source - 1; pos += CHUNK) {
        size_t count = sizeof source - 1 - pos < CHUNK
                           ? sizeof source - 1 - pos : CHUNK;
        if (composed_step(combined, 1, source + pos, count, part,
                          &length) != 0 || combined_len + length > sizeof events)
            return 36;
        memcpy(events + combined_len, part, length);
        combined_len += length;
    }
    if (composed_step(combined, 0, NULL, 0, part, &length) != 0 ||
        combined_len + length > sizeof events)
        return 37;
    memcpy(events + combined_len, part, length);
    combined_len += length;
    if (combined_len != 51 || !record(events, 59, 0, 4) ||
        !record(events + 17, 59, 5, 14) ||
        !record(events + 34, 5, 15, 16))
        return 38;
    memset(combined, 0, sizeof combined);
    if (composed_step(combined, 1, prefix, 1, events, &length) != 0 ||
        length != 0)
        return 39;
    uint8_t saved_combined[37];
    memcpy(saved_combined, combined, sizeof combined);
    if (composed_step(combined, 2, NULL, 0, events, &length) != 4 ||
        length != 17 || !record(events, 251, 1, 1) ||
        memcmp(combined, saved_combined, sizeof combined) != 0)
        return 40;
    if (composed_step(combined, 1, retry, sizeof retry - 1,
                      events, &length) != 0 || length != 17 ||
        !record(events, 59, 0, 4))
        return 41;
    memset(combined, 0, sizeof combined);
    if (composed_step(combined, 1, open, sizeof open - 1,
                      events, &length) != 0 || length != 0)
        return 42;
    if (composed_step(combined, 0, NULL, 0, events, &length) != 4 ||
        length != 17 || !record(events, 246, 1, 1))
        return 43;
    if (composed_step(combined, 1, NULL, 0, events, &length) != 4 ||
        length != 17 || !record(events, 246, 1, 1))
        return 44;
    uint8_t combined_input[40] = {0}, short_combined[53];
    combined_input[37] = 1;
    combined_input[38] = 'a';
    combined_input[39] = ';';
    memset(short_combined, 0xa5, sizeof short_combined);
    size_t combined_output_len = 99;
    if (scanOutline(combined_input, sizeof combined_input, short_combined,
                    sizeof short_combined, &combined_output_len, scratch,
                    SCRATCH_WORDS) != 3)
        return 45;
    for (size_t i = 0; i < sizeof short_combined; ++i)
        if (short_combined[i] != 0xa5)
            return 46;
    return scratch[SCRATCH_WORDS] == UINT64_C(0x123456789abcdef0) ? 0 : 19;
}
