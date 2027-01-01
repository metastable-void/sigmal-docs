// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int tokenReplay(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
extern int rustTokenReplay(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                           uint64_t *, size_t);

enum { SCRATCH_WORDS = 262144, OUTPUT_BYTES = 4096, FRAME_BYTES = 32 };
static uint64_t proof_scratch[SCRATCH_WORDS + 1];
static uint64_t source_scratch[SCRATCH_WORDS + 1];
static uint8_t proof_output[OUTPUT_BYTES], source_output[OUTPUT_BYTES];
static uint8_t seen_kind[256];
static unsigned successes, failures, records;

static int compare(uint8_t state[18], const uint8_t *frame, size_t frame_len,
                   const char *case_name, size_t split, const char *part) {
    uint8_t input[18 + FRAME_BYTES];
    if (frame_len > FRAME_BYTES)
        return 1;
    memcpy(input, state, 18);
    memcpy(input + 18, frame, frame_len);
    memset(proof_output, 0xa5, sizeof proof_output);
    memset(source_output, 0xa5, sizeof source_output);
    proof_scratch[SCRATCH_WORDS] = UINT64_C(0x91472b6cf853a0de);
    source_scratch[SCRATCH_WORDS] = UINT64_C(0x91472b6cf853a0de);
    size_t proof_len = 0, source_len = 0;
    const int proof_status = tokenReplay(input, 18 + frame_len, proof_output,
                                         OUTPUT_BYTES, &proof_len, proof_scratch,
                                         SCRATCH_WORDS);
    const int source_status = rustTokenReplay(input, 18 + frame_len,
                                               source_output, OUTPUT_BYTES,
                                               &source_len, source_scratch,
                                               SCRATCH_WORDS);
    const int different_bytes = proof_len == source_len &&
                                proof_len <= OUTPUT_BYTES &&
                                memcmp(proof_output, source_output,
                                       proof_len) != 0;
    if ((proof_status != 0 && proof_status != 4) ||
        proof_status != source_status || proof_len != source_len ||
        proof_len > OUTPUT_BYTES ||
        proof_scratch[SCRATCH_WORDS] != UINT64_C(0x91472b6cf853a0de) ||
        source_scratch[SCRATCH_WORDS] != UINT64_C(0x91472b6cf853a0de) ||
        (proof_len != 0 &&
         (proof_len < 18 || (proof_len - 18) % 17 != 0)) ||
        different_bytes) {
        fprintf(stderr, "%s split %zu %s: proof %d/%zu, source %d/%zu; %s\n",
                case_name, split, part, proof_status, proof_len,
                source_status, source_len,
                different_bytes ? "token record mismatch" : "status or length mismatch");
        return 1;
    }
    if (proof_status == 0)
        ++successes;
    else
        ++failures;
    if (proof_len >= 18) {
        records += (unsigned)((proof_len - 18) / 17);
        for (size_t i = 18; i < proof_len; i += 17)
            seen_kind[proof_output[i]] = 1;
        memcpy(state, proof_output, 18);
    }
    return 0;
}

struct Source {
    const char *bytes;
    size_t length;
};
#define SOURCE(s) { s, sizeof(s) - 1 }

int main(void) {
    static const struct Source sources[] = {
        SOURCE("ab 12 cd"), SOURCE("_ b1 b:T a_1"), SOURCE("-> => &@ #@"),
        SOURCE("$ @ # + == - ->>"), SOURCE("a 1e5"),
        SOURCE("$"), SOURCE("@"), SOURCE("#"), SOURCE("+"), SOURCE("-"),
        SOURCE("=="), SOURCE("->>"),
        SOURCE(":: n\r\nz"), SOURCE("b\"A\\x00\""), SOURCE("1e5"),
        SOURCE("1.5"), SOURCE("..."), SOURCE("b\"\\x0g\""),
        SOURCE("b\"open"), SOURCE("\200"),
    };
    const uint8_t failed[] = {2}, eof[] = {0}, invalid_frame[] = {3};
    uint8_t frame[FRAME_BYTES];
    for (size_t i = 0; i < sizeof sources / sizeof sources[0]; ++i) {
        if (sources[i].length + 1 > sizeof frame)
            return 6;
        for (size_t split = 0; split <= sources[i].length; ++split) {
            uint8_t state[18] = {0};
            frame[0] = 1;
            memcpy(frame + 1, sources[i].bytes, split);
            if (compare(state, frame, split + 1, sources[i].bytes, split,
                        "first") ||
                compare(state, failed, sizeof failed, sources[i].bytes, split,
                        "failed read"))
                return 1;
            frame[0] = 1;
            memcpy(frame + 1, sources[i].bytes + split,
                   sources[i].length - split);
            if (compare(state, frame, sources[i].length - split + 1,
                        sources[i].bytes, split, "second") ||
                compare(state, eof, sizeof eof, sources[i].bytes, split,
                        "EOF") ||
                compare(state, eof, sizeof eof, sources[i].bytes, split,
                        "second EOF"))
                return 2;
        }
    }
    uint8_t state[18] = {0};
    if (compare(state, invalid_frame, sizeof invalid_frame, "frame", 0,
                "invalid"))
        return 3;
    memset(state, 0, sizeof state);
    for (size_t i = 0; i < 8; ++i)
        state[i] = state[i + 8] = i == 0 ? 0xfe : 0xff;
    const uint8_t overflow[] = {1, 'a', 'b'};
    if (compare(state, overflow, sizeof overflow, "offset", 0, "overflow"))
        return 4;
    if (successes == 0 || failures == 0 || records == 0 ||
        !seen_kind[1] || !seen_kind[2] || !seen_kind[3] ||
        !seen_kind[5] || !seen_kind[132] || !seen_kind[251]) {
        fprintf(stderr, "token comparison missed a required record kind\n");
        return 5;
    }
    printf("compared %u successful frames, %u failures, %u records\n",
           successes, failures, records);
    return 0;
}
