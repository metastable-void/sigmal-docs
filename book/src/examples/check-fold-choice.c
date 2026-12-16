#include <stddef.h>
#include <stdint.h>

typedef uint32_t (*fetch)(void *, uint32_t);
extern uint32_t mix(const uint8_t *, fetch, void *, uint32_t, uint32_t, uint32_t);

struct state {
    uint8_t *suffix;
    unsigned calls;
};

static uint32_t change(void *ctx, uint32_t seed) {
    struct state *s = ctx;
    ++s->calls;
    s->suffix[0] = (uint8_t)seed;
    return seed ^ 0xa5a5a5a5u;
}

uint32_t run_case(void) {
    static const uint32_t seeds[] = {0, 3, 0x80000000u, UINT32_MAX};
    for (unsigned i = 0; i < sizeof seeds / sizeof *seeds; ++i) {
        uint32_t seed = seeds[i];
        for (unsigned n = 0; n <= 67; ++n) {
            for (unsigned mode = 0; mode <= 2; ++mode) {
                uint8_t bytes[134];
                for (unsigned j = 0; j < sizeof bytes; ++j) bytes[j] = (uint8_t)(255 - 37 * j);
                struct state s = {bytes + n, 0};
                uint32_t prefix = seed;
                for (unsigned j = 0; j < n; ++j) prefix += bytes[j];
                if (mode) prefix = seed ^ 0xa5a5a5a5u;
                uint32_t first = mode ? (uint8_t)seed : bytes[n];
                uint32_t expected = (prefix + seed) * prefix + first;
                unsigned count = mode == 2 ? 67 : 2;
                for (unsigned j = 1; j < count; ++j) expected = expected * prefix + bytes[n + j];
                uint32_t got = mix(bytes, mode ? change : NULL, &s, n, seed, mode);
                if (got != expected || s.calls != (mode != 0) || bytes[n] != first) return 1;
            }
        }
    }
    return 0;
}

#ifndef __wasm__
int main(void) { return (int)run_case(); }
#endif
