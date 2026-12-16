/* The test driver supplies PARAMS and ARGS in the selected ABI order. */
#include <stdint.h>
typedef uint32_t (*notify)(void *, uint32_t, uint32_t);
extern uint32_t simulate(PARAMS uint32_t);
struct state { uint8_t ram[8]; uint32_t total; };
static uint32_t advance(void *ctx, uint32_t i, uint32_t b) {
    struct state *s = ctx;
    uint32_t value = ++s->total * UINT32_C(0xd6e8feb9) + b * 67u + s->ram[i];
    s->ram[(i + 2) & 3u] ^= (uint8_t)value;
    return value;
}
uint32_t run_case(void) {
    for (uint32_t x = 0; x != 256; ++x) {
        for (uint32_t base = 0; base <= 4; ++base) {
            struct state actual = {{0, 17, 42, 255, 1, 127, 128, 254}, x};
            struct state reference = actual;
            const uint32_t initial = x * UINT32_C(0x9e3779b9);
            uint32_t v = initial;
            for (uint32_t n = 0; n != 4; ++n) {
                uint32_t i = v & 3u, j = (v + 1) & 3u;
                uint32_t offset = (v & 8u) ? j : ((v & 16u) ? 0 : i);
                uint8_t byte = reference.ram[offset];
                if (v & 4u) reference.ram[base+j] = byte;
                else reference.ram[base+i] = (uint8_t)(v + byte);
                v = advance(&reference, i, byte);
            }
            uint32_t y = simulate(ARGS initial);
            if (v != y) return 1;
            if (actual.total != reference.total) return 2;
            for (uint32_t i = 0; i != 8; ++i) if (actual.ram[i] != reference.ram[i]) return 3;
        }
    }
    return 0;
}
#ifndef __wasm__
int main(void) { return (int)run_case(); }
#endif
