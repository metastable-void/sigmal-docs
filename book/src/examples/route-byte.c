#include <stdint.h>

typedef void (*writer)(void *, uint8_t);
extern void route(writer alternate, void *state, _Bool alt, uint8_t byte);

static unsigned events;
static uint8_t received;

void sendByte(uint8_t byte) {
    events = 10 * events + 1;
    received = byte;
}

static void alternate(void *state, uint8_t byte) {
    events = 10 * events + 2;
    *(uint8_t *)state = byte;
}

void flush(void) {
    events = 10 * events + 3;
}

uint32_t run(void) {
    for (unsigned alt = 0; alt < 2; ++alt) {
        for (unsigned n = 0; n <= UINT8_MAX; ++n) {
            events = 0;
            received = (uint8_t)~n;
            route(alternate, &received, alt, (uint8_t)n);
            if (events != (alt ? 23u : 13u)) return 1;
            if (received != n) return 2;
        }
    }
    return 42;
}
