/* A single-threaded test device. A transfer reads one port, optionally
   writes the same port, then returns the most recently written word. */
#include <stdint.h>

static uint32_t channel, sample, saved;
enum phase { READY, READ, SENT, INVALID };
static enum phase state;

uint32_t samplePort(uint32_t port) {
    state = state == READY ? READ : INVALID;
    channel = port;
    sample = port & 0xfffffffeu;
    return sample;
}

uint32_t sendWord(uint32_t port, uint32_t value) {
    state = state == READ && port == channel ? SENT : INVALID;
    saved = value;
    return 1;
}

uint32_t finishTransfer(void) {
    int ok = state == (sample ? SENT : READ);
    state = READY;
    return ok ? saved : 0xbadca11u;
}
