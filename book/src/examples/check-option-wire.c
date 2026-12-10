#include <stddef.h>
#include <stdint.h>

extern uint32_t decode_option(const uint8_t *, size_t);
extern uint32_t encode_option(uint32_t, uint8_t *);

int check_option_wire(void) {
    uint8_t input[2], output[2];
    unsigned int accepted = 0;
    for (unsigned int tag = 0; tag < 256; ++tag) {
        for (unsigned int payload = 0; payload < 256; ++payload) {
            input[0] = (uint8_t)tag;
            input[1] = (uint8_t)payload;
            uint32_t expected = 257;
            if (tag == 1) expected = payload;
            if (tag == 0 && payload == 0) expected = 256;
            uint32_t value = decode_option(input, sizeof input);
            if (value != expected) return 1;
            if (value == 257) continue;
            ++accepted;
            if (encode_option(value, output) != 2) return 2;
            if (output[0] != tag || output[1] != payload) return 3;
        }
    }
    if (accepted != 257) return 4;
    if (decode_option(NULL, 0) != 258 || decode_option(NULL, 1) != 258 ||
        decode_option(NULL, 3) != 258 || decode_option(NULL, SIZE_MAX) != 258) return 5;
    if (encode_option(257, NULL) != 0) return 6;
    return 0;
}

#ifndef __wasm__
int main(void) {
    return check_option_wire();
}
#endif
