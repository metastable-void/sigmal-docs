#include <stddef.h>
#include <stdint.h>

extern uint32_t decodePair(uint32_t tag, uint32_t payload);
extern uint32_t encodePair(uint32_t value);

uint32_t decode_option(const uint8_t *input, size_t len) {
    if (len != 2) return 258;
    return decodePair(input[0], input[1]);
}

uint32_t encode_option(uint32_t value, uint8_t *out) {
    uint32_t pair = encodePair(value);
    if (pair > UINT16_MAX) return 0;
    out[0] = (uint8_t)(pair >> 8);
    out[1] = (uint8_t)pair;
    return 2;
}
