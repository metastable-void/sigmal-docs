/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#include <stdint.h>
#include <assert.h>

extern uint32_t addTwo(uint32_t);
extern uint32_t readPacket(uint32_t);
extern uint32_t compare(uint32_t, uint32_t);
extern uint32_t lookupWord(uint32_t, uint32_t, uint32_t);
extern uint32_t append(uint32_t, uint32_t);
extern uint32_t coordinate(uint32_t, uint32_t);
extern uint32_t complexReal(uint32_t, uint32_t, uint32_t, uint32_t);

int main(void) {
    assert(complexReal(7, 2, 8, 7) == 42);
    assert(complexReal(1, 2, 3, 4) == UINT32_MAX - 4);
    assert(complexReal(UINT32_MAX, 0x80000000, 2, 1) == 0x7ffffffe);
    assert(append(4, 2) == 42);
    assert(append(0, 2) == 2);
    assert(append(UINT32_MAX, 2) == UINT32_MAX - 7);
    for (uint32_t x = 0; x < 1024; ++x)
        assert(readPacket(x) == (x < 512 ? (uint8_t)x : x + 1));
    assert(readPacket(UINT32_MAX) == 0);
    assert(addTwo(40) == 42);
    assert(addTwo(41) == 43);
    assert(addTwo(UINT32_MAX) == 1);
    const uint32_t words[] = {0, 1, 0x7fffffff, 0x80000000, UINT32_MAX};
    for (unsigned i = 0; i < sizeof words / sizeof *words; ++i) {
        for (unsigned j = 0; j < sizeof words / sizeof *words; ++j) {
            uint32_t a = words[i], b = words[j];
            assert(coordinate(a, b) == a + 2u * b);
            assert(lookupWord(0, a, b) == a);
            assert(lookupWord(1, a, b) == b);
            assert(lookupWord(UINT32_MAX, a, b) == b);
            assert(compare(a, b) == (a < b ? 0u : a == b ? 1u : 2u));
        }
    }
    return 0;
}
