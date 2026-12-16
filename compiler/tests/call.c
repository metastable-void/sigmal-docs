/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#include <stdint.h>
#include <assert.h>

extern uint32_t addTwo(uint32_t);

int main(void) {
    assert(addTwo(40) == 42);
    assert(addTwo(41) == 43);
    assert(addTwo(UINT32_MAX) == 1);
    return 0;
}
