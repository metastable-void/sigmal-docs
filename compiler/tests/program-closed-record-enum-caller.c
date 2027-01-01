// SPDX-License-Identifier: CC0-1.0
#include <stdint.h>

extern uint64_t closedEnum(uint64_t first, uint64_t end);

int main(void) {
    return closedEnum(3, 9) == 9 && closedEnum(0, UINT64_MAX) == UINT64_MAX
               ? 0
               : 1;
}
