/* Shows the access width two compilers choose for a volatile bit-field.
   Compare `cc -O2 -S volatile-bit-fields.c -o -` under GCC and Clang. */
#include <stdint.h>

struct Reg {
    volatile uint32_t ready : 1;
    volatile uint32_t mode : 3;
    volatile uint32_t count : 12;
    uint8_t tail;
};

unsigned get_mode(struct Reg *r) { return r->mode; }
void set_mode(struct Reg *r, unsigned m) { r->mode = m; }
