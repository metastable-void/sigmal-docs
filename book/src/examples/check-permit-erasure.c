#include <stdbool.h>
#include <stdint.h>

extern void reference(bool first, bool second, bool reverse, uint32_t *state);
extern bool choose_tag(bool keep_left, uint32_t *state);
extern void finish_tag(bool left, uint32_t *state);

/* One hex digit per event. The longest test records five events. */
void return_left(uint32_t *state) { *state = (*state << 4) | 1u; }
void return_right(uint32_t *state) { *state = (*state << 4) | 2u; }
void mark(uint32_t *state) { *state = (*state << 4) | 3u; }

int check_permits(void)
{
    for (int first = 0; first <= 1; ++first) {
        uint32_t single = 0;
        bool kept = choose_tag(first, &single);
        mark(&single);
        finish_tag(kept, &single);
        if (single != (first ? 0x231u : 0x132u))
            return 1;

        for (int second = 0; second <= 1; ++second) {
            for (int reverse = 0; reverse <= 1; ++reverse) {
                uint32_t expected = 0, actual = 0;
                reference(first, second, reverse, &expected);
                bool a = choose_tag(first, &actual);
                bool b = choose_tag(second, &actual);
                mark(&actual);
                finish_tag(reverse ? b : a, &actual);
                finish_tag(reverse ? a : b, &actual);
                if (actual != expected)
                    return 2;
            }
        }
    }
    return 0;
}

#if __STDC_HOSTED__
int main(void) { return check_permits(); }
#endif
