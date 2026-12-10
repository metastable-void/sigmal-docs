#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

_Static_assert(sizeof(_Atomic uint32_t) == 4 && _Alignof(_Atomic uint32_t) == 4,
               "four-byte atomic flag");
_Static_assert(_Alignof(uint32_t) == 4, "four-byte payload alignment");

void publish_word(_Atomic uint32_t *ready, uint32_t *word, uint32_t value);
uint64_t try_read_word(const _Atomic uint32_t *ready, const uint32_t *word);

struct slot {
    _Atomic uint32_t ready;
    uint32_t word;
    uint32_t input;
};

static void *publish(void *context)
{
    struct slot *s = context;
    publish_word(&s->ready, &s->word, s->input);
    return NULL;
}

static int check(uint32_t input)
{
    struct slot s;
    atomic_init(&s.ready, 0);
    s.word = ~input;
    s.input = input;

    if (try_read_word(&s.ready, &s.word) != 0)
        return 1;

    pthread_t writer;
    if (pthread_create(&writer, NULL, publish, &s) != 0)
        return 1;
    const uint64_t during = try_read_word(&s.ready, &s.word);
    if (pthread_join(writer, NULL) != 0)
        _Exit(EXIT_FAILURE);

    const uint64_t published = (UINT64_C(1) << 32) | input;
    return (during != 0 && during != published)
        || try_read_word(&s.ready, &s.word) != published
        || try_read_word(&s.ready, &s.word) != published;
}

int main(void)
{
    return check(0) || check(UINT32_C(0x81fedc42)) || check(UINT32_MAX);
}
