#include <stdint.h>

typedef uint32_t (*accept_fn)(void *);
typedef uint32_t (*handle_fn)(void *, uint32_t, uint32_t);
typedef void (*close_fn)(void *, uint32_t);
extern uint32_t serve(accept_fn, void *, handle_fn, void *, close_fn, void *, uint32_t);

struct server {
    uint32_t closed;
    unsigned phase, failed;
};

static uint32_t accept_one(void *context) {
    struct server *s = context;
    if (s->phase != 0) s->failed = 1;
    s->phase = 1;
    return s->closed % 4;
}

static uint32_t handle_one(void *context, uint32_t connection, uint32_t count) {
    struct server *s = context;
    if (s->phase != 1 || connection != s->closed % 4 || count != UINT32_MAX - 1 + s->closed)
        s->failed = 1;
    s->phase = 2;
    return s->failed || s->closed >= 100000 ? 7 : 0;
}

static void close_one(void *context, uint32_t connection) {
    struct server *s = context;
    if (s->phase != 2 || connection != s->closed % 4) s->failed = 1;
    s->phase = 0;
    ++s->closed;
}

uint32_t run(void) {
    struct server s = {0};
    uint32_t status = serve(accept_one, &s, handle_one, &s, close_one, &s, UINT32_MAX - 1);
    if (s.failed || s.phase != 0 || s.closed != 100001 || status != 7) return 1;
    return 42;
}
