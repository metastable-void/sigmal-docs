#include <stdbool.h>
#include <stdint.h>

typedef uint32_t (*map_fn)(uint8_t, void *);

struct context {
    uint32_t bias;
    uint32_t calls;
};

extern uint32_t map_with_context(uint8_t byte, void *context);

struct binding {
    map_fn map;
    void *context;
};

struct pump {
    enum { vacant, accepting, draining } phase;
    struct binding active;
    struct binding queued;
    uint8_t byte;
};

static bool install(struct pump *p, struct binding binding)
{
    if (p->phase != vacant || !binding.map)
        return false;
    p->active = binding;
    p->phase = accepting;
    return true;
}

static bool enqueue(struct pump *p, uint8_t byte)
{
    if (p->phase != accepting || p->queued.map)
        return false;
    p->queued = p->active;
    p->byte = byte;
    return true;
}

enum release { pending, released };

static enum release unregister(struct pump *p)
{
    p->active = (struct binding){0};
    if (p->queued.map) {
        p->phase = draining;
        return pending;
    }
    p->phase = vacant;
    return released;
}

static bool dispatch(struct pump *p, uint32_t *result)
{
    if (!p->queued.map)
        return false;
    *result = p->queued.map(p->byte, p->queued.context);
    p->queued = (struct binding){0};
    return true;
}

int main(void)
{
    struct pump p = {0};
    struct context state = {100, 0};
    struct binding binding = {map_with_context, &state};
    uint32_t result = 0;

    if (!install(&p, binding) || !enqueue(&p, 42) || enqueue(&p, 43))
        return 1;
    if (unregister(&p) != pending || enqueue(&p, 43) || install(&p, binding))
        return 2;
    if (!dispatch(&p, &result) || result != 142 || dispatch(&p, &result))
        return 3;
    if (unregister(&p) != released || state.calls != 1)
        return 4;

    /* Reuse the same context address after the old loan has ended. */
    state = (struct context){200, 0};
    if (!install(&p, binding) || !enqueue(&p, 42) || !dispatch(&p, &result))
        return 5;
    if (result != 242 || unregister(&p) != released || state.calls != 1)
        return 6;

    if (!install(&p, binding) || unregister(&p) != released || dispatch(&p, &result))
        return 7;
    return 0;
}
