#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#if __STDC_HOSTED__
#include <stdlib.h>
#endif

struct Frame { size_t used; uint8_t tag; uint8_t data[]; };

_Static_assert(sizeof(size_t) == 4 || sizeof(size_t) == 8, "fixture target");
_Static_assert(offsetof(struct Frame, data) == sizeof(size_t) + 1, "data offset");
_Static_assert(sizeof(struct Frame) == 2 * sizeof(size_t), "complete header size");

/* Once the ranges check, the caller must back them with a live Frame and
   stable, initialized elements. The output byte is separate and writable. */
int read_frame_byte(const struct Frame *frame, size_t extent, size_t prefix,
                    size_t index, uint8_t *out)
{
    if (extent < sizeof *frame || prefix > extent - offsetof(struct Frame, data))
        return 0;
    size_t used = frame->used;
    if (used > prefix || index >= used)
        return 0;
    *out = frame->data[index];
    return 1;
}

static int check_reads(struct Frame *frame, size_t extent)
{
    const size_t header = sizeof *frame;
    const size_t offset = offsetof(struct Frame, data);
    frame->used = 2;
    frame->tag = 17;
    for (size_t i = 0; i < 16; ++i)
        frame->data[i] = (uint8_t)(3 * i);

    uint8_t out = 77;
    if (read_frame_byte(frame, extent, 16, 0, &out) != 1 || out != 0)
        return 1;
    /* The first two elements of this live array fit inside a header-sized grant. */
    if (read_frame_byte(frame, header, 2, 1, &out) != 1 || out != 3)
        return 2;
    out = 77;
    if (read_frame_byte(frame, header - 1, 2, 0, &out) != 0 || out != 77)
        return 3;
    if (read_frame_byte(frame, header, header - offset + 1, 0, &out) != 0 || out != 77)
        return 4;
    if (read_frame_byte(frame, extent, 1, 0, &out) != 0 || out != 77)
        return 5;
    if (read_frame_byte(frame, extent, 16, 2, &out) != 0 || out != 77)
        return 6;
    if (read_frame_byte(frame, extent, 16, SIZE_MAX, &out) != 0 || out != 77)
        return 7;
    if (read_frame_byte(frame, extent, SIZE_MAX, 0, &out) != 0 || out != 77)
        return 8;
    const struct Frame empty = {0, 17};
    if (read_frame_byte(&empty, sizeof empty, 0, 0, &out) != 0 || out != 77)
        return 9;

    frame->used = 16;
    for (size_t i = 0; i < 16; ++i)
        frame->data[i] = (uint8_t)(255 - i);
    if (read_frame_byte(frame, extent, 16, 15, &out) != 1 || out != 240)
        return 10;
    return 0;
}

int check_frame(void)
{
    const size_t extent = sizeof(struct Frame) + 16;
#if __STDC_HOSTED__
    struct Frame *frame = malloc(extent);
    if (!frame)
        return 11;
    int status = check_reads(frame, extent);
    free(frame);
    return status;
#else
    struct Frame *frame = __builtin_alloca_with_align(extent, CHAR_BIT * _Alignof(struct Frame));
    return check_reads(frame, extent);
#endif
}

#if __STDC_HOSTED__
int main(void) { return check_frame(); }
#endif
