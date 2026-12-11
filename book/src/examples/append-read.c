#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <string.h>
#include <unistd.h>

enum status { data, end, would_block, failed, no_offer, bad_report };

struct reply {
    enum status status;
    size_t count;
    int error;
};

struct buffer {
    unsigned char bytes[5];
    size_t length;
};

/* Both readers borrow the destination only until they return. A data reply
   certifies the initialized prefix. Other replies publish no bytes. */
typedef struct reply (*reader)(void *, unsigned char *, size_t);

static struct reply append_once(struct buffer *b, size_t requested, reader read_some, void *source)
{
    size_t spare = sizeof b->bytes - b->length;
    size_t offer = requested < spare ? requested : spare;
    if (offer == 0)
        return (struct reply){no_offer, 0, 0};

    struct reply r = read_some(source, b->bytes + b->length, offer);
    if (r.status == data) {
        if (r.count == 0 || r.count > offer)
            return (struct reply){bad_report, 0, 0};
        b->length += r.count;
    }
    return r;
}

static struct reply pipe_read(void *source, unsigned char *dst, size_t offer)
{
    int fd = *(int *)source;
    ssize_t n = read(fd, dst, offer);
    if (n > 0)
        return (struct reply){data, (size_t)n, 0};
    if (n == 0)
        return (struct reply){end, 0, 0};
    int error = errno;
    return (struct reply){error == EAGAIN ? would_block : failed, 0, error};
}

struct device {
    size_t calls;
    unsigned char next;
    struct reply report;
};

static struct reply device_read(void *source, unsigned char *dst, size_t offer)
{
    struct device *dev = source;
    ++dev->calls;
    if (offer == 0)
        return (struct reply){bad_report, 0, 0};
    dst[0] = dev->next++;
    return dev->report;
}

static int check_device(void)
{
    struct buffer b;
    b.length = 1;
    b.bytes[0] = 7;
    struct device dev = {0, 17, {failed, 0, EIO}};
    struct buffer full = {{1, 2, 3, 4, 5}, 5};
    if (append_once(&b, 0, device_read, &dev).status != no_offer ||
        append_once(&full, 1, device_read, &dev).status != no_offer || dev.calls != 0)
        return 14;
    struct reply r = append_once(&b, 1, device_read, &dev);
    if (r.status != failed || r.error != EIO || b.length != 1 || dev.next != 18)
        return 1;

    /* Two would fit in the allocation, but only one byte was offered. */
    dev.report = (struct reply){data, 2, 0};
    if (append_once(&b, 1, device_read, &dev).status != bad_report || b.length != 1)
        return 2;

    dev.report = (struct reply){data, 1, 0};
    if (append_once(&b, 1, device_read, &dev).status != data ||
        b.length != 2 || b.bytes[0] != 7 || b.bytes[1] != 19)
        return 3;
    return 0;
}

int main(void)
{
    int device_result = check_device();
    if (device_result != 0)
        return device_result;

    int ends[2];
    if (pipe(ends) == -1)
        return 4;
    int flags = fcntl(ends[0], F_GETFL);
    if (flags == -1 || fcntl(ends[0], F_SETFL, flags | O_NONBLOCK) == -1)
        return 5;

    struct buffer b;
    b.length = 1;
    b.bytes[0] = 7;
    if (append_once(&b, 3, pipe_read, &ends[0]).status != would_block || b.length != 1)
        return 6;

    unsigned char input[] = {0, 42};
    if (write(ends[1], input, 1) != 1)
        return 7;
    if (append_once(&b, 0, pipe_read, &ends[0]).status != no_offer)
        return 8;
    struct reply first = append_once(&b, 3, pipe_read, &ends[0]);
    if (first.status != data || first.count != 1 || b.length != 2 || b.bytes[1] != 0)
        return 9;

    if (write(ends[1], input + 1, 1) != 1 || close(ends[1]) == -1)
        return 10;
    struct reply second = append_once(&b, 9, pipe_read, &ends[0]);
    const unsigned char expected[] = {7, 0, 42};
    if (second.status != data || second.count != 1 || b.length != sizeof expected ||
        memcmp(b.bytes, expected, sizeof expected) != 0)
        return 11;
    if (append_once(&b, 2, pipe_read, &ends[0]).status != end || b.length != sizeof expected)
        return 12;
    return close(ends[0]) == -1 ? 13 : 0;
}
