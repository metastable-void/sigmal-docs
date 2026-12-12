#include <stddef.h>
#include <stdint.h>

extern uint32_t checksum(const uint8_t *data, size_t len);

int main(void)
{
    const uint8_t data[] = {17, 42, 255};
    return checksum(data, sizeof data) != 314
        || checksum(data + 1, 2) != 297
        || checksum(NULL, 0) != 0;
}
