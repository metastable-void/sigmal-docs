#include "sigmal.h"
#include <stdio.h>

static void receive(void *context, sigmal_status status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit,
                    size_t start, size_t end)
{
    (void)unit;
    if (status != SIGMAL_OK) {
        fprintf(stderr, "input bytes %zu..%zu: ", start, end);
        if (message.len)
            fwrite(message.ptr, 1, message.len, stderr);
        fputc('\n', stderr);
        return;
    }
    int *saved = context;
    *saved = output.len && fwrite(output.ptr, 1, output.len, stdout) == output.len
             && fflush(stdout) == 0;
}

int main(void)
{
    static const uint8_t source[] = "value : .machine.U32 = 42; value";
    static const uint8_t name[] = "answer";
    int saved = 0;
    sigmal_status status = sigmal_compile(
        (sigmal_bytes){source, sizeof source - 1}, NULL, 0, SIGMAL_LINK,
        (sigmal_bytes){name, sizeof name - 1}, 0, SIGMAL_WASM32, receive, &saved);
    return status != SIGMAL_OK || !saved;
}
