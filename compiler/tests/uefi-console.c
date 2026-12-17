/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* Exercise the x64 firmware ABI with controlled replies on the build host. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define EFIAPI __attribute__((ms_abi))
#define INVALID UINT64_C(0x8000000000000002)
#define UNSUPPORTED UINT64_C(0x8000000000000003)
#define DEVICE_ERROR UINT64_C(0x8000000000000007)

struct console {
    void *reset;
    uint64_t (EFIAPI *output_string)(struct console *, const uint16_t *);
    unsigned calls, stop;
    uint64_t reply;
    uint16_t seen[10];
};
struct table {
    uint64_t signature;
    uint32_t revision, header_size;
    uint8_t reserved[48];
    struct console *con_out;
};
_Static_assert(offsetof(struct table, con_out) == 64, "x64 EFI_SYSTEM_TABLE");
_Static_assert(offsetof(struct console, output_string) == 8, "x64 text output");
extern uint64_t EFIAPI efi_main(void *, struct table *);
extern uint64_t probe(struct table *, uint32_t);

static uint64_t EFIAPI output(struct console *out, const uint16_t *s) {
    assert(out->calls < 10 && s[0] && !s[1]);
    out->seen[out->calls++] = s[0];
    return out->calls == out->stop ? out->reply : 0;
}

int main(void) {
    struct console out = {0};
    struct table table = { .signature = UINT64_C(0x5453595320494249),
                           .header_size = sizeof table };
    int image = 0;
    assert(efi_main(NULL, &table) == INVALID);
    assert(efi_main(&image, NULL) == INVALID);
    assert(efi_main(&image, &table) == UNSUPPORTED);
    table.con_out = &out;
    assert(efi_main(&image, &table) == UNSUPPORTED);
    out.output_string = output;
    table.header_size = 71;
    assert(efi_main(&image, &table) == UNSUPPORTED);
    table.header_size = sizeof table;
    table.signature--;
    assert(efi_main(&image, &table) == INVALID);
    table.signature++;
    assert(out.calls == 0);

    /* A warning and an error both stop the program at the first such reply. */
    const uint64_t replies[] = {1, DEVICE_ERROR};
    for (unsigned i = 0; i < 2; ++i) {
        for (unsigned stop = 1; stop <= 11; ++stop) {
            out.calls = 0;
            out.stop = stop;
            out.reply = replies[i];
            assert(efi_main(&image, &table) == (stop <= 10 ? out.reply : 0));
            assert(out.calls == (stop <= 10 ? stop : 10));
            for (unsigned j = 0; j < out.calls; ++j)
                assert(out.seen[j] == "Sigmal42\r\n"[j]);
        }
    }

    /* Exercise the character boundary independently of the fixed greeting. */
    const uint32_t invalid[] = {0, 0xd800, 0xdfff, 0x10000, 0x10ffff, UINT32_MAX};
    out.calls = 0;
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i)
        assert(probe(&table, invalid[i]) == INVALID);
    assert(out.calls == 0);
    const uint16_t valid[] = {1, 0xe9, 0xd7ff, 0xe000, 0xffff};
    for (size_t i = 0; i < sizeof valid / sizeof *valid; ++i) {
        assert(probe(&table, valid[i]) == 0);
        assert(out.calls == i + 1 && out.seen[i] == valid[i]);
    }
    return 0;
}
