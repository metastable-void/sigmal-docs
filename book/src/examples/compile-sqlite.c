// SPDX-License-Identifier: CC0-1.0
// Build id32 from a pinned set of SQLite rows, using the public C interface.
#include "sigmal.h"
#ifdef NDEBUG
#error This fixture needs assertions enabled
#endif
#include <assert.h>
#include <sqlite3.h>
#include <stdio.h>
#include <string.h>

#define BYTES(s) ((sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1})

struct store {
    sqlite3 *db;
    int live, pinned, evict;
};

static void execute(sqlite3 *db, const char *sql) {
    assert(sqlite3_exec(db, sql, NULL, NULL, NULL) == SQLITE_OK);
}

/* A name is also its logical unit ID in this store. Only the source bytes
   can be evicted. An absent binding and an unavailable read differ. */
static sigmal_status lookup(void *ctx, int32_t kind, sigmal_bytes key, sigmal_bytes site,
                            sigmal_offer offer, void *sink) {
    struct store *s = ctx;
    if (kind != SIGMAL_LOOKUP_TEXT && kind != SIGMAL_LOOKUP_READ)
        return SIGMAL_INPUT_MISSING;
    assert(site.len == 0);
    const char *sql = kind == SIGMAL_LOOKUP_TEXT
        ? "SELECT name FROM units WHERE revision = ? AND name = ?"
        : "SELECT source FROM units WHERE revision = ? AND name = ?";
    sqlite3_stmt *stmt = NULL;
    sigmal_status status = SIGMAL_PROVIDER_FAILED;
    if (sqlite3_prepare_v2(s->db, sql, -1, &stmt, NULL) != SQLITE_OK)
        return status;
    const char *name = key.len ? (const char *)key.ptr : "";
    if (sqlite3_bind_int(stmt, 1, s->pinned) == SQLITE_OK &&
        sqlite3_bind_text64(stmt, 2, name, key.len, SQLITE_STATIC, SQLITE_UTF8) == SQLITE_OK) {
        int step = sqlite3_step(stmt);
        if (step == SQLITE_DONE && kind == SIGMAL_LOOKUP_TEXT)
            status = SIGMAL_INPUT_MISSING;
        if (step == SQLITE_ROW && sqlite3_column_type(stmt, 0) != SQLITE_NULL) {
            const uint8_t *data = sqlite3_column_blob(stmt, 0);
            int size = sqlite3_column_bytes(stmt, 0);
            if (data)
                status = offer(sink, (sigmal_bytes){data, (size_t)size});
            else if (size == 0 && sqlite3_errcode(s->db) != SQLITE_NOMEM)
                status = SIGMAL_OK;
        }
    }
    if (sqlite3_finalize(stmt) != SQLITE_OK)
        return SIGMAL_PROVIDER_FAILED;

    /* Advance the live revision between resolving .impl and reading it. */
    if (status == SIGMAL_OK && kind == SIGMAL_LOOKUP_TEXT &&
        key.len == 4 && !memcmp(key.ptr, "impl", 4)) {
        s->live = 2;
        if (s->evict)
            execute(s->db, "UPDATE units SET source = NULL WHERE revision = 1 AND name = 'impl'");
    }
    return status;
}

struct result {
    const char *path;
    sigmal_status expected;
    int calls;
};

static void receive(void *ctx, sigmal_status status, sigmal_bytes output, sigmal_bytes message,
                    sigmal_bytes unit, size_t start, size_t end) {
    struct result *result = ctx;
    (void)unit;
    (void)start;
    (void)end;
    assert(++result->calls == 1 && status == result->expected);
    if (status != SIGMAL_OK) {
        assert(!output.ptr && !output.len && message.len);
        return;
    }
    assert(result->path != NULL);
    FILE *file = fopen(result->path, "wb");
    assert(file && output.len);
    assert(fwrite(output.ptr, 1, output.len, file) == output.len);
    assert(fclose(file) == 0);
}

static void build(struct store *s, int target, const char *path, sigmal_status expected) {
    s->pinned = s->live;
    sqlite3_stmt *stmt = NULL;
    const char *sql = "SELECT source FROM units WHERE revision = ? AND name = 'entry'";
    assert(sqlite3_prepare_v2(s->db, sql, -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_bind_int(stmt, 1, s->pinned) == SQLITE_OK && sqlite3_step(stmt) == SQLITE_ROW);
    uint8_t entry[sizeof(".impl") - 1];
    const void *src = sqlite3_column_blob(stmt, 0);
    assert(src && sqlite3_column_bytes(stmt, 0) == sizeof entry);
    memcpy(entry, src, sizeof entry);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    sigmal_request request = {0};
    request.source = (sigmal_bytes){entry, sizeof entry};
    request.operation = SIGMAL_LINK;
    request.export_name = BYTES("id32");
    request.arity = 1;
    request.target = target;
    sigmal_resolver resolver = {{0}, lookup, s};
    struct result result = {path, expected, 0};
    assert(sigmal_build_resolved(&request, &resolver, NULL, 0, receive, &result) == expected);
    assert(result.calls == 1);
}

int main(void) {
    struct store s = {0};
    assert(sqlite3_open(":memory:", &s.db) == SQLITE_OK);
    execute(s.db, "CREATE TABLE units(revision INTEGER, name TEXT, source BLOB, "
                  "PRIMARY KEY(revision, name));"
                  "INSERT INTO units VALUES(1,'entry','.impl'),(1,'word','.machine.U32'),"
                  "(1,'impl','\\ (x : .word) -> .word = x');"
                  "INSERT INTO units SELECT 2, name, source FROM units WHERE revision = 1;"
                  "UPDATE units SET source = '\\ (x : .word) -> .word = 0' "
                  "WHERE revision = 2 AND name = 'impl'");
    for (int wasm = 0; wasm <= 1; ++wasm) {
        int target = wasm ? SIGMAL_WASM32 : SIGMAL_X86_64;
        s.live = 1;
        build(&s, target, wasm ? "A.wasm" : "A.so", SIGMAL_OK);
        assert(s.live == 2);
        build(&s, target, wasm ? "C.wasm" : "C.so", SIGMAL_OK);

        s.live = 1;
        s.evict = 1;
        build(&s, target, NULL, SIGMAL_PROVIDER_FAILED);
        assert(s.live == 2);
        s.evict = 0;
        execute(s.db, "UPDATE units SET source = '\\ (x : .word) -> .word = x' "
                      "WHERE revision = 1 AND name = 'impl'");
        s.live = 1;
        build(&s, target, wasm ? "retry.wasm" : "retry.so", SIGMAL_OK);
    }
    assert(sqlite3_close(s.db) == SQLITE_OK);
}
