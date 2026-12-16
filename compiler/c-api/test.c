/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#include "sigmal.h"
#include "identity-fixture.h"
#include <assert.h>
#include <string.h>
#define B(s) (sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1}
typedef struct { int called, status, has_ir, named_unit; size_t start, end, output_len; } result;
static void receive(void *ctx, int32_t status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    result *r = ctx;
    size_t i;
    assert((output.ptr == NULL) == (output.len == 0));
    assert((message.ptr == NULL) == (message.len == 0));
    assert((unit.ptr == NULL) == (unit.len == 0));
    r->named_unit = unit.len == 4 && memcmp(unit.ptr, "test", 4) == 0;
    r->output_len = output.len;
    r->called++; r->status = status; r->start = start; r->end = end;
    for (i = 0; i + 10 <= output.len; ++i)
        if (memcmp(output.ptr + i, "ret i32 42", 10) == 0) r->has_ir = 1;
}
int main(void) {
    sigmal_bytes source = B("&{ ... } = .machine; answer : U32 = wrapAdd 40 2; answer");
    sigmal_bytes empty = { 0, 0 }, bad = { 0, 1 };
    sigmal_unit units[] = {{ B("test"), B("42") }};
    result r = {0};
    sigmal_bytes counter = B("N = .std.core.Nat; W = .machine.U32; "
        "go = \\ (n : N) -> W = ^ n { Zero => 42; S(k) => go k; }; go 4096");
    assert(sigmal_compile(counter, 0, 0, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.has_ir);
    r = (result){0};
    sigmal_bytes identity = { identity_source, sizeof identity_source };
    sigmal_bytes invalid_identity = { invalid_identity_source, sizeof invalid_identity_source };
    assert(sigmal_compile(identity, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(invalid_identity, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 2);
    r = (result){0};
    assert(sigmal_compile(source, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.status == SIGMAL_OK);
    assert(sigmal_compile(source, 0, 0, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.has_ir);
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(B("unused = missing; 42"), 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.end > r.start && r.end <= sizeof("unused = missing; 42") - 1);
    assert(sigmal_compile(bad, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.status == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B(".absent"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_INPUT_MISSING);
    assert(sigmal_compile(B("x = 1.5; x"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(B("x : .std.core.Int = 1.5; x"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(sigmal_compile(B("1e-39"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_CHECK_INCOMPLETE);
    r.has_ir = 0;
    assert(sigmal_compile(B("_ (.machine.U32) = 40; .machine.wrapAdd _ 2"), units, 1, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.has_ir);
    assert(sigmal_compile(B(".machine.wrapAdd _ 2"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.start == 17 && r.end == 18);
    assert(sigmal_compile(B("@{ .std.core.TextSym \"key\" } = 3; 42"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    units[0].source = B("\xef\xbb\xbfU = #{ Z; };\r\n\xe2\x80\x83U.Bad");
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.named_unit && r.start == 22 && r.end == 25);
    units[0].source = B("&{ id = .id; }");
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_INPUT_MISSING);
    assert(r.named_unit && r.start == 9 && r.end == 11);
    {
        sigmal_unit table[] = {{ B("test"), B("&{ id=.x.no; }") }, { B("x"), B("&{ id = 7; }") }};
        assert(sigmal_compile(B(".test"), table, 2, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
        assert(r.named_unit && r.start == 9 && r.end == 11);
        table[1] = table[0];
        assert(sigmal_compile(B("0"), table, 2, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.named_unit && r.start == 0 && r.end == 0);
    }
    assert(sigmal_compile(B("missing"), 0, 0, 99, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_LINK, B("answer"), 0, 99, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_IR, B("answer"), 65, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_IR, B("answer"), 64, 99, receive, &r) == SIGMAL_REJECTED);
    assert(sigmal_compile(B(".missing"), 0, 0, SIGMAL_IR, B(""), 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(source, 0, 0, SIGMAL_CHECK, empty, 65, 99, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(source, 0, 0, SIGMAL_IR, B("answer"), 0, 99, receive, &r) == SIGMAL_OK);
    {
        sigmal_unit reserved = { B("std"), B("0") };
        assert(sigmal_compile(source, &reserved, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    }
    units[0].source = B("missing");
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.named_unit && r.start == 0 && r.end == 7);
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("one");
        req.source = B("&{ U32; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) "
            "(ops : &{ getWord : U32 -> (U32 -> R) -> R; }) -> R = ops.getWord 42 done");
        sigmal_word_import calls[] = {{B("getWord"), 1}, {B("getWord"), 2}};
        r = (result){0};
        assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_OK);
        assert(r.called == 1 && r.output_len);
        assert(sigmal_build_calls(&req, calls, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_calls(&req, NULL, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_calls(&req, calls, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_calls(&req, calls + 1, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = B("other");
        assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = empty;
        req.operation = SIGMAL_CHECK;
        assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.called == 7 && r.output_len == 0);
        req.operation = SIGMAL_OBJECT;
        for (int target = SIGMAL_WASM32; target <= SIGMAL_X86_64; ++target) {
            req.target = target;
#ifdef TEST_LLVM
            assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_OK);
            assert(r.output_len);
#else
            assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
#endif
        }
    }
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("visit");
        req.source = B("&{ U8; U32; widen; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) "
            "(ops : &{ load : U32 -> (U8 -> R) -> R; notify : U32 -> (U32 -> R) -> R; }) "
            "-> R = ops.load 0 \\ (x : U8) -> R = ops.notify (widen x) done");
        sigmal_binding ops[] = {
            {B("notify"), SIGMAL_CALLBACK_U32, 1}, {B("load"), SIGMAL_LOAD_U8, 0}
        };
        r = (result){0};
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_OK);
        assert(r.output_len != 0 && r.called == 1);
        ops[0].kind = SIGMAL_CALL_U32;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_OK);
        ops[0].kind = SIGMAL_CALLBACK_U32;
        assert(sigmal_build_operations(&req, ops, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, ops, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, NULL, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, ops, SIZE_MAX, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].kind = SIGMAL_STORE_U8;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].kind = 99;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].kind = SIGMAL_LOAD_U8;
        ops[1].arity = 1;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].arity = 0;
        req.operation = SIGMAL_CHECK;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.called == 10 && r.output_len == 0);
    }
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("sum");
        req.source = B("&{ U8; U32; wrapAdd; widen; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) "
            "(ops : &{ scan : U32 -> U32 -> (U32 -> U8 -> U32) -> U32 -> (U32 -> R) -> R; }) "
            "-> R = ops.scan 1 2 (\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0 done");
        sigmal_binding scan = {B("scan"), SIGMAL_FOLD_U8, 0};
        r = (result){0};
        assert(sigmal_build_operations(&req, &scan, 1, receive, &r) == SIGMAL_OK);
        assert(r.output_len != 0 && r.called == 1);
        scan.arity = 1;
        assert(sigmal_build_operations(&req, &scan, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        scan.arity = 0;
        req.arity = 64;
        assert(sigmal_build_operations(&req, &scan, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.output_len == 0 && r.called == 3);
    }
    {
        int target, operation, repeat;
        for (target = SIGMAL_WASM32; target <= SIGMAL_X86_64; ++target)
            for (operation = SIGMAL_OBJECT; operation <= SIGMAL_LINK; ++operation)
                for (repeat = 0; repeat < 2; ++repeat) {
#ifdef TEST_LLVM
                    assert(sigmal_compile(source, 0, 0, operation, B("answer"), 0, target, receive, &r) == SIGMAL_OK);
                    assert(r.status == SIGMAL_OK && r.output_len > 0);
#else
                    assert(sigmal_compile(source, 0, 0, operation, B("answer"), 0, target, receive, &r) == SIGMAL_REQUEST_FAILED);
                    assert(r.status == SIGMAL_REQUEST_FAILED && r.output_len == 0);
#endif
                }
    }
    {
        sigmal_request request = {0};
        request.source = B("\\ (x : .machine.U32) -> .machine.U32 = x");
        request.operation = SIGMAL_IR;
        request.export_name = B("answer");
        request.import_u32 = B("other");
        assert(sigmal_build(&request, receive, &r) == SIGMAL_OK);
        assert(r.output_len > 0);
        request.import_u32 = request.export_name;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        request.import_u32 = B("other");
        request.object_count = 1;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        request.operation = SIGMAL_LINK;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build(NULL, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build(&request, NULL, &r) == SIGMAL_REQUEST_FAILED);
#ifdef TEST_LLVM
        sigmal_object input = {B("test"), NULL};
        request.objects = &input;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_INPUT_MISSING);
        assert(r.named_unit && r.output_len == 0);
        input.contents = &empty;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.named_unit && r.output_len == 0);
#endif
    }
    {
        sigmal_bytes fold = B("&{ ... } = .machine; foldBytes (\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0");
        sigmal_request req = {0};
        req.source = fold;
        req.export_name = B("sum");
        req.operation = SIGMAL_BYTES_IR;
        req.import_u32 = B("other");
        assert(sigmal_build(&req, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = empty;
        req.object_count = 1;
        assert(sigmal_build(&req, receive, &r) == SIGMAL_REQUEST_FAILED);
        sigmal_bytes update = B("&{ ... } = .machine;"
            "\\ (bs : Bytes) (n : U32) -> M U32 = foldBytes "
            "(\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) n bs");
        assert(sigmal_compile(update, 0, 0, SIGMAL_BYTES_IR, B("update"), 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.object_count = 0;
        req.source = update;
        req.arity = 1;
        sigmal_word_import call = {B("f"), 1};
        sigmal_binding load = {B("load"), SIGMAL_LOAD_U8, 0};
        assert(sigmal_build_calls(&req, &call, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, &load, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        /* A valid request reaches source checking. Wider requests fail first. */
        assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_BYTES_IR, B("update"), 62, 0, receive, &r) == SIGMAL_REJECTED);
        const size_t excessive[] = {63, 64, SIZE_MAX};
        for (size_t i = 0; i < sizeof excessive / sizeof *excessive; ++i)
            assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_BYTES_IR, B("update"),
                                  excessive[i], 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.output_len == 0);
        assert(sigmal_compile(fold, 0, 0, SIGMAL_BYTES_IR, B("sum"), 0, 99, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_compile(fold, 0, 0, SIGMAL_BYTES_LINK, B("sum"), 2, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        for (int t = SIGMAL_WASM32; t <= SIGMAL_X86_64; ++t) {
            assert(sigmal_compile(update, 0, 0, SIGMAL_BYTES_IR, B("update"), 1, t, receive, &r) == SIGMAL_OK);
            assert(r.output_len > 0);
            assert(sigmal_compile(fold, 0, 0, SIGMAL_BYTES_IR, B("sum"), 0, t, receive, &r) == SIGMAL_OK);
            assert(r.output_len > 0);
            for (int op = SIGMAL_BYTES_OBJECT; op <= SIGMAL_BYTES_LINK; ++op) {
#ifdef TEST_LLVM
                assert(sigmal_compile(update, 0, 0, op, B("update"), 1, t, receive, &r) == SIGMAL_OK);
                assert(r.output_len > 0);
                assert(sigmal_compile(fold, 0, 0, op, B("sum"), 0, t, receive, &r) == SIGMAL_OK);
                assert(r.output_len > 0);
#else
                assert(sigmal_compile(fold, 0, 0, op, B("sum"), 0, t, receive, &r) == SIGMAL_REQUEST_FAILED);
#endif
            }
        }
    }
    return 0;
}
