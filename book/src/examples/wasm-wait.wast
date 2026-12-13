;; Run with wasmtime wast -W threads=y wasm-wait.wast
;; Both actors import the same memory.
(module $area (memory (export "page") 1 1 shared))
(register "area" $area)
(module
  (import "area" "page" (memory 1 1 shared))
  (func (export "wait32") (param i32 i32) (result i32)
    (memory.atomic.wait32 (local.get 0) (local.get 1) (i64.const 0)))
  (func (export "wait64") (param i32 i64) (result i32)
    (memory.atomic.wait64 (local.get 0) (local.get 1) (i64.const 0)))
  (func (export "set") (i64.atomic.store (i32.const 32) (i64.const 0x100000000)))
  (func $notify (export "notify") (param i32 i32) (result i32)
    (memory.atomic.notify (local.get 0) (local.get 1)))

  ;; The worker might start after the first notification. Try up to 5000
  ;; times, yielding on an unrelated word between attempts.
  (func (export "wake") (param $address i32) (param $limit i32) (result i32)
    (local $left i32) (local $woken i32)
    (local.set $left (i32.const 5000))
    (loop $try
      (if (local.tee $woken (call $notify (local.get $address) (local.get $limit)))
        (then (return (local.get $woken))))
      (drop (memory.atomic.wait32 (i32.const 64) (i32.const 0) (i64.const 1000000)))
      (br_if $try (local.tee $left (i32.sub (local.get $left) (i32.const 1)))))
    (i32.const 0)))

;; All bytes start at zero. A mismatch wins even when the timeout is zero.
(assert_return (invoke "wait32" (i32.const 65532) (i32.const 1)) (i32.const 1))
(assert_return (invoke "notify" (i32.const 65532) (i32.const 1)) (i32.const 0))
(assert_return (invoke "wait32" (i32.const 65532) (i32.const 0)) (i32.const 2))
(assert_return (invoke "wait64" (i32.const 65528) (i64.const 0x100000000)) (i32.const 1))
(assert_return (invoke "wait64" (i32.const 65528) (i64.const 0)) (i32.const 2))

;; At the same address only the 64-bit comparison sees the upper word.
(invoke "set")
(assert_return (invoke "wait32" (i32.const 32) (i32.const 0)) (i32.const 2))
(assert_return (invoke "wait64" (i32.const 32) (i64.const 0)) (i32.const 1))

(assert_trap (invoke "wait32" (i32.const 2) (i32.const 1)) "unaligned atomic")
(assert_trap (invoke "wait64" (i32.const 4) (i64.const 1)) "unaligned atomic")
(assert_trap (invoke "notify" (i32.const 2) (i32.const 1)) "unaligned atomic")
(assert_trap (invoke "wait32" (i32.const 65536) (i32.const 0)) "out of bounds memory access")
(assert_trap (invoke "wait64" (i32.const 65536) (i64.const 0)) "out of bounds memory access")
(assert_trap (invoke "notify" (i32.const 65536) (i32.const 1)) "out of bounds memory access")

(thread $worker (shared (module $area))
  (module
    (import "area" "page" (memory 1 1 shared))
    (func (export "first") (result i32)
      (memory.atomic.wait32 (i32.const 8) (i32.const 0) (i64.const 5000000000)))
    (func (export "second") (result i32)
      (memory.atomic.wait64 (i32.const 16) (i64.const 0) (i64.const 5000000000))))
  (assert_return (invoke "first") (i32.const 0))
  (assert_return (invoke "second") (i32.const 0)))
(assert_return (invoke "notify" (i32.const 8) (i32.const 0)) (i32.const 0))
(assert_return (invoke "wake" (i32.const 8) (i32.const 1)) (i32.const 1))
(assert_return (invoke "wake" (i32.const 16) (i32.const -1)) (i32.const 1))
(wait $worker)
(assert_return (invoke "wait32" (i32.const 8) (i32.const 0)) (i32.const 2))
(assert_return (invoke "wait64" (i32.const 16) (i64.const 0)) (i32.const 2))

;; No host waiter exists on this unshared memory.
(module
  (memory 1)
  (func (export "wait32") (result i32)
    (memory.atomic.wait32 (i32.const 0) (i32.const 1) (i64.const 0)))
  (func (export "wait64") (result i32)
    (memory.atomic.wait64 (i32.const 0) (i64.const 0) (i64.const 0)))
  (func (export "notify") (param i32) (result i32)
    (memory.atomic.notify (local.get 0) (i32.const 1))))
(assert_trap (invoke "wait32") "atomic wait on non-shared memory")
(assert_trap (invoke "wait64") "atomic wait on non-shared memory")
(assert_return (invoke "notify" (i32.const 0)) (i32.const 0))
(assert_trap (invoke "notify" (i32.const 2)) "unaligned atomic")
(assert_trap (invoke "notify" (i32.const 65536)) "out of bounds memory access")
