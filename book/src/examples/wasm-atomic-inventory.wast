;; The atomic instructions of wasm32 on one shared memory page, and each way they trap.
;; Run with: wast2json --enable-threads wasm-atomic-inventory.wast -o atomics.json
;;           spectest-interp --enable-threads atomics.json
(module
  (memory 1 1 shared)
  (func (export "load") (param i32) (result i32) (i32.atomic.load (local.get 0)))
  (func (export "store") (param i32 i32) (i32.atomic.store (local.get 0) (local.get 1)))
  (func (export "add") (param i32 i32) (result i32) (i32.atomic.rmw.add (local.get 0) (local.get 1)))
  (func (export "sub") (param i32 i32) (result i32) (i32.atomic.rmw.sub (local.get 0) (local.get 1)))
  (func (export "and") (param i32 i32) (result i32) (i32.atomic.rmw.and (local.get 0) (local.get 1)))
  (func (export "or") (param i32 i32) (result i32) (i32.atomic.rmw.or (local.get 0) (local.get 1)))
  (func (export "xor") (param i32 i32) (result i32) (i32.atomic.rmw.xor (local.get 0) (local.get 1)))
  (func (export "xchg") (param i32 i32) (result i32) (i32.atomic.rmw.xchg (local.get 0) (local.get 1)))
  (func (export "cmpxchg") (param i32 i32 i32) (result i32)
    (i32.atomic.rmw.cmpxchg (local.get 0) (local.get 1) (local.get 2)))
  (func (export "add8") (param i32 i32) (result i32) (i32.atomic.rmw8.add_u (local.get 0) (local.get 1)))
  (func (export "load64") (param i32) (result i64) (i64.atomic.load (local.get 0)))
  (func (export "add64") (param i32 i64) (result i64) (i64.atomic.rmw.add (local.get 0) (local.get 1))))

;; A read-modify-write returns the value it replaced and wraps at the width.
(assert_return (invoke "store" (i32.const 0) (i32.const 0xffffffff)))
(assert_return (invoke "add" (i32.const 0) (i32.const 2)) (i32.const 0xffffffff))
(assert_return (invoke "load" (i32.const 0)) (i32.const 1))
(assert_return (invoke "sub" (i32.const 0) (i32.const 2)) (i32.const 1))
(assert_return (invoke "and" (i32.const 0) (i32.const 0xff)) (i32.const 0xffffffff))
(assert_return (invoke "or" (i32.const 0) (i32.const 0x100)) (i32.const 0xff))
(assert_return (invoke "xor" (i32.const 0) (i32.const 0x1ff)) (i32.const 0x1ff))
(assert_return (invoke "xchg" (i32.const 0) (i32.const 7)) (i32.const 0))
;; A compare-exchange returns the old value and stores only when it equals the expected one.
(assert_return (invoke "cmpxchg" (i32.const 0) (i32.const 8) (i32.const 9)) (i32.const 7))
(assert_return (invoke "load" (i32.const 0)) (i32.const 7))
(assert_return (invoke "cmpxchg" (i32.const 0) (i32.const 7) (i32.const 9)) (i32.const 7))
(assert_return (invoke "load" (i32.const 0)) (i32.const 9))
;; A narrow form changes its own bytes and returns the old value zero-extended.
(assert_return (invoke "store" (i32.const 8) (i32.const 0x1ff)))
(assert_return (invoke "add8" (i32.const 8) (i32.const 1)) (i32.const 0xff))
(assert_return (invoke "load" (i32.const 8)) (i32.const 0x100))
(assert_return (invoke "add64" (i32.const 16) (i64.const -1)) (i64.const 0))
(assert_return (invoke "load64" (i32.const 16)) (i64.const -1))
;; An address that is not a multiple of the access size traps, as does one past the memory.
(assert_trap (invoke "load" (i32.const 2)) "unaligned atomic")
(assert_trap (invoke "add" (i32.const 1) (i32.const 1)) "unaligned atomic")
(assert_trap (invoke "load64" (i32.const 4)) "unaligned atomic")
(assert_return (invoke "add8" (i32.const 9) (i32.const 0)) (i32.const 1))
(assert_trap (invoke "load" (i32.const 65536)) "out of bounds memory access")
(assert_trap (invoke "cmpxchg" (i32.const 65536) (i32.const 0) (i32.const 0)) "out of bounds memory access")
