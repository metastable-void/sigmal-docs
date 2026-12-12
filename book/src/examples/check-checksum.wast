(register "subject")
(module $caller
  (import "subject" "memory" (memory 1 1))
  (import "subject" "checksum" (func $sum (param i32 i32) (result i32)))
  (data (i32.const 32768) "\11\2a\ff")
  (export "call" (func $sum)))
(assert_return (invoke $caller "call" (i32.const 32768) (i32.const 3)) (i32.const 314))
(assert_return (invoke $caller "call" (i32.const 32769) (i32.const 2)) (i32.const 297))
(assert_return (invoke $caller "call" (i32.const 65536) (i32.const 0)) (i32.const 0))
