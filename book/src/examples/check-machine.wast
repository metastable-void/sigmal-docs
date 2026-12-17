;; The harness registers each linked module under its test name.
(module $caller
  (import "ram" "store_delta" (func $delta (param i32 i32) (result i32)))
  (import "ram" "memory" (memory 1))
  (func (export "run") (param $offset i32) (param $old i32) (result i32 i32 i32)
    (local $parent i32)
    ;; Use a fresh page outside the linker's stack and data.
    (local.set $parent (i32.shl (memory.grow (i32.const 1)) (i32.const 16)))
    (i32.store8 offset=4 (local.get $parent) (local.get $old))
    (call $delta (local.get $parent) (i32.add (local.get $parent) (local.get $offset)))
    (i32.load8_u offset=4 (local.get $parent))
    (i32.load8_u offset=5 (local.get $parent))))
(assert_return (invoke $caller "run" (i32.const 5) (i32.const 17))
  (i32.const 0) (i32.const 17) (i32.const 42))
(assert_return (invoke $caller "run" (i32.const 4) (i32.const 17))
  (i32.const 25) (i32.const 42) (i32.const 0))
(assert_return (invoke $caller "run" (i32.const 4) (i32.const 255))
  (i32.const -213) (i32.const 42) (i32.const 0))

(module $client
  (import "device" "read_second" (func $second (param i32 i32) (result i32)))
  (import "device" "__indirect_function_table" (table 1 funcref))
  (import "device" "memory" (memory 1))
  (elem declare func $read)
  (func $read (param $state i32) (result i32)
    (local $i i32)
    (local.set $i (i32.load (local.get $state)))
    (i32.store (local.get $state) (i32.add (local.get $i) (i32.const 1)))
    (select (i32.const 17) (i32.const 42) (i32.eqz (local.get $i))))
  (func (export "run") (result i32 i32)
    (local $cursor i32) (local $slot i32)
    (local.set $cursor (i32.shl (memory.grow (i32.const 1)) (i32.const 16)))
    (local.set $slot (table.grow (ref.func $read) (i32.const 1)))
    (call $second (local.get $slot) (local.get $cursor))
    (i32.load (local.get $cursor))))
(assert_return (invoke $client "run") (i32.const 42) (i32.const 2))
(assert_return (invoke $client "run") (i32.const 42) (i32.const 2))

(module $visitor
  (import "visit" "observe" (func $observe (param i32 i32 i32 i32 i32) (result i32)))
  (import "visit" "__indirect_function_table" (table 1 funcref))
  (import "visit" "memory" (memory 1))
  (elem declare func $change)
  (func $change (param $p i32) (param $i i32) (param $value i32) (result i32)
    (i32.store8 (i32.add (local.get $p) (local.get $i)) (i32.const 42))
    (local.get $value))
  (func (export "visit") (result i32 i32)
    (local $p i32) (local $slot i32)
    (local.set $p (i32.shl (memory.grow (i32.const 1)) (i32.const 16)))
    (local.set $slot (table.grow (ref.func $change) (i32.const 1)))
    (i32.store8 offset=1 (local.get $p) (i32.const 255))
    (call $observe (local.get $slot) (local.get $p) (local.get $p) (i32.const 1) (i32.const 2))
    (i32.load8_u offset=1 (local.get $p)))
  (func (export "skip") (result i32)
    (call $observe (i32.const 0) (i32.const 0) (i32.const 0) (i32.const -1) (i32.const 0))))
(assert_return (invoke $visitor "visit") (i32.const 297) (i32.const 42))
(assert_return (invoke $visitor "skip") (i32.const -1))

;; Fill the last twelve bytes of the slice adapter's exchange buffer.
(module
  (import "update" "memory" (memory 1 1))
  (data (i32.const 65524) "123456789\00\80\ff"))

;; byteDigest has its own memory. Every nonempty suffix ends at 65535.
(module
  (import "digest" "memory" (memory 1 1))
  (data (i32.const 65529) "\00\80\ff\01\02\03\04"))

;; The C string tests read each subrange, including an empty one at 65536.
(module
  (import "terminated" "memory" (memory 1 1))
  (data (i32.const 65528) "A\00B\00\ff\00\00\80"))

;; Put the last byte of the test buffer at the end of linear memory.
(module $patcher
  (import "patch" "patchDelta" (func $patch (param i32 i32 i32 i32 i32) (result i32)))
  (import "patch" "memory" (memory 1))
  (global $p (mut i32) (i32.const 0))
  (func $init
    (global.set $p (i32.add (i32.shl (memory.grow (i32.const 1)) (i32.const 16)) (i32.const 65528))))
  (start $init)
  (func (export "patch") (param $start i32) (param $len i32) (param $slot i32) (param $value i32)
      (result i32 i64)
    (i64.store (global.get $p) (i64.const 0x020180ff00110700))
    (call $patch (global.get $p) (i32.add (global.get $p) (local.get $slot))
      (local.get $start) (local.get $len) (local.get $value))
    (i64.load (global.get $p))))
(assert_return (invoke $patch "patchDelta" (i32.const 0) (i32.const 0)
  (i32.const -1) (i32.const 0) (i32.const 42)) (i32.const 0))

;; The Rust test driver supplies the assertions for these nine bytes.
(module $decoder
  (import "reader" "readWord" (func $read (param i32 i32 i32 i32 i32 i32 i32) (result i32)))
  (import "reader" "memory" (memory 1))
  (import "reader" "__indirect_function_table" (table 1 funcref))
  (elem declare func $fail)
  (global $p (mut i32) (i32.const 0))
  (global $slot (mut i32) (i32.const 0))
  (func $fail (param $state i32) (param $code i32) (result i32)
    (i32.store (local.get $state)
      (i32.or (i32.shl (i32.load (local.get $state)) (i32.const 4)) (local.get $code)))
    (i32.const -1))
  (func $init
    (global.set $p (i32.shl (memory.grow (i32.const 1)) (i32.const 16)))
    (global.set $slot (table.grow (ref.func $fail) (i32.const 1)))
    (i32.store offset=1 (global.get $p) (i32.const 0x11223344))
    (i32.store offset=5 (global.get $p) (i32.const -1)))
  (start $init)
  (func (export "read") (param $len i32) (param $i i32) (param $order i32) (param $aligned i32)
      (result i32 i32)
    (local $state i32)
    (local.set $state (i32.add (global.get $p) (i32.const 12)))
    (i32.store (local.get $state) (i32.const 0))
    (call $read (select (global.get $p) (i32.const 0) (local.get $len))
      (global.get $slot) (local.get $state)
      (local.get $len) (local.get $i) (local.get $order) (local.get $aligned))
    (i32.load (local.get $state))))
