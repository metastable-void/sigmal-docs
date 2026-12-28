; SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
; Zero is 0. A positive Nat is [limb count, little-endian u64 limbs]
; in caller scratch. Only a Nat match can create the temporary [tag, predecessor]
; cell, and that cell is never bound as a source value.
define internal i64 @sigmal.program.nat.word(ptr %scratch, i64 %value) #0 {
entry:
  %zero = icmp eq i64 %value, 0
  br i1 %zero, label %empty, label %positive
empty:
  ret i64 0
positive:
  %ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 2)
  %ok = icmp ne i64 %ref, 0
  br i1 %ok, label %store, label %full
store:
  %base = sub i64 %ref, 1
  %limb_index = add i64 %base, 1
  %count_ptr = getelementptr i64, ptr %scratch, i64 %base
  %limb_ptr = getelementptr i64, ptr %scratch, i64 %limb_index
  store i64 1, ptr %count_ptr, align 1
  store i64 %value, ptr %limb_ptr, align 1
  ret i64 %ref
full:
  ret i64 0
}
define internal i64 @sigmal.program.nat.bytes(ptr %scratch, ptr %data, i64 %length) #0 {
entry:
  %zero = icmp eq i64 %length, 0
  br i1 %zero, label %empty, label %positive
empty:
  ret i64 0
positive:
  %whole = lshr i64 %length, 3
  %partial = and i64 %length, 7
  %has_partial = icmp ne i64 %partial, 0
  %extra = zext i1 %has_partial to i64
  %limbs = add i64 %whole, %extra
  %words = add i64 %limbs, 1
  %ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 %words)
  %ok = icmp ne i64 %ref, 0
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %ref, 1
  %count_ptr = getelementptr i64, ptr %scratch, i64 %base
  store i64 %limbs, ptr %count_ptr, align 1
  br label %clear
clear:
  %i = phi i64 [ 0, %ready ], [ %next_i, %clear_one ]
  %clear_done = icmp eq i64 %i, %limbs
  br i1 %clear_done, label %copy, label %clear_one
clear_one:
  %offset = add i64 %base, 1
  %slot = add i64 %offset, %i
  %ptr = getelementptr i64, ptr %scratch, i64 %slot
  store i64 0, ptr %ptr, align 1
  %next_i = add i64 %i, 1
  br label %clear
copy:
  %j = phi i64 [ 0, %clear ], [ %next_j, %copy_one ]
  %copy_done = icmp eq i64 %j, %length
  br i1 %copy_done, label %finish, label %copy_one
copy_one:
  %source = getelementptr i8, ptr %data, i64 %j
  %byte = load i8, ptr %source, align 1
  %wide = zext i8 %byte to i64
  %limb = lshr i64 %j, 3
  %within = and i64 %j, 7
  %shift = shl i64 %within, 3
  %bits = shl i64 %wide, %shift
  %first = add i64 %base, 1
  %target_index = add i64 %first, %limb
  %target = getelementptr i64, ptr %scratch, i64 %target_index
  %old = load i64, ptr %target, align 1
  %new = or i64 %old, %bits
  store i64 %new, ptr %target, align 1
  %next_j = add i64 %j, 1
  br label %copy
finish:
  ret i64 %ref
full:
  ret i64 0
}
; The checked callers pass a positive addend.
define internal i64 @sigmal.program.nat.add(ptr %scratch, i64 %value, i64 %addend) #0 {
entry:
  %zero = icmp eq i64 %value, 0
  br i1 %zero, label %first, label %positive
first:
  %initial = call i64 @sigmal.program.nat.word(ptr %scratch, i64 %addend)
  ret i64 %initial
positive:
  %base = sub i64 %value, 1
  %count_ptr = getelementptr i64, ptr %scratch, i64 %base
  %count = load i64, ptr %count_ptr, align 1
  %words = add i64 %count, 1
  %ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 %words)
  %ok = icmp ne i64 %ref, 0
  br i1 %ok, label %ready, label %full
ready:
  %new_base = sub i64 %ref, 1
  br label %loop
loop:
  %i = phi i64 [ 0, %ready ], [ %next_i, %copy ]
  %carry = phi i64 [ %addend, %ready ], [ %next_carry, %copy ]
  %done = icmp eq i64 %i, %count
  br i1 %done, label %finish, label %copy
copy:
  %old_first = add i64 %base, 1
  %old_index = add i64 %old_first, %i
  %old_ptr = getelementptr i64, ptr %scratch, i64 %old_index
  %old = load i64, ptr %old_ptr, align 1
  %new = add i64 %old, %carry
  %wrapped = icmp ult i64 %new, %old
  %next_carry = zext i1 %wrapped to i64
  %new_first = add i64 %new_base, 1
  %new_index = add i64 %new_first, %i
  %new_ptr = getelementptr i64, ptr %scratch, i64 %new_index
  store i64 %new, ptr %new_ptr, align 1
  %next_i = add i64 %i, 1
  br label %loop
finish:
  %has_carry = icmp ne i64 %carry, 0
  br i1 %has_carry, label %grow, label %length_ready
grow:
  %extra = call i64 @sigmal.program.alloc(ptr %scratch, i64 1)
  %extra_ok = icmp ne i64 %extra, 0
  br i1 %extra_ok, label %grown, label %full
grown:
  %high_first = add i64 %new_base, 1
  %high_index = add i64 %high_first, %count
  %high_ptr = getelementptr i64, ptr %scratch, i64 %high_index
  store i64 1, ptr %high_ptr, align 1
  %grown_length = add i64 %count, 1
  br label %length_ready
length_ready:
  %length = phi i64 [ %count, %finish ], [ %grown_length, %grown ]
  %new_count_ptr = getelementptr i64, ptr %scratch, i64 %new_base
  store i64 %length, ptr %new_count_ptr, align 1
  ret i64 %ref
full:
  ret i64 0
}
; The first operand and stride are positive, so zero remains an allocation
; failure sentinel. Split limbs into 32-bit halves to avoid a Wasm i128 helper.
define internal i64 @sigmal.program.nat.sum(ptr %scratch, i64 %left, i64 %right, i64 %stride) #0 {
entry:
  %right_zero = icmp eq i64 %right, 0
  %unit_stride = icmp eq i64 %stride, 1
  %unchanged = and i1 %right_zero, %unit_stride
  br i1 %unchanged, label %return_left, label %positive
return_left:
  ret i64 %left
positive:
  %left_base = sub i64 %left, 1
  %right_ref = select i1 %right_zero, i64 %left, i64 %right
  %right_base = sub i64 %right_ref, 1
  %left_count_ptr = getelementptr i64, ptr %scratch, i64 %left_base
  %right_count_ptr = getelementptr i64, ptr %scratch, i64 %right_base
  %left_count = load i64, ptr %left_count_ptr, align 1
  %right_count_raw = load i64, ptr %right_count_ptr, align 1
  %right_count = select i1 %right_zero, i64 0, i64 %right_count_raw
  %left_longer = icmp ugt i64 %left_count, %right_count
  %count = select i1 %left_longer, i64 %left_count, i64 %right_count
  %words = add i64 %count, 1
  %ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 %words)
  %ok = icmp ne i64 %ref, 0
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %ref, 1
  br label %loop
loop:
  %i = phi i64 [ 0, %ready ], [ %next_i, %write ]
  %carry = phi i64 [ 0, %ready ], [ %next_carry, %write ]
  %done = icmp eq i64 %i, %count
  br i1 %done, label %finish, label %read_left
read_left:
  %has_left = icmp ult i64 %i, %left_count
  br i1 %has_left, label %left_value, label %left_empty
left_value:
  %left_first = add i64 %left_base, 1
  %left_index = add i64 %left_first, %i
  %left_ptr = getelementptr i64, ptr %scratch, i64 %left_index
  %left_word = load i64, ptr %left_ptr, align 1
  br label %read_right
left_empty:
  br label %read_right
read_right:
  %a = phi i64 [ %left_word, %left_value ], [ 0, %left_empty ]
  %has_right = icmp ult i64 %i, %right_count
  br i1 %has_right, label %right_value, label %right_empty
right_value:
  %right_first = add i64 %right_base, 1
  %right_index = add i64 %right_first, %i
  %right_ptr = getelementptr i64, ptr %scratch, i64 %right_index
  %right_word = load i64, ptr %right_ptr, align 1
  br label %add_words
right_empty:
  br label %add_words
add_words:
  %b = phi i64 [ %right_word, %right_value ], [ 0, %right_empty ]
  %lo = and i64 %a, 4294967295
  %hi = lshr i64 %a, 32
  %p0 = mul i64 %lo, %stride
  %q0 = add i64 %p0, %carry
  %w0 = and i64 %q0, 4294967295
  %c0 = lshr i64 %q0, 32
  %p1 = mul i64 %hi, %stride
  %q1 = add i64 %p1, %c0
  %w1 = shl i64 %q1, 32
  %prod = or i64 %w1, %w0
  %c1 = lshr i64 %q1, 32
  %sum = add i64 %prod, %b
  %overflow = icmp ult i64 %sum, %b
  %overflow_word = zext i1 %overflow to i64
  %next_carry = add i64 %c1, %overflow_word
  br label %write
write:
  %first = add i64 %base, 1
  %index = add i64 %first, %i
  %ptr = getelementptr i64, ptr %scratch, i64 %index
  store i64 %sum, ptr %ptr, align 1
  %next_i = add i64 %i, 1
  br label %loop
finish:
  %has_carry = icmp ne i64 %carry, 0
  br i1 %has_carry, label %grow, label %length_ready
grow:
  %extra = call i64 @sigmal.program.alloc(ptr %scratch, i64 1)
  %extra_ok = icmp ne i64 %extra, 0
  br i1 %extra_ok, label %grown, label %full
grown:
  %high_first = add i64 %base, 1
  %high_index = add i64 %high_first, %count
  %high_ptr = getelementptr i64, ptr %scratch, i64 %high_index
  store i64 %carry, ptr %high_ptr, align 1
  %grown_length = add i64 %count, 1
  br label %length_ready
length_ready:
  %length = phi i64 [ %count, %finish ], [ %grown_length, %grown ]
  %count_ptr = getelementptr i64, ptr %scratch, i64 %base
  store i64 %length, ptr %count_ptr, align 1
  ret i64 %ref
full:
  ret i64 0
}
define internal i64 @sigmal.program.nat.pred(ptr %scratch, i64 %value) #0 {
entry:
  %base = sub i64 %value, 1
  %count_ptr = getelementptr i64, ptr %scratch, i64 %base
  %count = load i64, ptr %count_ptr, align 1
  %first_index = add i64 %base, 1
  %first_ptr = getelementptr i64, ptr %scratch, i64 %first_index
  %first = load i64, ptr %first_ptr, align 1
  %one_limb = icmp eq i64 %count, 1
  %one_value = icmp eq i64 %first, 1
  %one = and i1 %one_limb, %one_value
  br i1 %one, label %zero, label %positive
zero:
  ret i64 0
positive:
  %words = add i64 %count, 1
  %ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 %words)
  %ok = icmp ne i64 %ref, 0
  br i1 %ok, label %ready, label %full
ready:
  %new_base = sub i64 %ref, 1
  br label %loop
loop:
  %i = phi i64 [ 0, %ready ], [ %next_i, %copy ]
  %borrow = phi i1 [ true, %ready ], [ %next_borrow, %copy ]
  %done = icmp eq i64 %i, %count
  br i1 %done, label %finish, label %copy
copy:
  %old_first = add i64 %base, 1
  %old_index = add i64 %old_first, %i
  %old_ptr = getelementptr i64, ptr %scratch, i64 %old_index
  %old = load i64, ptr %old_ptr, align 1
  %decrement = zext i1 %borrow to i64
  %new = sub i64 %old, %decrement
  %empty = icmp eq i64 %old, 0
  %next_borrow = and i1 %borrow, %empty
  %new_first = add i64 %new_base, 1
  %new_index = add i64 %new_first, %i
  %new_ptr = getelementptr i64, ptr %scratch, i64 %new_index
  store i64 %new, ptr %new_ptr, align 1
  %next_i = add i64 %i, 1
  br label %loop
finish:
  %last = sub i64 %count, 1
  %last_first = add i64 %new_base, 1
  %last_index = add i64 %last_first, %last
  %last_ptr = getelementptr i64, ptr %scratch, i64 %last_index
  %last_value = load i64, ptr %last_ptr, align 1
  %trim = icmp eq i64 %last_value, 0
  %short = sub i64 %count, 1
  %length = select i1 %trim, i64 %short, i64 %count
  %new_count_ptr = getelementptr i64, ptr %scratch, i64 %new_base
  store i64 %length, ptr %new_count_ptr, align 1
  ret i64 %ref
full:
  ret i64 -1
}
define internal i64 @sigmal.program.nat.unfold(ptr %scratch, i64 %value, i64 %tag) #0 {
entry:
  %pred = call i64 @sigmal.program.nat.pred(ptr %scratch, i64 %value)
  %failed = icmp eq i64 %pred, -1
  br i1 %failed, label %full, label %ready
ready:
  %ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 2)
  %ok = icmp ne i64 %ref, 0
  br i1 %ok, label %store, label %full
store:
  %base = sub i64 %ref, 1
  %field_index = add i64 %base, 1
  %tag_ptr = getelementptr i64, ptr %scratch, i64 %base
  %field_ptr = getelementptr i64, ptr %scratch, i64 %field_index
  store i64 %tag, ptr %tag_ptr, align 1
  store i64 %pred, ptr %field_ptr, align 1
  ret i64 %ref
full:
  ret i64 0
}
