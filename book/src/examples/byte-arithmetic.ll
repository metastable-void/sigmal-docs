; Both exports accept the same two octet bit patterns in i32 arguments.
; The opcode and packed report belong to this test interface.
define i32 @signed_byte(i32 %op, i32 %left, i32 %right) {
  %a8 = trunc i32 %left to i8
  %b8 = trunc i32 %right to i8
  %a = sext i8 %a8 to i32
  %b = sext i8 %b8 to i32
  %report = call i32 @policies(i32 %op, i32 %a, i32 %b, i32 -128, i32 127)
  ret i32 %report
}

define i32 @unsigned_byte(i32 %op, i32 %left, i32 %right) {
  %a8 = trunc i32 %left to i8
  %b8 = trunc i32 %right to i8
  %a = zext i8 %a8 to i32
  %b = zext i8 %b8 to i32
  %report = call i32 @policies(i32 %op, i32 %a, i32 %b, i32 0, i32 255)
  ret i32 %report
}

define internal i32 @policies(i32 %op, i32 %a, i32 %b, i32 %min, i32 %max) {
entry:
  switch i32 %op, label %unknown [
    i32 0, label %addition
    i32 1, label %subtraction
    i32 2, label %multiplication
    i32 3, label %negation
  ]
addition:
  %sum = add i32 %a, %b
  br label %report
subtraction:
  %difference = sub i32 %a, %b
  br label %report
multiplication:
  %product = mul i32 %a, %b
  br label %report
negation:
  %negative = sub i32 0, %a
  br label %report
unknown:
  ret i32 -1
report:
  %exact = phi i32 [ %sum, %addition ], [ %difference, %subtraction ],
                   [ %product, %multiplication ], [ %negative, %negation ]
  %low = icmp slt i32 %exact, %min
  %high = icmp sgt i32 %exact, %max
  %outside = or i1 %low, %high
  %wrapped = and i32 %exact, 255
  %checked = select i1 %outside, i32 256, i32 %wrapped
  %at_least_min = select i1 %low, i32 %min, i32 %exact
  %saturated = select i1 %high, i32 %max, i32 %at_least_min
  %saturated_bits = and i32 %saturated, 255
  %middle = shl i32 %wrapped, 9
  %top = shl i32 %saturated_bits, 17
  %lower = or i32 %checked, %middle
  %all = or i32 %lower, %top
  ret i32 %all
}
