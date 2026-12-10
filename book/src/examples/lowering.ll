declare { i8, i1 } @llvm.sadd.with.overflow.i8(i8, i8)
declare i8 @llvm.sadd.sat.i8(i8, i8)

define i32 @checked_add8(i32 %a, i32 %b) {
  %x = trunc i32 %a to i8
  %y = trunc i32 %b to i8
  %sum = call { i8, i1 } @llvm.sadd.with.overflow.i8(i8 %x, i8 %y)
  %byte = extractvalue { i8, i1 } %sum, 0
  %overflow = extractvalue { i8, i1 } %sum, 1
  %value = sext i8 %byte to i32
  %result = select i1 %overflow, i32 128, i32 %value
  ret i32 %result
}

define i32 @wrapping_add8(i32 %a, i32 %b) {
  %x = trunc i32 %a to i8
  %y = trunc i32 %b to i8
  %sum = add i8 %x, %y
  %value = sext i8 %sum to i32
  ret i32 %value
}

define i32 @saturating_add8(i32 %a, i32 %b) {
  %x = trunc i32 %a to i8
  %y = trunc i32 %b to i8
  %sum = call i8 @llvm.sadd.sat.i8(i8 %x, i8 %y)
  %value = sext i8 %sum to i32
  ret i32 %value
}

define i32 @store_delta(ptr %parent, ptr %view) {
  %p = getelementptr i8, ptr %parent, i32 4
  %before = load i8, ptr %p, align 1
  store i8 42, ptr %view, align 1
  %after = load i8, ptr %p, align 1
  %after32 = zext i8 %after to i32
  %before32 = zext i8 %before to i32
  %delta = sub i32 %after32, %before32
  ret i32 %delta
}

define i32 @read_second(ptr %read, ptr %state) {
  call i32 %read(ptr %state)
  %second = call i32 %read(ptr %state)
  ret i32 %second
}
