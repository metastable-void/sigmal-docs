define void @publish_word(ptr %ready, ptr %word, i32 %value) {
  store i32 %value, ptr %word, align 4
  store atomic i32 1, ptr %ready release, align 4
  ret void
}

define i64 @try_read_word(ptr %ready, ptr %word) {
  %flag = load atomic i32, ptr %ready acquire, align 4
  %published = icmp eq i32 %flag, 1
  br i1 %published, label %read, label %waiting

waiting:
  ret i64 0

read:
  %value = load i32, ptr %word, align 4
  %wide = zext i32 %value to i64
  %tagged = or i64 %wide, 4294967296
  ret i64 %tagged
}
