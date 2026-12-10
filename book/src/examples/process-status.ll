target triple = "x86_64-unknown-linux-musl"

define i32 @status_for_count(i64 %count) {
  %alone = icmp eq i64 %count, 1
  %status = select i1 %alone, i32 42, i32 43
  ret i32 %status
}
