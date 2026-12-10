define i32 @next_ticket(ptr %counter) {
  %old = atomicrmw add ptr %counter, i32 1 monotonic, align 4
  ret i32 %old
}

define void @advance_ticket(ptr %counter) {
  %ignored = atomicrmw add ptr %counter, i32 1 monotonic, align 4
  ret void
}
