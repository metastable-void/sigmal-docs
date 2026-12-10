target triple = "x86_64-unknown-linux-gnu"

declare i32 @inspect(float, i32, ...)

define i32 @inspect_short(float %fixed, i8 signext %signed, i8 zeroext %unsigned) {
  %s = sext i8 %signed to i32
  %u = zext i8 %unsigned to i32
  %result = call i32 (float, i32, ...) @inspect(float %fixed, i32 0, i32 %s, i32 %u)
  ret i32 %result
}

define i32 @inspect_long(float %fixed, i8 signext %signed, i8 zeroext %unsigned, float %sample) {
  %s = sext i8 %signed to i32
  %u = zext i8 %unsigned to i32
  %last = fpext float %sample to double
  %result = call i32 (float, i32, ...) @inspect(
    float %fixed, i32 8, i32 %s, i32 %u,
    double 1.0, double 2.0, double 3.0, double 4.0,
    double 5.0, double 6.0, double 7.0, double %last)
  ret i32 %result
}
