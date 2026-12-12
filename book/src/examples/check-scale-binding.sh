#!/bin/sh
# Checks a serialized import with floating-point parameters against a C
# implementation on x86-64 and against the import a Wasm module declares.
set -eu

examples=$(CDPATH='' cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-scale.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd "$work"

rustc --edition=2021 -Dwarnings "$examples/binding-description.rs" -o binding-description
printf '%s\n' 'double scale(double value, float factor) { return value * factor; }' > scale.c
printf '%s\n' 'extern double scale(double, float);' \
    'double twice(double value) { return scale(value, 2.0f); }' > user.c

# The caller's prototype comes from the description. It passes 1.5 and 2 and expects 3.
./binding-description native-scale > caller.c
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror caller.c scale.c -o caller
./caller
# A description that claims a float result reads the wrong register width.
./binding-description native-scale single > single.c
"${CC:-cc}" -std=c11 -O2 -c single.c -o single.o
"${CC:-cc}" -std=c11 -O2 -c scale.c -o scale.o
"${CC:-cc}" single.o scale.o -o single
if ./single; then exit 1; fi

# A symbol version. The library defines scale@V1 and the default scale@@V2, which adds one.
# shortcut: this part needs an ELF linker that reads a version script; skip it elsewhere.
cat > versions.c <<'C'
double scale_v1(double value, float factor) { return value * factor; }
double scale_v2(double value, float factor) { return value * factor + 1; }
__asm__(".symver scale_v1,scale@V1");
__asm__(".symver scale_v2,scale@@V2");
C
printf '%s\n' 'V1 { global: scale; local: *; };' 'V2 { global: scale; } V1;' > versions.map
"${CC:-cc}" -std=c11 -O2 -fPIC -shared versions.c -Wl,--version-script=versions.map -o libversions.so
while read -r version expected; do
    ./binding-description native-scale-version "$version" "$expected" > versioned.c
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror versioned.c -L. -lversions -Wl,-rpath,"$work" -o versioned
    ./versioned
done <<'VERSIONS'
V1 3.0
V2 4.0
unversioned 4.0
VERSIONS
# The caller bound to V1 does not accept the result of V2, and no V3 exists to link.
./binding-description native-scale-version V1 4.0 > versioned.c
"${CC:-cc}" -std=c11 -O2 versioned.c -L. -lversions -Wl,-rpath,"$work" -o versioned
if ./versioned; then exit 1; fi
./binding-description native-scale-version V3 3.0 > versioned.c
if "${CC:-cc}" -std=c11 -O2 versioned.c -L. -lversions -o versioned 2>/dev/null; then exit 1; fi

# Records by value. The 16-byte record travels in registers and the 24-byte record in memory.
cat > records.c <<'C'
#include <stdint.h>
struct Size { uint32_t width; uint32_t height; double scale; };
struct Three { uint64_t a, b, c; };
double area(struct Size s) { return s.width * s.height * s.scale; }
uint64_t total(struct Three t) { return t.a + t.b + t.c; }
C
"${CC:-cc}" -std=c11 -O2 -c records.c -o records.o
for name in area total; do
    ./binding-description "native-$name" > "$name.c"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -c "$name.c" -o "$name.o"
    "${CC:-cc}" "$name.o" records.o -o "$name"
    "./$name"
done
# A record whose second member is a float passes other bits in the same register.
./binding-description native-area retyped > retyped.c
"${CC:-cc}" -std=c11 -O2 -c retyped.c -o retyped.o
"${CC:-cc}" retyped.o records.o -o retyped
if ./retyped; then exit 1; fi

clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -c user.c -o user.o
wasm-ld --no-entry --export=twice --allow-undefined user.o -o user.wasm
wasm-objdump -x user.wasm > user.txt
./binding-description wasm-scale user.txt
if ./binding-description wasm-scale user.txt single 2>/dev/null; then exit 1; fi

# Records at a Wasm boundary. A record that holds one scalar is passed as that scalar.
# Any other record is passed by address, and a record result uses a leading address.
cat > wasm-records.c <<'C'
#include <stdint.h>
struct One { double d; };
struct Nest { struct One o; };
struct Arr1 { float f[1]; };
struct Two { uint32_t a, b; };
struct Size { uint32_t w, h; double s; };
struct Al { _Alignas(16) double d; };
long double ld(long double x) { return x; }
double cd(_Complex double z) { return __real__ z + __imag__ z; }
double one(struct One v) { return v.d; }
double nest(struct Nest v) { return v.o.d; }
float arr1(struct Arr1 v) { return v.f[0]; }
uint32_t two(struct Two v) { return v.a + v.b; }
double size(struct Size v) { return v.w * v.h * v.s; }
double al(struct Al v) { return v.d; }
struct One rone(double d) { struct One v = {d}; return v; }
struct Size rsize(uint32_t a) { struct Size v = {a, a, 1.0}; return v; }
C
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O1 -c wasm-records.c -o wasm-records.o
wasm-ld --no-entry --export-all wasm-records.o -o wasm-records.wasm
wasm-objdump -x wasm-records.wasm > wasm-records.txt
for name in one nest arr1 two size al rone rsize cd ld; do
    ./binding-description wasm-record wasm-records.txt "$name"
done
if ./binding-description wasm-record wasm-records.txt al unpadded 2>/dev/null; then exit 1; fi

# A complex number as the record of its two parts, and an x87 long double.
cat > wide.c <<'C'
double sum2(_Complex double z) { return __real__ z + __imag__ z; }
float sumf(_Complex float z) { return __real__ z + __imag__ z; }
double widen(long double x) { return (double)(x * 2); }
_Complex double pair2(double a) { return __builtin_complex(a, a + 1); }
_Complex float pairf(float a) { return __builtin_complex(a, a + 1); }
long double grow(long double x) { return x * 2; }
C
"${CC:-cc}" -std=gnu11 -O2 -c wide.c -o wide.o
while read -r name expected; do
    ./binding-description native-by-value "$name" "$expected" > "$name.c"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -c "$name.c" -o "$name.o"
    "${CC:-cc}" "$name.o" wide.o -o "$name"
    "./$name"
done <<'WIDE'
sum2 3.0
sumf 4.0
widen 3.0
pair2 1.5,2.5
pairf 2.0f,3.0f
grow 3.0L
WIDE
# Two doubles in place of the two floats arrive in other registers.
./binding-description native-by-value sumf 4.0 doubled > doubled.c
"${CC:-cc}" -std=c11 -O2 -c doubled.c -o doubled.o
"${CC:-cc}" doubled.o wide.o -o doubled
if ./doubled; then exit 1; fi
./binding-description native-by-value pairf 2.0,3.0 doubled > doubled.c
"${CC:-cc}" -std=c11 -O2 -c doubled.c -o doubled.o
"${CC:-cc}" doubled.o wide.o -o doubled
if ./doubled; then exit 1; fi

# Variable arguments and a callback, against one C implementation of each.
cat > extra.c <<'C'
#include <stdarg.h>
#include <stdint.h>
int32_t tally(float fixed, int32_t count, ...) {
    va_list args;
    va_start(args, count);
    int32_t i = va_arg(args, int32_t);
    double d = va_arg(args, double);
    va_end(args);
    return (int32_t)(fixed * 1000 + count * 100 + i * 10 + d * 2);
}
uint32_t apply(uint32_t (*map)(uint32_t), uint32_t x) { return map(x) * 2; }
C
"${CC:-cc}" -std=c11 -O2 -c extra.c -o extra.o
for name in tally apply; do
    ./binding-description "native-$name" > "$name.c"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -c "$name.c" -o "$name.o"
    "${CC:-cc}" "$name.o" extra.o -o "$name"
    "./$name"
done
# A callback described with a double parameter reads a register the callee never set.
./binding-description native-apply double > apply-double.c
"${CC:-cc}" -std=c11 -O2 -c apply-double.c -o apply-double.o
"${CC:-cc}" apply-double.o extra.o -o apply-double
if ./apply-double; then exit 1; fi

# In Wasm the variable arguments become one address, and a callback is a table index.
cat > wasm-extra.c <<'C'
#include <stdint.h>
int32_t tally(float fixed, int32_t count, ...);
int32_t use(void) { return tally(2.0f, 3, 3, 1.5); }
uint32_t apply(uint32_t (*map)(uint32_t), uint32_t x) { return map(x) * 2; }
C
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O1 -c wasm-extra.c -o wasm-extra.o
wasm-ld --no-entry --export=use --export=apply --allow-undefined wasm-extra.o -o wasm-extra.wasm
wasm-objdump -x wasm-extra.wasm > wasm-extra.txt
./binding-description wasm-extra wasm-extra.txt tally
./binding-description wasm-extra wasm-extra.txt apply
if ./binding-description wasm-extra wasm-extra.txt tally fixed 2>/dev/null; then exit 1; fi
printf '%s\n' 'The native caller and the Wasm import agree with the binding.'
