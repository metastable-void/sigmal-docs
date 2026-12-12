/* A complex member has the bytes of an array of two, and a vector member the bytes
   of an array of its elements at the vector's alignment. Define V_ALIGN to that alignment. */
#include <stddef.h>

typedef float float4 __attribute__((vector_size(16)));
struct Wave { signed char tag; _Complex double z; float4 v; };
struct Flat { signed char tag; double z[2]; _Alignas(V_ALIGN) float v[4]; };

_Static_assert(offsetof(struct Wave, z) == offsetof(struct Flat, z) && sizeof(_Complex double) == sizeof(double[2]), "z");
_Static_assert(offsetof(struct Wave, v) == offsetof(struct Flat, v) && sizeof(float4) == sizeof(float[4]), "v");
_Static_assert(sizeof(struct Wave) == sizeof(struct Flat) && _Alignof(struct Wave) == _Alignof(struct Flat), "Wave");

int check_wave(void)
{
    struct Wave wave = { 0, __builtin_complex(1.0, 2.0), { 1, 2, 3, 4 } };
    struct Flat flat = { 0, { 1.0, 2.0 }, { 1, 2, 3, 4 } };
    const unsigned char *a = (const unsigned char *)&wave, *b = (const unsigned char *)&flat;
    for (size_t i = offsetof(struct Wave, z); i < offsetof(struct Wave, z) + sizeof wave.z; i++)
        if (a[i] != b[i])
            return 1;
    for (size_t i = offsetof(struct Wave, v); i < sizeof wave; i++)
        if (a[i] != b[i])
            return 2;
    return 0;
}

#ifdef NATIVE_CALLER
int main(void) { return check_wave(); }
#endif
