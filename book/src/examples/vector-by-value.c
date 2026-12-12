/* A 16-byte and a 32-byte vector passed and returned by value. Build one object with
   -DCALLEE and another with -DCALLER, each with its own compiler and options. */
typedef float v4 __attribute__((vector_size(16)));
typedef double v4d __attribute__((vector_size(32)));
v4 scale4(v4 a, float k, v4 b);
v4d scale8(v4d a, double k, v4d b);

#ifdef CALLEE
v4 scale4(v4 a, float k, v4 b) { return a * k + b; }
v4d scale8(v4d a, double k, v4d b) { return a * k + b; }
#endif

#ifdef CALLER
int main(void)
{
#ifdef WIDE
    v4d a = {1, 2, 3, 4}, b = {10, 20, 30, 40};
    v4d r = scale8(a, 2, b);
#else
    v4 a = {1, 2, 3, 4}, b = {10, 20, 30, 40};
    v4 r = scale4(a, 2, b);
#endif
    return !(r[0] == 12 && r[1] == 24 && r[2] == 36 && r[3] == 48);
}
#endif
