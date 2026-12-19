/* cl2000 with optimisation takes (int16_t)(5 * (int32_t)p) > 2 for p > 0.
 * See README.md for how it is built and what it shows. */
#include <stdint.h>
#include <stdio.h>

int f(int16_t p)
{
    return (int16_t)(5 * (int32_t)p) > 2;
}

volatile int16_t in_p = 8192;

int main(void)
{
    int r = f(in_p);   /* 5 * 8192 = 40960, whose low 16 bits are -24576 */
    printf("f(8192) = %d, expected 0: %s\n", r, r == 0 ? "OK" : "BUG");
    return r != 0;
}
