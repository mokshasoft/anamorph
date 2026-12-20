/* cl2000 without optimisation compares an unsigned number widened to a
 * signed type as if it were signed. See README.md. */
#include <stdint.h>
#include <stdio.h>

int f(uint16_t x)
{
    return (int32_t)x > 5;
}

volatile uint16_t in_x = 0x8000;

int main(void)
{
    int r = f(in_x);   /* (int32_t)0x8000 is 32768 */
    printf("f(0x8000) = %d, expected 1: %s\n", r, r == 1 ? "OK" : "BUG");
    return r != 1;
}
