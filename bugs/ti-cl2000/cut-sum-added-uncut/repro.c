/* cl2000 adds a 16-bit number to a 32-bit one cut to 16 bits as if it had
 * not been cut. See README.md for how it is built and what it shows. */
#include <stdint.h>
#include <stdio.h>

uint32_t f(uint32_t a, uint16_t b)
{
    return (uint32_t)(uint16_t)a + b;
}

volatile uint32_t in_a = 0x12345;
volatile uint16_t in_b = 1;

int main(void)
{
    uint32_t r = f(in_a, in_b);
    printf("f(0x12345, 1) = 0x%lx, expected 0x2346: %s\n", (unsigned long)r, r == 0x2346 ? "OK" : "BUG");
    return r != 0x2346;
}
