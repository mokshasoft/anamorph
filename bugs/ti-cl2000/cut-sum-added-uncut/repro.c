/* Written from the record (bugs/ti-cl2000/cut-sum-added-uncut), not run.
 * On the C28x, unsigned int has 16 bits and unsigned long 32. */
#include <stdint.h>

uint32_t f(uint32_t a, uint16_t b)
{
    return (uint32_t)(uint16_t)a + b;   /* f(0x12345, 1) == 0x2346 */
}
