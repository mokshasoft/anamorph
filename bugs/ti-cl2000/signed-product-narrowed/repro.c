/* Written from the record (bugs/ti-cl2000/signed-product-narrowed), not run.
 * On the C28x, int has 16 bits. */
#include <stdint.h>

int f(int16_t p)
{
    return (int16_t)(5 * (int32_t)p) > 2;   /* f(8192) == 0 */
}
