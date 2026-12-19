/* clang makes a loop with several exits a Hexagon hardware loop of the
 * wrong count. g is compiled as the test asks; g_ref is the same C, not
 * optimised (optnone): it says what the C means. See README.md. */
#include <stdint.h>
#include <stdio.h>

/* Counts i up by 2 to k - 2, at most (k - 1) / 2 times, with an exit on
 * the way: 1 when the count runs out first, 0 when i reaches k - 2. */
__attribute__((noinline)) uint32_t g(uint32_t k)
{
    uint32_t end = k - 2, n = (k - 1) >> 1, i = 0;
    while (i != end) {
        if (i == 18)
            return 7;
        i += 2;
        if (n <= 1)
            return 1;
        n--;
    }
    return 0;
}

__attribute__((optnone, noinline)) uint32_t g_ref(uint32_t k)
{
    uint32_t end = k - 2, n = (k - 1) >> 1, i = 0;
    while (i != end) {
        if (i == 18)
            return 7;
        i += 2;
        if (n <= 1)
            return 1;
        n--;
    }
    return 0;
}

int main(void)
{
    unsigned bad = 0;
    for (uint32_t k = 2; k < 64; k++) {
        uint32_t got = g(k), want = g_ref(k);
        if (got != want && bad++ < 5)
            printf("g(%u) = %u, expected %u\n", (unsigned)k, (unsigned)got, (unsigned)want);
    }
    printf("%u of 62 differ: %s\n", bad, bad ? "BUG" : "OK");
    return bad != 0;
}
