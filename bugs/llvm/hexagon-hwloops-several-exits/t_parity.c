/* The C that showed it: anamorph's C of t_parity (roundtrip/corpus/
 * 15_mutual_recursion.c, clang -Os for Hexagon), from the Hexagon branch's
 * round trip, as f; f_ref is the same, not optimised. (This C is not the
 * corpus's t_parity: it differs from it at -O0 too, a bug of anamorph's at
 * the time. Only f against f_ref counts here.) See README.md. */
#include <stdint.h>
#include <stdio.h>
__attribute__((noinline)) uint32_t f(uint32_t r0)
{
    uint32_t lc0, r1, r2, r3, r4, tmp32_0;

    if ((r0 & 0xffff) != 0) {
        r3 = 0;
        r2 = r0 & 0xffff;
        r4 = (r0 & 0xffff) - 1;
        lc0 = (r0 & 0xffff) >> 1;
        r1 = 0;
        for (;;) {
            if (r3 > 0x13) goto L_2136c;
            if (r4 == r3) goto L_21374;
            r3 = r3 + 2;
            if (lc0 <= 1) break;
            lc0 = lc0 - 1;
        }
    }
    r1 = 2;
    goto L_21374;
    L_2136c:;
    r1 = 2 & ((0xffffffff - r2) << 1);
    L_21374:;
    r2 = r0 >> 0x1c;
    r0 = 0;
    if (r2 == 0) {
        return r0 | r1;
    }
    r0 = (r2 == 1) ? (1 | r1) : 1;
    if (r2 == 1) {
        return (r2 == 1) ? (1 | r1) : 1;
    }
    tmp32_0 = r2 - 1;
    r2 = r2 - 2;
    lc0 = tmp32_0 >> 1;
    r3 = 0;
    while (r2 != r3) {
        if (r3 == 0x12) goto L_213b4;
        r3 = r3 + 2;
        if (lc0 <= 1) {
            return r0 | r1;
        }
        lc0 = lc0 - 1;
    }
    r0 = 0;
    return r0 | r1;
    L_213b4:;
    r0 = r2 & 1;
    return r0 | r1;
}

__attribute__((optnone, noinline)) uint32_t f_ref(uint32_t r0)
{
    uint32_t lc0, r1, r2, r3, r4, tmp32_0;

    if ((r0 & 0xffff) != 0) {
        r3 = 0;
        r2 = r0 & 0xffff;
        r4 = (r0 & 0xffff) - 1;
        lc0 = (r0 & 0xffff) >> 1;
        r1 = 0;
        for (;;) {
            if (r3 > 0x13) goto L_2136c;
            if (r4 == r3) goto L_21374;
            r3 = r3 + 2;
            if (lc0 <= 1) break;
            lc0 = lc0 - 1;
        }
    }
    r1 = 2;
    goto L_21374;
    L_2136c:;
    r1 = 2 & ((0xffffffff - r2) << 1);
    L_21374:;
    r2 = r0 >> 0x1c;
    r0 = 0;
    if (r2 == 0) {
        return r0 | r1;
    }
    r0 = (r2 == 1) ? (1 | r1) : 1;
    if (r2 == 1) {
        return (r2 == 1) ? (1 | r1) : 1;
    }
    tmp32_0 = r2 - 1;
    r2 = r2 - 2;
    lc0 = tmp32_0 >> 1;
    r3 = 0;
    while (r2 != r3) {
        if (r3 == 0x12) goto L_213b4;
        r3 = r3 + 2;
        if (lc0 <= 1) {
            return r0 | r1;
        }
        lc0 = lc0 - 1;
    }
    r0 = 0;
    return r0 | r1;
    L_213b4:;
    r0 = r2 & 1;
    return r0 | r1;
}


int main(void)
{
    unsigned bad = 0;
    for (uint32_t hi = 0; hi < 16; hi++)
        for (uint32_t lo = 0; lo < 64; lo++) {
            uint32_t n = hi << 28 | lo;
            uint32_t got = f(n), want = f_ref(n);
            if (got != want && bad++ < 5)
                printf("f(0x%08x) = %u, at -O0 %u\n", (unsigned)n, (unsigned)got, (unsigned)want);
        }
    printf("%u of 1024 differ: %s\n", bad, bad ? "BUG" : "OK");
    return bad != 0;
}
