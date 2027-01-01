/* A conditional store that is not done, and then a packet with a store of
 * its own in slot 1 beside something conditional in slot 0: that store is
 * not done either. Prints "ok", or "BUG". */
#include <stdint.h>
#include <stdio.h>

static uint32_t a = 1, b = 1;

int main(void)
{
    __asm__ volatile(
        "r16 = %0\n r27 = %1\n r17 = #0\n r11 = #7\n"
        "{ p2 = cmp.eq(r0, r0)\n  p3 = cmp.eq(r0, r0) }\n"
        "{ if (!p2) memw(r16+#0) = r11 }\n"   /* not done: right */
        /* { memw(r27+r17<<#0) = r11
         *   if (p3) r20 = sxtb(r10) }        the store is done, whatever p3
         * (as words: the assembler would put the store in slot 0) */
        ".word 0x3b9b510b\n .word 0x70aae314\n"
        : : "r"(&a), "r"(&b) : "r11", "r16", "r17", "r20", "r27", "p2", "p3", "memory");
    printf("%s: a = %u (1), b = %u (7)\n", a == 1 && b == 7 ? "ok" : "BUG", (unsigned)a, (unsigned)b);
    return 0;
}
