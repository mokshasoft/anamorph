/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Memory helpers the compilers may call on their own (struct copies, array
 * initialisation). Defined here so they are part of the program and get
 * decompiled too, instead of being calls into the C library. */
#include <stddef.h>
#include <stdint.h>

void *memcpy(void *d, const void *s, size_t n)
{
    uint8_t *p = d;
    const uint8_t *q = s;
    while (n--) *p++ = *q++;
    return d;
}

void *memmove(void *d, const void *s, size_t n)
{
    uint8_t *p = d;
    const uint8_t *q = s;
    if (p < q) { while (n--) *p++ = *q++; }
    else { p += n; q += n; while (n--) *--p = *--q; }
    return d;
}

void *memset(void *d, int c, size_t n)
{
    uint8_t *p = d;
    while (n--) *p++ = (uint8_t)c;
    return d;
}

int memcmp(const void *a, const void *b, size_t n)
{
    const uint8_t *p = a, *q = b;
    for (; n; n--, p++, q++)
        if (*p != *q) return *p - *q;
    return 0;
}

#ifdef __arm__
/* The same by the names of ARM's run-time ABI, which clang calls (the size
 * comes before the value in memset). */
#define SAME(sfx) \
    void __aeabi_memcpy##sfx(void *d, const void *s, size_t n) { memcpy(d, s, n); } \
    void __aeabi_memmove##sfx(void *d, const void *s, size_t n) { memmove(d, s, n); } \
    void __aeabi_memset##sfx(void *d, size_t n, int c) { memset(d, c, n); } \
    void __aeabi_memclr##sfx(void *d, size_t n) { memset(d, 0, n); }
SAME()
SAME(4)
SAME(8)
#endif

#ifdef RT_SPACE
/* Free space among the code, for functions that are put into the image
 * (replace.py): erased, as in flash. (Zeros are instructions on x86 and
 * Thumb-2: a function wrongly found there was all of it.) */
__asm__(".text\n.balign 16\n.globl rt_space\n.type rt_space,%object\nrt_space:\n.skip 0x8000, 0xff\n.size rt_space, 0x8000\n.previous\n");
#endif
