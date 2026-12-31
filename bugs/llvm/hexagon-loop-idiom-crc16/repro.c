/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
#include <stdint.h>
#include <stdio.h>

/* CRC-16/Modbus, bit by bit: no undefined behaviour, no casts of pointers. */
__attribute__((noinline)) uint32_t crc(const uint8_t *p, uint32_t len)
{
    uint16_t c = 0xffff;
    uint32_t i, b;
    for (i = 0; i < len; i = i + 1) {
        c = c ^ p[i];
        for (b = 0; b <= 7; b = b + 1) {
            if ((c & 1) != 0)
                c = 0xa001 ^ (c >> 1);
            else
                c = c >> 1;
        }
    }
    return c;
}

int main(void)
{
    static const uint8_t s[] = "123456789";
    uint32_t got = crc(s, 9);          /* the check value of CRC-16/Modbus */
    printf("crc = 0x%04x, should be 0x4b37: %s\n", (unsigned)got, got == 0x4b37 ? "ok" : "BUG");
    return got != 0x4b37;
}
