/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: CRC-8 (poly 0x07 bitwise, Dallas/Maxim 0x31 reflected) over a global buffer */
#include <stdint.h>

uint8_t msg[32] = "BMS:CELL1=3312;CELL2=3307;OK";
uint8_t last_crc;

static uint8_t crc8_atm(const uint8_t *p, uint32_t len)
{
    uint8_t crc = 0;
    uint32_t i, b;
    for (i = 0; i < len; i++) {
        crc ^= p[i];
        for (b = 0; b < 8; b++) {
            if (crc & 0x80)
                crc = (uint8_t)((crc << 1) ^ 0x07);
            else
                crc = (uint8_t)(crc << 1);
        }
    }
    return crc;
}

static uint8_t crc8_maxim(const uint8_t *p, uint32_t len)
{
    uint8_t crc = 0;
    while (len--) {
        uint8_t in = *p++;
        uint32_t b;
        for (b = 0; b < 8; b++) {
            uint8_t mix = (uint8_t)((crc ^ in) & 1u);
            crc >>= 1;
            if (mix)
                crc ^= 0x8C;
            in >>= 1;
        }
    }
    return crc;
}

uint8_t t_crc8(uint8_t start, uint8_t len)
{
    uint32_t s = start & 31u;
    uint32_t n = len & 31u;
    if (s + n > 32)
        n = 32 - s;
    last_crc = crc8_atm(&msg[s], n);
    return last_crc;
}

uint8_t t_crc8_maxim(uint8_t len)
{
    return crc8_maxim(msg, len % 33u);
}

uint8_t t_crc8_word(uint32_t w)
{
    uint8_t b[4];
    b[0] = (uint8_t)w;
    b[1] = (uint8_t)(w >> 8);
    b[2] = (uint8_t)(w >> 16);
    b[3] = (uint8_t)(w >> 24);
    return (uint8_t)(crc8_atm(b, 4) ^ crc8_maxim(b, 3));
}

void t_mutate(uint8_t idx, uint8_t val)
{
    msg[idx & 31u] = val;
    last_crc = crc8_atm(msg, 32);
}
