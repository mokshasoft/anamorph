/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: CRC-32 (IEEE, reflected 0xEDB88320) bitwise, incremental update over a firmware image */
#include <stdint.h>

uint8_t image[64];
uint32_t running_crc = 0xFFFFFFFFu;
uint32_t bytes_fed;

static uint32_t crc32_update(uint32_t crc, const uint8_t *p, uint32_t len)
{
    while (len-- != 0) {
        uint32_t k;
        crc ^= *p++;
        for (k = 0; k < 8; k++)
            crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1u)));
    }
    return crc;
}

static void fill_image(uint32_t seed)
{
    uint32_t i;
    for (i = 0; i < 64; i++) {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        image[i] = (uint8_t)(seed >> 24);
    }
}

uint32_t t_crc32_image(uint32_t seed, uint8_t len)
{
    fill_image(seed | 1u);
    return ~crc32_update(0xFFFFFFFFu, image, len & 63u);
}

uint32_t t_crc32_word(uint32_t w)
{
    uint8_t b[4];
    b[0] = (uint8_t)w;
    b[1] = (uint8_t)(w >> 8);
    b[2] = (uint8_t)(w >> 16);
    b[3] = (uint8_t)(w >> 24);
    return ~crc32_update(0xFFFFFFFFu, b, 4);
}

void t_feed(uint8_t byte, uint8_t reps)
{
    uint32_t n = reps & 15u;
    while (n--) {
        running_crc = crc32_update(running_crc, &byte, 1);
        bytes_fed++;
    }
}

uint32_t t_final(uint8_t byte)
{
    t_feed(byte, 3);
    return running_crc ^ 0xFFFFFFFFu;
}
