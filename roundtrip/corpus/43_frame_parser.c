/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: protocol frame parser walking a byte buffer (SOF, length, type, payload, XOR checksum) */
#include <stdint.h>

#define SOF 0xAAu
#define RXLEN 32u

uint8_t rx[RXLEN];
uint16_t frame_ok;
uint16_t frame_bad;
uint16_t last_type;
int16_t last_value;
uint8_t parse_state;

static void make_stream(uint32_t seed, uint8_t corrupt)
{
    uint32_t i;
    uint8_t ck;
    for (i = 0; i < RXLEN; i++) {
        seed = seed * 1103515245u + 12345u;
        rx[i] = (uint8_t)(seed >> 16);
    }
    /* plant one well-formed frame at offset 3: AA len type v_lo v_hi ck */
    rx[3] = SOF;
    rx[4] = 3;
    rx[5] = (uint8_t)(seed >> 8);
    ck = (uint8_t)(rx[4] ^ rx[5] ^ rx[6] ^ rx[7]);
    rx[8] = (uint8_t)(ck ^ corrupt);
}

static int32_t parse(const uint8_t *p, uint32_t n)
{
    uint32_t i = 0;
    int32_t frames = 0;
    while (i < n) {
        uint32_t len, j;
        uint8_t ck;
        parse_state = 0;
        if (p[i] != SOF) {
            i++;
            continue;
        }
        parse_state = 1;
        if (i + 1 >= n)
            break;
        len = p[i + 1];
        if (len == 0 || len > 8) {
            frame_bad++;
            i++;
            continue;
        }
        parse_state = 2;
        if (i + 3 + len > n)
            break;
        ck = p[i + 1];
        for (j = 0; j < len; j++)
            ck ^= p[i + 2 + j];
        if (ck != p[i + 2 + len]) {
            frame_bad++;
            i++;
            continue;
        }
        parse_state = 3;
        last_type = p[i + 2];
        last_value = len >= 3 ? (int16_t)(uint16_t)(p[i + 3] | (p[i + 4] << 8)) : 0;
        frame_ok++;
        frames++;
        i += 3 + len;
    }
    return frames;
}

int32_t t_parse_random(uint32_t seed, uint8_t corrupt)
{
    make_stream(seed, corrupt);
    return parse(rx, RXLEN);
}

int32_t t_parse_prefix(uint8_t n, uint8_t poke_idx, uint8_t poke_val)
{
    rx[poke_idx % RXLEN] = poke_val;
    return parse(rx, n % (RXLEN + 1u));
}
