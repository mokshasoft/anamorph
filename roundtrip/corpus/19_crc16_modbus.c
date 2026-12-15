/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: CRC-16/Modbus (reflected 0xA001) bitwise and table-free, building/validating a frame */
#include <stdint.h>

uint8_t tx_frame[16];
uint8_t tx_len;
uint8_t rx_frame[16] = {0x01, 0x03, 0x00, 0x10, 0x00, 0x02, 0xC5, 0xCE};
uint16_t crc_errors;

static uint16_t crc16_modbus(const uint8_t *p, uint32_t len)
{
    uint16_t crc = 0xFFFF;
    uint32_t i;
    for (i = 0; i < len; i++) {
        uint32_t b;
        crc ^= p[i];
        for (b = 0; b < 8; b++) {
            if (crc & 1u)
                crc = (uint16_t)((crc >> 1) ^ 0xA001u);
            else
                crc >>= 1;
        }
    }
    return crc;
}

uint16_t t_crc16(uint32_t w, uint8_t n)
{
    uint8_t b[4];
    uint32_t i;
    for (i = 0; i < 4; i++)
        b[i] = (uint8_t)(w >> (8u * i));
    return crc16_modbus(b, (n & 3u) + 1u);
}

uint8_t t_build_read(uint8_t slave, uint16_t reg, uint16_t count)
{
    uint16_t crc;
    tx_frame[0] = slave;
    tx_frame[1] = 0x03;
    tx_frame[2] = (uint8_t)(reg >> 8);
    tx_frame[3] = (uint8_t)reg;
    tx_frame[4] = (uint8_t)(count >> 8);
    tx_frame[5] = (uint8_t)count;
    crc = crc16_modbus(tx_frame, 6);
    tx_frame[6] = (uint8_t)crc;          /* low byte first */
    tx_frame[7] = (uint8_t)(crc >> 8);
    tx_len = 8;
    return tx_frame[7];
}

int32_t t_check_rx(uint8_t len, uint8_t flip_idx, uint8_t flip_mask)
{
    uint32_t n = len & 15u;
    uint16_t calc, got;
    rx_frame[flip_idx & 15u] ^= flip_mask;
    if (n < 4)
        return -1;
    calc = crc16_modbus(rx_frame, n - 2);
    got = (uint16_t)(rx_frame[n - 2] | (rx_frame[n - 1] << 8));
    if (calc != got) {
        crc_errors++;
        return -2;
    }
    return rx_frame[1];
}
