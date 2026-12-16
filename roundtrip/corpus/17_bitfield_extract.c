/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: extract / insert bit fields with masks and shifts (status/config register packing) */
#include <stdint.h>

uint32_t ctrl_reg = 0x12345678u;
uint16_t status_word;

static uint32_t extract(uint32_t v, uint32_t pos, uint32_t width)
{
    uint32_t mask;
    pos &= 31u;
    if (width == 0)
        return 0;
    if (width > 32u - pos)
        width = 32u - pos;
    mask = width >= 32u ? 0xFFFFFFFFu : (((uint32_t)1 << width) - 1u);
    return (v >> pos) & mask;
}

static uint32_t insert(uint32_t v, uint32_t field, uint32_t pos, uint32_t width)
{
    uint32_t mask;
    pos &= 31u;
    if (width == 0)
        return v;
    if (width > 32u - pos)
        width = 32u - pos;
    mask = width >= 32u ? 0xFFFFFFFFu : (((uint32_t)1 << width) - 1u);
    return (v & ~(mask << pos)) | ((field & mask) << pos);
}

uint32_t t_extract(uint32_t v, uint8_t pos, uint8_t width)
{
    return extract(v, pos, width & 63u);
}

uint32_t t_insert(uint32_t field, uint8_t pos, uint8_t width)
{
    ctrl_reg = insert(ctrl_reg, field, pos, width & 63u);
    return ctrl_reg;
}

int32_t t_signed_field(uint32_t v, uint8_t pos)
{
    /* 12-bit two's complement ADC field, sign-extended manually */
    uint32_t f = extract(v, pos & 15u, 12);
    if (f & 0x800u)
        return (int32_t)f - 4096;
    return (int32_t)f;
}

uint16_t t_pack_status(uint8_t mode, uint8_t fault, uint8_t chg, uint8_t load_on)
{
    uint16_t w = 0;
    w |= (uint16_t)((mode & 0x7u) << 13);
    w |= (uint16_t)((fault & 0x1Fu) << 8);
    w |= (uint16_t)((chg & 0x3Fu) << 2);
    w |= (uint16_t)((load_on ? 1u : 0u) << 1);
    w |= (uint16_t)(((mode ^ fault ^ chg) & 1u));
    status_word = w;
    return (uint16_t)(((w >> 13) & 7u) | (((w >> 8) & 0x1Fu) << 3) | ((w & 0xFCu) << 6));
}
