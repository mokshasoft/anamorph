/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: 64-bit arithmetic (32x32->64 multiply, 64-bit shifts and adds) for energy metering */
#include <stdint.h>

uint64_t energy_uws;       /* accumulated energy in micro-watt-seconds */
uint32_t energy_wh;
int64_t net_charge_uas;

uint32_t t_accumulate(uint16_t mv, uint16_t ma, uint16_t dt_ms)
{
    uint64_t p_uw = (uint64_t)mv * ma;             /* uW */
    uint64_t e = p_uw * dt_ms;                     /* uW*ms = nWs */
    energy_uws += e >> 10;                         /* approx /1000 by shift */
    energy_wh = (uint32_t)(energy_uws >> 32) ^ (uint32_t)(energy_uws >> 12);
    return (uint32_t)(e >> 16);
}

uint32_t t_mulhi(uint32_t a, uint32_t b)
{
    uint64_t p = (uint64_t)a * b;
    return (uint32_t)(p >> 32);
}

int32_t t_smulhi(int32_t a, int32_t b, uint8_t sh)
{
    int64_t p = (int64_t)a * b;                    /* fits: |p| <= 2^62 */
    uint64_t u = (uint64_t)p;
    uint32_t s = sh & 63u;
    return (int32_t)(uint32_t)(u >> s);
}

int32_t t_coulomb(int16_t ma, uint16_t dt_ms)
{
    int64_t q = (int64_t)ma * dt_ms;               /* uA*s */
    net_charge_uas = (int64_t)((uint64_t)net_charge_uas + (uint64_t)q);
    return (int32_t)(uint32_t)((uint64_t)net_charge_uas >> 8);
}
