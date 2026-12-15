/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: nested ifs with early returns (guard clauses) for a setpoint command */
#include <stdint.h>

uint16_t setpoint_mv = 13800;
uint16_t setpoint_ma = 2000;
uint8_t config_locked;
uint8_t last_error;
uint32_t accepted_count;

#define ERR_NONE     0
#define ERR_LOCKED   1
#define ERR_RANGE_V  2
#define ERR_RANGE_I  3
#define ERR_POWER    4
#define ERR_SAME     5
#define ERR_STEP     6

static uint32_t absdiff16(uint16_t a, uint16_t b)
{
    return a > b ? (uint32_t)(a - b) : (uint32_t)(b - a);
}

uint8_t t_set_limits(uint16_t mv, uint16_t ma, uint8_t force)
{
    if (config_locked && !force) {
        last_error = ERR_LOCKED;
        return ERR_LOCKED;
    }
    if (mv < 9000 || mv > 16000) {
        last_error = ERR_RANGE_V;
        return ERR_RANGE_V;
    }
    if (ma > 40000) {
        last_error = ERR_RANGE_I;
        return ERR_RANGE_I;
    }
    if (mv == setpoint_mv) {
        if (ma == setpoint_ma) {
            last_error = ERR_SAME;
            return ERR_SAME;
        }
    }
    /* power limit 500 W: mv * ma / 1e6 */
    if ((uint32_t)mv * ma > 500000000u) {
        last_error = ERR_POWER;
        return ERR_POWER;
    }
    if (!force) {
        if (absdiff16(mv, setpoint_mv) > 1500) {
            last_error = ERR_STEP;
            return ERR_STEP;
        }
    }
    setpoint_mv = mv;
    setpoint_ma = ma;
    accepted_count++;
    last_error = ERR_NONE;
    return ERR_NONE;
}

int32_t t_safe_ratio(int32_t num, int32_t den)
{
    if (den == 0)
        return 0;
    if (den == -1) {
        if (num == INT32_MIN)
            return INT32_MAX;
        return -num;
    }
    if (num == 0)
        return 0;
    return num / den;
}

void t_lock(uint8_t code)
{
    if (code != 0xA5) {
        if (code == 0x5A)
            config_locked = 0;
        return;
    }
    config_locked = 1;
}
