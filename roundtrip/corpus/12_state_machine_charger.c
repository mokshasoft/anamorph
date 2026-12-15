/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: state machine over global state (solar charger: idle/bulk/absorb/float/fault) */
#include <stdint.h>

enum { ST_IDLE, ST_SOFTSTART, ST_BULK, ST_ABSORB, ST_FLOAT, ST_FAULT };

uint8_t chg_state;
uint16_t chg_timer;
uint16_t chg_duty;
uint8_t fault_code;
uint32_t transitions;

static void go(uint8_t s)
{
    if (s != chg_state) {
        chg_state = s;
        chg_timer = 0;
        transitions++;
    }
}

uint8_t t_step(uint16_t pv_mv, uint16_t batt_mv, int16_t batt_ma)
{
    if (chg_timer < 0xFFFF)
        chg_timer++;
    if (batt_mv > 15500 && chg_state != ST_FAULT) {
        fault_code = 1;
        chg_duty = 0;
        go(ST_FAULT);
        return chg_state;
    }
    switch (chg_state) {
    case ST_IDLE:
        chg_duty = 0;
        if (pv_mv > batt_mv + 2000u && chg_timer > 2)
            go(ST_SOFTSTART);
        break;
    case ST_SOFTSTART:
        chg_duty = (uint16_t)(chg_duty + 50u);
        if (chg_duty >= 500)
            go(ST_BULK);
        else if (pv_mv < batt_mv)
            go(ST_IDLE);
        break;
    case ST_BULK:
        if (batt_mv < 14400 && chg_duty < 1000)
            chg_duty = (uint16_t)(chg_duty + 10u);
        else if (batt_mv >= 14400)
            go(ST_ABSORB);
        if (pv_mv < batt_mv)
            go(ST_IDLE);
        break;
    case ST_ABSORB:
        if (batt_mv > 14400 && chg_duty > 10)
            chg_duty = (uint16_t)(chg_duty - 10u);
        if (batt_ma < 500 || chg_timer > 3600)
            go(ST_FLOAT);
        break;
    case ST_FLOAT:
        if (batt_mv > 13800 && chg_duty > 0)
            chg_duty--;
        else if (batt_mv < 13800 && chg_duty < 1000)
            chg_duty++;
        if (batt_mv < 12500)
            go(ST_BULK);
        break;
    case ST_FAULT:
    default:
        chg_duty = 0;
        if (batt_mv < 14000 && chg_timer > 10) {
            fault_code = 0;
            go(ST_IDLE);
        }
        break;
    }
    return chg_state;
}

uint8_t t_run(uint16_t pv_mv, uint16_t batt_mv, uint8_t ticks)
{
    uint32_t i;
    uint16_t v = batt_mv;
    for (i = 0; i < ticks; i++) {
        t_step(pv_mv, v, (int16_t)(chg_duty * 3u));
        v = (uint16_t)(v + (chg_duty >> 6));
    }
    return chg_state;
}
