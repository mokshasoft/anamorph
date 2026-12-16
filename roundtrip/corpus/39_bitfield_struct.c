/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: bitfields in structs (packed status/config words), read-modify-write of fields */
#include <stdint.h>

typedef struct {
    uint32_t mode     : 3;
    uint32_t enable   : 1;
    uint32_t fault    : 5;
    uint32_t pwm_div  : 7;
    uint32_t channel  : 4;
    uint32_t reserved : 12;
} ctrl_bits_t;

typedef struct {
    int32_t offset    : 10;   /* signed field */
    uint32_t gain     : 6;
    uint32_t seq      : 16;
} cal_bits_t;

ctrl_bits_t ctrl = { 2, 1, 0, 64, 3, 0 };
cal_bits_t cal = { -5, 12, 0 };

uint32_t t_set_ctrl(uint8_t mode, uint8_t enable, uint8_t fault, uint8_t div)
{
    ctrl.mode = mode & 7u;
    ctrl.enable = enable ? 1u : 0u;
    if (fault)
        ctrl.fault = (uint32_t)(ctrl.fault | (fault & 31u));
    else
        ctrl.fault = 0;
    ctrl.pwm_div = div & 127u;
    ctrl.channel = (uint32_t)((ctrl.channel + 1u) & 15u);
    return ctrl.mode | (ctrl.enable << 3) | ((uint32_t)ctrl.fault << 4) | ((uint32_t)ctrl.pwm_div << 9) | ((uint32_t)ctrl.channel << 16);
}

int32_t t_calibrate(int16_t raw, int16_t new_off, uint8_t new_gain)
{
    int32_t v;
    if (new_off >= -512 && new_off <= 511)
        cal.offset = new_off;
    if (new_gain != 0)
        cal.gain = new_gain & 63u;
    cal.seq = (uint32_t)((cal.seq + 1u) & 0xFFFFu);
    v = ((int32_t)raw + cal.offset) * (int32_t)cal.gain;
    return v / 8;
}

uint8_t t_fault_bits(uint8_t clear_mask)
{
    uint8_t f = (uint8_t)ctrl.fault;
    ctrl.fault = (uint32_t)(f & ~clear_mask & 31u);
    if (ctrl.fault == 0 && ctrl.enable == 0)
        ctrl.mode = 0;
    return (uint8_t)(ctrl.fault | (ctrl.mode << 5));
}
