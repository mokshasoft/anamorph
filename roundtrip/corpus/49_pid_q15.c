/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: fixed-point PID loop in Q15 with saturation and anti-windup (inverter voltage loop) */
#include <stdint.h>

typedef struct {
    int16_t kp;        /* Q15 */
    int16_t ki;        /* Q15 */
    int16_t kd;        /* Q15 */
    int16_t prev_err;
    int32_t integ;     /* Q15, clamped */
    int16_t out_min;
    int16_t out_max;
} pid_ctl_t;

pid_ctl_t pid = { 16384, 1638, 4096, 0, 0, -30000, 30000 };
int16_t pid_out;
uint8_t sat_flag;

static int16_t sat16(int32_t x)
{
    if (x > 32767) return 32767;
    if (x < -32768) return -32768;
    return (int16_t)x;
}

static int16_t q15_mul(int16_t a, int16_t b)
{
    int32_t p = (int32_t)a * b;          /* fits: max 2^30 */
    return sat16((p + 0x4000) >> 15);    /* rounding, arithmetic shift */
}

static int16_t pid_step(pid_ctl_t *c, int16_t setpoint, int16_t meas)
{
    int16_t err = sat16((int32_t)setpoint - meas);
    int32_t p = q15_mul(c->kp, err);
    int32_t d = q15_mul(c->kd, sat16((int32_t)err - c->prev_err));
    int32_t out;
    c->integ += q15_mul(c->ki, err);
    if (c->integ > c->out_max) c->integ = c->out_max;
    if (c->integ < c->out_min) c->integ = c->out_min;
    c->prev_err = err;
    out = p + c->integ + d;
    sat_flag = 0;
    if (out > c->out_max) { out = c->out_max; sat_flag = 1; }
    if (out < c->out_min) { out = c->out_min; sat_flag = 2; }
    return (int16_t)out;
}

int16_t t_pid(int16_t setpoint, int16_t meas)
{
    pid_out = pid_step(&pid, setpoint, meas);
    return pid_out;
}

void t_tune(int16_t kp, int16_t ki, int16_t kd)
{
    pid.kp = kp < 0 ? 0 : kp;
    pid.ki = ki < 0 ? 0 : ki;
    pid.kd = kd < 0 ? 0 : kd;
}

int16_t t_q15_mul(int16_t a, int16_t b)
{
    return q15_mul(a, b);
}

int32_t t_simulate(int16_t setpoint, uint8_t steps)
{
    int32_t plant = 0;
    uint32_t i;
    for (i = 0; i < (steps & 63u); i++) {
        int16_t u = pid_step(&pid, setpoint, (int16_t)plant);
        plant += (u - plant) / 4;        /* first-order plant, stays within int16 */
    }
    return plant;
}
