/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: struct on the stack passed by pointer to helpers that read and modify it */
#include <stdint.h>

typedef struct {
    uint16_t volt_mv;
    int16_t curr_ma;
    int16_t temp_dc;    /* deci-degrees */
    uint8_t flags;
    uint8_t soc;
    uint32_t power_mw;
} meas_t;

uint32_t last_power;
uint8_t last_flags;
uint8_t last_soc;

static void meas_init(meas_t *m, uint16_t mv, int16_t ma, int16_t t)
{
    m->volt_mv = mv;
    m->curr_ma = ma;
    m->temp_dc = t;
    m->flags = 0;
    m->soc = 0;
    m->power_mw = 0;
}

static void meas_compute(meas_t *m)
{
    uint32_t ia = m->curr_ma < 0 ? (uint32_t)(-(int32_t)m->curr_ma) : (uint32_t)m->curr_ma;
    m->power_mw = (uint32_t)m->volt_mv * ia / 1000u;
    if (m->curr_ma < 0)
        m->flags |= 0x01;
    if (m->temp_dc > 450)
        m->flags |= 0x02;
    if (m->temp_dc < -100)
        m->flags |= 0x04;
}

static void meas_soc(meas_t *m)
{
    if (m->volt_mv <= 11800)
        m->soc = 0;
    else if (m->volt_mv >= 12800)
        m->soc = 100;
    else
        m->soc = (uint8_t)((m->volt_mv - 11800u) / 10u);
}

static int32_t meas_score(const meas_t *m)
{
    return (int32_t)m->soc * 4 - (m->flags & 6 ? 50 : 0) + (int32_t)(m->power_mw >> 10);
}

int32_t t_measure(uint16_t mv, int16_t ma, int16_t temp_dc)
{
    meas_t m;
    meas_init(&m, mv, ma, temp_dc);
    meas_compute(&m);
    meas_soc(&m);
    last_power = m.power_mw;
    last_flags = m.flags;
    last_soc = m.soc;
    return meas_score(&m);
}

int32_t t_compare(uint16_t mv1, uint16_t mv2, int16_t ma)
{
    meas_t a, b;
    meas_t *best;
    meas_init(&a, mv1, ma, 250);
    meas_init(&b, mv2, (int16_t)(ma / 2), 500);
    meas_compute(&a);
    meas_compute(&b);
    meas_soc(&a);
    meas_soc(&b);
    best = meas_score(&a) >= meas_score(&b) ? &a : &b;
    best->flags |= 0x80;
    last_flags = (uint8_t)(a.flags ^ (b.flags << 1));
    return best == &a ? 1 : 2;
}
