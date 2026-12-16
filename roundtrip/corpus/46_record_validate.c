/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: early-exit validation of a record, plus a do-while with a compound condition */
#include <stdint.h>

typedef struct {
    uint8_t magic;
    uint8_t version;
    uint16_t length;
    uint16_t v_min_mv;
    uint16_t v_max_mv;
    int16_t t_min;
    int16_t t_max;
    uint8_t cells;
    uint8_t chem;
    uint16_t check;
} cfg_rec_t;

cfg_rec_t rec = { 0xC5, 2, 16, 10500, 14600, -20, 55, 4, 1, 0 };
uint8_t reject_reason;
uint16_t retries;

static uint16_t rec_sum(const cfg_rec_t *r)
{
    uint32_t s = r->magic + r->version + r->length + r->v_min_mv + r->v_max_mv;
    s += (uint16_t)r->t_min + (uint16_t)r->t_max + r->cells + r->chem;
    return (uint16_t)(s ^ 0xBEEFu);
}

static uint8_t validate(const cfg_rec_t *r)
{
    if (r->magic != 0xC5) return 1;
    if (r->version == 0 || r->version > 3) return 2;
    if (r->length != sizeof(cfg_rec_t) / sizeof(uint16_t)) return 3;
    if (r->v_min_mv >= r->v_max_mv) return 4;
    if (r->v_max_mv > 16000 || r->v_min_mv < 8000) return 5;
    if (r->t_min >= r->t_max) return 6;
    if (r->t_min < -40 || r->t_max > 85) return 7;
    if (r->cells == 0 || r->cells > 16) return 8;
    if (r->chem > 3) return 9;
    if (r->version >= 2 && r->check != rec_sum(r)) return 10;
    return 0;
}

uint8_t t_validate(uint16_t vmin, uint16_t vmax, int8_t tmin, uint8_t fix_check)
{
    cfg_rec_t r = rec;
    r.v_min_mv = vmin;
    r.v_max_mv = vmax;
    r.t_min = tmin;
    if (fix_check)
        r.check = rec_sum(&r);
    reject_reason = validate(&r);
    if (reject_reason == 0)
        rec = r;
    return reject_reason;
}

uint32_t t_retry(uint8_t fail_pattern, uint8_t max_tries)
{
    uint32_t tries = 0;
    uint8_t ok;
    uint8_t pat = fail_pattern;
    do {
        ok = (uint8_t)((pat & 1u) == 0);
        pat = (uint8_t)((pat >> 1) | (pat << 7));
        tries++;
        retries++;
    } while (!ok && tries < (max_tries & 15u) && retries < 1000);
    return (tries << 1) | ok;
}

uint8_t t_patch_field(uint8_t field, uint16_t value)
{
    switch (field & 7u) {
    case 0: rec.magic = (uint8_t)value; break;
    case 1: rec.version = (uint8_t)value; break;
    case 2: rec.length = value; break;
    case 3: rec.cells = (uint8_t)value; break;
    case 4: rec.chem = (uint8_t)value; break;
    case 5: rec.t_max = (int16_t)(value & 0x7Fu); break;
    default: rec.check = value; break;
    }
    return validate(&rec);
}
