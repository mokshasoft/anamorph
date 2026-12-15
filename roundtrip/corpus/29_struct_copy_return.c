/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: struct copy (assignment) and structs returned by value from static helpers */
#include <stdint.h>

typedef struct {
    int16_t x;
    int16_t y;
} vec2_t;

typedef struct {
    uint32_t id;
    vec2_t pos;
    vec2_t vel;
    uint16_t hp;
    uint16_t pad;
} ent_t;

ent_t ents[4] = {
    {1, {0, 0}, {1, 2}, 100, 0},
    {2, {10, -5}, {-1, 0}, 50, 0},
    {3, {-100, 30}, {3, -3}, 75, 0},
    {4, {7, 7}, {0, 0}, 1, 0}
};
ent_t snapshot;

static vec2_t vadd(vec2_t a, vec2_t b)
{
    vec2_t r;
    r.x = (int16_t)(uint16_t)((uint16_t)a.x + (uint16_t)b.x);
    r.y = (int16_t)(uint16_t)((uint16_t)a.y + (uint16_t)b.y);
    return r;
}

static ent_t ent_step(ent_t e, int16_t gravity)
{
    ent_t n = e;
    n.vel.y = (int16_t)(uint16_t)((uint16_t)n.vel.y + (uint16_t)gravity);
    n.pos = vadd(n.pos, n.vel);
    if (n.pos.y < 0) {
        n.pos.y = 0;
        n.vel.y = 0;
        if (n.hp > 0)
            n.hp--;
    }
    return n;
}

static vec2_t vmin(vec2_t a, vec2_t b)
{
    vec2_t r = a;
    if (b.x < r.x) r.x = b.x;
    if (b.y < r.y) r.y = b.y;
    return r;
}

int32_t t_step(uint8_t idx, int16_t gravity)
{
    uint32_t i = idx & 3u;
    ent_t e = ents[i];
    snapshot = e;
    ents[i] = ent_step(e, gravity);
    return ents[i].pos.x + ents[i].pos.y * 2 + ents[i].hp;
}

uint32_t t_swap(uint8_t a, uint8_t b)
{
    ent_t t = ents[a & 3u];
    ents[a & 3u] = ents[b & 3u];
    ents[b & 3u] = t;
    return ents[0].id * 1000u + ents[3].id;
}

int32_t t_bbox(int16_t dx, int16_t dy)
{
    vec2_t m = ents[0].pos;
    vec2_t d;
    uint32_t i;
    d.x = dx;
    d.y = dy;
    for (i = 1; i < 4; i++)
        m = vmin(m, vadd(ents[i].pos, d));
    return (int32_t)m.x * 65536 + (uint16_t)m.y;
}
