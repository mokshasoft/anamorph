/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: function pointers passed to helpers (filter callbacks, per-channel handler structs) */
#include <stdint.h>

typedef int16_t (*filt_fn)(int16_t in, int16_t *state);

typedef struct {
    filt_fn fn;
    int16_t state;
    uint8_t gain;
} chan_t;

int16_t chan_state[4];
int16_t chan_out[4];

static int16_t f_pass(int16_t in, int16_t *state)
{
    *state = in;
    return in;
}

static int16_t f_lowpass(int16_t in, int16_t *state)
{
    int32_t s = *state;
    s += ((int32_t)in - s) / 8;
    *state = (int16_t)s;
    return (int16_t)s;
}

static int16_t f_diff(int16_t in, int16_t *state)
{
    int32_t d = (int32_t)in - *state;
    *state = in;
    return (int16_t)(d > 32767 ? 32767 : d < -32768 ? -32768 : d);
}

static int16_t f_rect(int16_t in, int16_t *state)
{
    int16_t r = in < 0 ? (in == -32768 ? 32767 : (int16_t)-in) : in;
    *state = (int16_t)((*state > r) ? *state : r);
    return r;
}

static int16_t apply(chan_t *c, int16_t in)
{
    int32_t v = c->fn(in, &c->state);
    v = (v * c->gain) / 16;
    if (v > 32767) v = 32767;
    if (v < -32768) v = -32768;
    return (int16_t)v;
}

static int32_t run_all(chan_t *ch, uint32_t n, int16_t in, int16_t (*post)(int16_t))
{
    uint32_t i;
    int32_t sum = 0;
    for (i = 0; i < n; i++) {
        chan_out[i & 3u] = post(apply(&ch[i], in));
        sum += chan_out[i & 3u];
    }
    return sum;
}

static int16_t post_id(int16_t x) { return x; }
static int16_t post_half(int16_t x) { return (int16_t)(x / 2); }

int32_t t_filter(int16_t in, uint8_t gain, uint8_t half)
{
    chan_t ch[4];
    filt_fn fns[4] = { f_pass, f_lowpass, f_diff, f_rect };
    uint32_t i;
    int32_t r;
    for (i = 0; i < 4; i++) {
        ch[i].fn = fns[i];
        ch[i].state = chan_state[i];
        ch[i].gain = (uint8_t)((gain >> i) & 31u);
    }
    r = run_all(ch, 4, in, half ? post_half : post_id);
    for (i = 0; i < 4; i++)
        chan_state[i] = ch[i].state;
    return r;
}
