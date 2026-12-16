/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: one switch with a dense range, scattered values and negative
 * ones (a binary search with jump tables in it), with bodies that break,
 * return, run into each other and share a tail */
#include <stdint.h>

uint32_t events[4];
uint16_t level;
int32_t last_error;

__attribute__((noinline)) static int32_t event(uint8_t code, int16_t arg)
{
    int32_t r = 0;
    events[0]++;
    switch (code) {
    case 1: level = (uint16_t)arg; break;
    case 2: level += (uint16_t)arg; break;
    case 3: level -= (uint16_t)arg; /* falls through */
    case 4: events[1]++; break;
    case 5: return level;
    case 6: level ^= 0x55; r = 6; break;
    case 7: case 8: events[2] += (uint32_t)(uint16_t)arg; break;
    case 35: if (arg > 100) return -1; level = 35; break;
    case 50: r = arg * 3; break;
    case 77: level = (uint16_t)(level << 1); r = level; break;
    case 120: case 121: events[3] = code; break;
    case 200: last_error = arg; r = -2; break;
    case 255: last_error = 0; level = 0; return 255;
    default: r = code; break;
    }
    events[1] += (uint32_t)r;
    return r + level;
}

__attribute__((noinline)) static int32_t signed_code(int32_t code)
{
    switch (code) {
    case -100: return 1;
    case -7: last_error++; return 2;
    case -1: return last_error;
    case 0: return 4;
    case 3: last_error = code; return 5;
    case 19: return 6;
    case 64: return 7;
    case 1000: return 8;
    default: return 0;
    }
}

/* (every case, and values next to one) */
static const uint8_t codes[32] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 34, 35, 36, 49, 50, 51,
                                   76, 77, 78, 119, 120, 121, 122, 199, 200, 201, 254, 255, 1, 5, 35, 77 };
static const int32_t numbers[16] = { -100, -7, -1, 0, 3, 19, 64, 1000, -101, -2, 1, 4, 1001, 65,
                                     INT32_MIN, INT32_MAX };

int32_t t_event(uint8_t i, int16_t arg) { return event(codes[i & 31], arg); }
int32_t t_event_any(uint8_t code, int16_t arg) { return event(code, arg); }
int32_t t_signed(uint8_t i) { return signed_code(numbers[i & 15]); }
int32_t t_signed_any(int32_t code) { return signed_code(code); }

/* a state machine: the switch in a loop, its value set by its cases */
uint32_t t_machine(uint32_t bits, uint8_t n)
{
    uint32_t state = 0, sum = 0, i;
    for (i = 0; i < (n & 31u); i++) {
        uint32_t in = (bits >> i) & 0xFF;
        switch (state) {
        case 0: state = (in & 1) ? 9 : 20; break;
        case 9: sum += in; state = (in > 128) ? 20 : 41; break;
        case 20: sum ^= in; state = 41; break;
        case 41: sum = sum * 3 + 1; state = (in & 2) ? 90 : 0; break;
        case 90: if (in & 4) return sum; state = 7; break;
        default: state = 0; break;
        }
    }
    return sum + state;
}
