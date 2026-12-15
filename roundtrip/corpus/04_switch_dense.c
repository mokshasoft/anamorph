/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: dense switch (jump table) dispatching inverter commands */
#include <stdint.h>

uint16_t out_voltage = 230;
uint16_t out_freq = 50;
uint8_t mode;
uint8_t buzzer_on;
uint16_t fan_pwm;
uint32_t cmd_count[12];

int32_t t_command(uint8_t cmd, uint16_t arg)
{
    int32_t r = 0;
    cmd_count[cmd < 11 ? cmd : 11]++;
    switch (cmd) {
    case 0: r = out_voltage; break;
    case 1: out_voltage = (uint16_t)(arg > 240 ? 240 : (arg < 200 ? 200 : arg)); r = out_voltage; break;
    case 2: r = out_freq; break;
    case 3: out_freq = (arg == 60) ? 60 : 50; r = out_freq; break;
    case 4: mode = (uint8_t)(arg & 3); r = mode; break;
    case 5: r = mode; break;
    case 6: buzzer_on = (uint8_t)(arg != 0); r = buzzer_on; break;
    case 7: fan_pwm = (uint16_t)(arg % 1001); r = fan_pwm; break;
    case 8: r = (int32_t)fan_pwm * 100 / 1000; break;
    case 9: out_voltage = 230; out_freq = 50; mode = 0; r = 1; break;
    case 10: r = (int32_t)out_voltage * out_freq; break;
    default: r = -1; break;
    }
    return r;
}

uint8_t t_hex_digit(uint8_t n)
{
    switch (n & 15) {
    case 0: return '0';
    case 1: return '1';
    case 2: return '2';
    case 3: return '3';
    case 4: return '4';
    case 5: return '5';
    case 6: return '6';
    case 7: return '7';
    case 8: return '8';
    case 9: return '9';
    case 10: return 'A';
    case 11: return 'B';
    case 12: return 'C';
    case 13: return 'D';
    case 14: return 'E';
    default: return 'F';
    }
}

int16_t t_seg_decode(uint8_t seg)
{
    switch (seg) {
    case 0x3F: return 0;
    case 0x06: return 1;
    case 0x5B: return 2;
    case 0x4F: return 3;
    case 0x66: return 4;
    case 0x6D: return 5;
    case 0x7D: return 6;
    case 0x07: return 7;
    case 0x7F: return 8;
    case 0x6F: return 9;
    default: return -1;
    }
}
