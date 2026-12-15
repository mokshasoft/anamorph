/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: sparse switch (Modbus holding register map), compiled as compare tree */
#include <stdint.h>

uint16_t reg_batt_mv = 13250;
int16_t reg_batt_ma = -1520;
uint16_t reg_pv_mv = 38000;
int16_t reg_temp = 31;
uint16_t reg_status = 0x0011;
uint16_t reg_max_charge = 6000;
uint32_t reg_energy_wh = 123456;
uint32_t bad_reads;

int32_t t_read_reg(uint16_t addr)
{
    switch (addr) {
    case 0x0001: return reg_batt_mv;
    case 0x0002: return reg_batt_ma;
    case 0x0010: return reg_pv_mv;
    case 0x0035: return reg_temp;
    case 0x0100: return reg_status;
    case 0x0101: return reg_status & 0xFF;
    case 0x1000: return reg_max_charge;
    case 0x2000: return (int32_t)(reg_energy_wh >> 16);
    case 0x2001: return (int32_t)(reg_energy_wh & 0xFFFF);
    case 0x7FFF: return 0x1234;
    case 0xFFFF: return -2;
    default:
        bad_reads++;
        return -1;
    }
}

uint8_t t_write_reg(uint16_t addr, uint16_t value)
{
    switch (addr) {
    case 0x0100:
        reg_status = (uint16_t)(reg_status & 0xFF00u) | (value & 0xFFu);
        return 0;
    case 0x1000:
        if (value > 8000)
            return 3;
        reg_max_charge = value;
        return 0;
    case 0x2000:
    case 0x2001:
        if (value != 0)
            return 3;
        reg_energy_wh = 0;
        return 0;
    case 0x4242:
        reg_temp = (int16_t)value;
        return 0;
    default:
        return 2;
    }
}

uint32_t t_scale(int32_t code, uint32_t raw)
{
    switch (code) {
    case -1000: return raw >> 10;
    case -7: return raw / 7u;
    case 3: return raw * 3u;
    case 100: return raw * 100u;
    case 4096: return raw << 12;
    case 1000000: return raw ^ 0xF4240u;
    case INT32_MIN: return ~raw;
    default: return raw;
    }
}
