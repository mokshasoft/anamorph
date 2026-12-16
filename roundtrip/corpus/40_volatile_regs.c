/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: volatile globals (simulated peripheral registers), read-modify-write and polling loops */
#include <stdint.h>

volatile uint32_t TIM_CNT;
volatile uint32_t TIM_CR = 0x0001;
volatile uint16_t ADC_DR = 0x0800;
volatile uint8_t ADC_SR;
volatile uint32_t GPIO_ODR;
uint32_t poll_iterations;

#define SR_EOC 0x02u

static uint16_t adc_read(uint8_t ch)
{
    uint32_t guard = 0;
    ADC_SR = (uint8_t)(ADC_SR & ~SR_EOC);
    ADC_DR = (uint16_t)(ADC_DR + ch * 37u + 1u);   /* "hardware" converts */
    ADC_SR = (uint8_t)(ADC_SR | SR_EOC);
    while (!(ADC_SR & SR_EOC) && guard < 100)
        guard++;
    poll_iterations += guard + 1u;
    return (uint16_t)(ADC_DR & 0x0FFFu);
}

uint16_t t_sample(uint8_t ch, uint8_t n)
{
    uint32_t sum = 0, i, cnt = (n & 7u) + 1u;
    for (i = 0; i < cnt; i++)
        sum += adc_read(ch & 15u);
    return (uint16_t)(sum / cnt);
}

uint32_t t_gpio(uint32_t set, uint32_t clr, uint8_t toggle_pin)
{
    GPIO_ODR = GPIO_ODR | set;
    GPIO_ODR = GPIO_ODR & ~clr;
    GPIO_ODR = GPIO_ODR ^ ((uint32_t)1 << (toggle_pin & 31u));
    return GPIO_ODR;
}

uint32_t t_delay(uint16_t ticks)
{
    uint32_t start = TIM_CNT;
    uint32_t loops = 0;
    TIM_CR = TIM_CR | 1u;
    while ((uint32_t)(TIM_CNT - start) < (ticks & 0x3FFu)) {
        TIM_CNT = TIM_CNT + 1u;
        loops++;
    }
    TIM_CR = TIM_CR & ~1u;
    return loops + TIM_CR;
}
