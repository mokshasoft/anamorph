-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Address map of the STM32F103 (RM0008) and the Cortex-M3 system space,
-- used to name fixed addresses in decompiled C. This is chip knowledge,
-- not ISA knowledge: another Cortex-M part would get its own table.
--
-- Register names follow the CMSIS / StdPeriph headers (GPIOB->BSRR,
-- USART1->SR, SCB->VTOR), and so do their widths (16 bits for the timers,
-- USART, SPI and I2C). Addresses outside every block stay raw.
module Disasm.ISA.Thumb2.STM32F1
  ( memSym
  , ptrSym
  , device
  , chip
  , declares
  ) where

import           Data.Bits ((.&.), shiftR)
import           Disasm.Chip (Block(Block), Chip(Chip), Reg(Reg), Style(Pointers), regs)
import qualified Disasm.Chip as Chip
import           Disasm.IR (Device, MemSym(MemIO, MemVar))
import           Numeric (showHex)

-- | Name for an access to a fixed address.
memSym :: Integer -> Int -> Maybe MemSym
memSym a n
  | a >= 0x20000000, a < 0x20020000 = Just (MemVar ("g_" ++ hex a))
  | a >= 0x08000000, a < 0x08080000 = Just (MemVar ("rom_" ++ hex a))
  | n == 32, (o, 0) <- (a .&. 0xFFFFFF) `divMod` 4, o < 0x800000
  , a >= 0x22000000 && a < 0x22400000 || a >= 0x42000000 && a < 0x42400000 =      -- the bit-band aliases (SRAM, peripherals)
      Just (MemIO ("BITBAND(0x" ++ hex (a .&. 0xF0000000 + (a .&. 0x3FFFFF) `shiftR` 5) ++ ", " ++ show ((a `shiftR` 2) .&. 7) ++ ")"))
  | otherwise = Chip.access chip a n

-- | Name for a constant that is a peripheral base or RAM variable address.
ptrSym :: Integer -> Maybe MemSym
ptrSym a
  | a >= 0x20000000, a < 0x20020000 = Just (MemVar ("g_" ++ hex a))
  | otherwise = Chip.base chip a

-- | The device that starts at an address.
device :: Integer -> Maybe Device
device = Chip.device chip

-- | The C declarations of the devices used.
declares :: (String -> Bool) -> [String]
declares used =
  [ "/* bit n of the byte at address a, as a word of its own */\n\
    \#define BITBAND(a, n) (*(volatile uint32_t *)(((a) & 0xf0000000) + 0x2000000 + (((a) & 0xfffff) << 5) + ((n) << 2)))" | used "BITBAND" ]
  ++ Chip.declarations chip used

hex :: Integer -> String
hex n = showHex n ""

chip :: Chip
chip = Chip 8 Pointers $ map (\(n, b, s, rs) -> Block n b s rs)
  [ ("TIM2", 0x40000000, 0x400, tim), ("TIM3", 0x40000400, 0x400, tim)
  , ("TIM4", 0x40000800, 0x400, tim), ("TIM5", 0x40000C00, 0x400, tim)
  , ("TIM6", 0x40001000, 0x400, tim), ("TIM7", 0x40001400, 0x400, tim)
  , ("RTC", 0x40002800, 0x400, regs2 ["CRH", "CRL", "PRLH", "PRLL", "DIVH", "DIVL", "CNTH", "CNTL", "ALRH", "ALRL"])
  , ("WWDG", 0x40002C00, 0x400, regs4 ["CR", "CFR", "SR"])
  , ("IWDG", 0x40003000, 0x400, regs4 ["KR", "PR", "RLR", "SR"])
  , ("SPI2", 0x40003800, 0x400, spi), ("SPI3", 0x40003C00, 0x400, spi)
  , ("USART2", 0x40004400, 0x400, usart), ("USART3", 0x40004800, 0x400, usart)
  , ("UART4", 0x40004C00, 0x400, usart), ("UART5", 0x40005000, 0x400, usart)
  , ("I2C1", 0x40005400, 0x400, i2c), ("I2C2", 0x40005800, 0x400, i2c)
  , ("USB", 0x40005C00, 0x400, [])
  , ("CAN1", 0x40006400, 0x400, regs4 ["MCR", "MSR", "TSR", "RF0R", "RF1R", "IER", "ESR", "BTR"])
  , ("BKP", 0x40006C00, 0x400, [])
  , ("PWR", 0x40007000, 0x400, regs4 ["CR", "CSR"])
  , ("DAC", 0x40007400, 0x400, [])
  , ("AFIO", 0x40010000, 0x400, regs4 ["EVCR", "MAPR", "EXTICR[0]", "EXTICR[1]", "EXTICR[2]", "EXTICR[3]", "RESERVED0", "MAPR2"])
  , ("EXTI", 0x40010400, 0x400, regs4 ["IMR", "EMR", "RTSR", "FTSR", "SWIER", "PR"])
  , ("GPIOA", 0x40010800, 0x400, gpio), ("GPIOB", 0x40010C00, 0x400, gpio)
  , ("GPIOC", 0x40011000, 0x400, gpio), ("GPIOD", 0x40011400, 0x400, gpio)
  , ("GPIOE", 0x40011800, 0x400, gpio), ("GPIOF", 0x40011C00, 0x400, gpio)
  , ("GPIOG", 0x40012000, 0x400, gpio)
  , ("ADC1", 0x40012400, 0x400, adc), ("ADC2", 0x40012800, 0x400, adc)
  , ("TIM1", 0x40012C00, 0x400, tim), ("SPI1", 0x40013000, 0x400, spi)
  , ("TIM8", 0x40013400, 0x400, tim), ("USART1", 0x40013800, 0x400, usart)
  , ("ADC3", 0x40013C00, 0x400, adc)
  , ("SDIO", 0x40018000, 0x400, [])
  , ("DMA1", 0x40020000, 0x400, dma), ("DMA2", 0x40020400, 0x400, dma)
  , ("RCC", 0x40021000, 0x400, regs4 ["CR", "CFGR", "CIR", "APB2RSTR", "APB1RSTR", "AHBENR", "APB2ENR", "APB1ENR", "BDCR", "CSR"])
  , ("FLASH", 0x40022000, 0x400, regs4 ["ACR", "KEYR", "OPTKEYR", "SR", "CR", "AR", "RESERVED", "OBR", "WRPR"])
  , ("CRC", 0x40023000, 0x400, [Reg 0 "DR" 32, Reg 4 "IDR" 8, Reg 8 "CR" 32])
  , ("SysTick", 0xE000E010, 0x10, regs4 ["CTRL", "LOAD", "VAL", "CALIB"])
  , ("NVIC", 0xE000E100, 0x400,
       regs 32 [ (o + 4 * k, r ++ "[" ++ show k ++ "]") | (o, r) <- [(0, "ISER"), (0x80, "ICER"), (0x100, "ISPR"), (0x180, "ICPR"), (0x200, "IABR")], k <- [0 .. 7] ]
       ++ regs 8 [ (0x300 + k, "IP[" ++ show k ++ "]") | k <- [0 .. 67] ])
  , ("SCB", 0xE000ED00, 0x40,
       regs4 ["CPUID", "ICSR", "VTOR", "AIRCR", "SCR", "CCR"]
       ++ regs 8 [ (0x18 + k, "SHP[" ++ show k ++ "]") | k <- [0 .. 11] ]
       ++ regs 32 [ (0x24, "SHCSR"), (0x28, "CFSR"), (0x2C, "HFSR"), (0x30, "DFSR"), (0x34, "MMFAR"), (0x38, "BFAR"), (0x3C, "AFSR") ])
  , ("DBGMCU", 0xE0042000, 0x10, regs4 ["IDCODE", "CR"])
  ]
  where
    regs4 names = regs 32 [ (4 * i, n) | (i, n) <- zip [0 ..] names ]
    -- 16 bits each, at every other halfword
    regs2 names = regs 16 [ (4 * i, n) | (i, n) <- zip [0 ..] names ]
    gpio  = regs4 ["CRL", "CRH", "IDR", "ODR", "BSRR", "BRR", "LCKR"]
    usart = regs2 ["SR", "DR", "BRR", "CR1", "CR2", "CR3", "GTPR"]
    spi   = regs2 ["CR1", "CR2", "SR", "DR", "CRCPR", "RXCRCR", "TXCRCR", "I2SCFGR", "I2SPR"]
    i2c   = regs2 ["CR1", "CR2", "OAR1", "OAR2", "DR", "SR1", "SR2", "CCR", "TRISE"]
    tim   = regs2 ["CR1", "CR2", "SMCR", "DIER", "SR", "EGR", "CCMR1", "CCMR2", "CCER", "CNT", "PSC", "ARR", "RCR", "CCR1", "CCR2", "CCR3", "CCR4", "BDTR", "DCR", "DMAR"]
    adc   = regs4 ["SR", "CR1", "CR2", "SMPR1", "SMPR2", "JOFR1", "JOFR2", "JOFR3", "JOFR4", "HTR", "LTR", "SQR1", "SQR2", "SQR3", "JSQR", "JDR1", "JDR2", "JDR3", "JDR4", "DR"]
    dma   = regs 32 $ [(0, "ISR"), (4, "IFCR")]
            ++ concat [ [ (8 + 20 * (c - 1) + 4 * i, r ++ show c) | (i, r) <- zip [0 ..] ["CCR", "CNDTR", "CPAR", "CMAR"] ] | c <- [1 .. 7 :: Integer] ]
