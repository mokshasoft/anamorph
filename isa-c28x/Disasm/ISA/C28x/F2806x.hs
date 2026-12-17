-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Data-space map of the TMS320F2806x (F28067), used to name fixed
-- addresses in decompiled C. Chip knowledge, not ISA knowledge.
--
-- Block names and bases follow TI's DSP2806x header files (the linker
-- command file DSP2806x_Headers_nonBIOS.cmd); register names are given
-- only for the frames whose layout is certain (SCI, SPI, I2C, CPU timers,
-- PIE, GPIO, ePWM, eCAN, ADC results, the watchdog/clock registers).
-- Addresses are 16-bit words.
module Disasm.ISA.C28x.F2806x
  ( memSym
  , ptrSym
  , device
  , chip
  , declares
  , trapVector
  , isVector
  ) where

import           Disasm.Chip (Block(Block), Chip(Chip), Style(Objects), regs)
import qualified Disasm.Chip as Chip
import           Disasm.IR (Device, MemSym(MemVar))
import           Numeric (showHex)

memSym :: Integer -> Int -> Maybe MemSym
memSym a n
  | ram a = Just (MemVar ("g_" ++ hex a))
  | a >= 0x3D7800, a < 0x3F8000 = Just (MemVar ("c_" ++ hex a))   -- OTP + flash: constants
  | otherwise = Chip.access chip a n

-- | Constants used as pointers: peripheral frame bases only. (RAM
-- addresses are 16-bit numbers like any other here: 0xFFFF or 0x8000 are
-- far more often masks and limits than pointers.)
ptrSym :: Integer -> Maybe MemSym
ptrSym = Chip.base chip

-- | Where the handler of a CPU interrupt vector is, as TRAP takes it: the
-- PIE's table. (Until the program turns the PIE on it is the boot ROM's,
-- whose handlers are not in the image.)
trapVector :: Integer -> Integer
trapVector n = 0x0D00 + 2 * n

-- | Is this address in that table?
isVector :: Integer -> Bool
isVector a = a >= 0x0D00 && a < 0x0E00

-- M0/M1 SARAM and L0-L8 SARAM; CLA message RAMs.
ram :: Integer -> Bool
ram a = a < 0x800 || (a >= 0x8000 && a < 0x14000) || (a >= 0x1480 && a < 0x1580)

-- | The device that starts at an address.
device :: Integer -> Maybe Device
device = Chip.device chip

-- | The C declarations of the devices used.
declares :: (String -> Bool) -> [String]
declares = Chip.declarations chip

hex :: Integer -> String
hex n = showHex n ""

chip :: Chip
chip = Chip 16 Objects $ map (\(n, b, s, rs) -> Block n b s rs) $
  [ ("DevEmuRegs", 0x0880, 0x105, [])
  , ("FlashRegs", 0x0A80, 0x60, regs 16 [(0, "FOPT"), (2, "FPWR"), (3, "FSTATUS"), (4, "FSTDBYWAIT"), (5, "FACTIVEWAIT"), (6, "FBANKWAIT"), (7, "FOTPWAIT")])
  , ("CsmRegs", 0x0AE0, 0x10, regs 16 $ [ (k, "KEY" ++ show k) | k <- [0 .. 7] ] ++ [(0xF, "CSMSCR")])
  , ("AdcResult", 0x0B00, 0x20, regs 16 [ (k, "ADCRESULT" ++ show k) | k <- [0 .. 15] ])
  , ("CpuTimer0Regs", 0x0C00, 8, timer), ("CpuTimer1Regs", 0x0C08, 8, timer), ("CpuTimer2Regs", 0x0C10, 8, timer)
  , ("PieCtrlRegs", 0x0CE0, 0x20, regs 16 $ [(0, "PIECTRL"), (1, "PIEACK")]
       ++ concat [ [(2 * g, "PIEIER" ++ show g), (2 * g + 1, "PIEIFR" ++ show g)] | g <- [1 .. 12] ])
  , ("PieVectTable", 0x0D00, 0x100, regs 32 $ zip [2 * 13, 2 * 14 ..]
       (["TINT1", "TINT2", "DATALOG", "RTOSINT", "EMUINT", "NMI", "ILLEGAL"] ++ [ "USER" ++ show k | k <- [1 .. 12 :: Int] ])
       ++ [ (0x40 + 16 * g + 2 * i, r) | (g, rs) <- zip [0 ..] pie, (i, r) <- zip [0 ..] rs, not (null r) ])
  , ("DmaRegs", 0x1000, 0x200, [])
  , ("Cla1Regs", 0x1400, 0x80, [])
  , ("ECanaRegs", 0x6000, 0x40, regs 32 [ (2 * i, r) | (i, r) <- zip [0 ..] ecan ])
  , ("ECanaLAMRegs", 0x6040, 0x40, []), ("ECanaMOTSRegs", 0x6080, 0x40, []), ("ECanaMOTORegs", 0x60C0, 0x40, [])
  , ("ECanaMboxes", 0x6100, 0x100,
       regs 32 $ concat [ [ (8 * m + 2 * i, "MBOX" ++ show m ++ "." ++ r) | (i, r) <- zip [0 ..] ["MSGID", "MSGCTRL", "MDL", "MDH"] ] | m <- [0 .. 31] ])
  , ("Comp1Regs", 0x6400, 0x20, []), ("Comp2Regs", 0x6420, 0x20, []), ("Comp3Regs", 0x6440, 0x20, [])
  ]
  ++ [ ("EPwm" ++ show k ++ "Regs", 0x6800 + 0x40 * (k - 1), 0x40, epwm) | k <- [1 .. 8] ]
  ++
  [ ("ECap1Regs", 0x6A00, 0x20, ecap), ("ECap2Regs", 0x6A20, 0x20, ecap), ("ECap3Regs", 0x6A40, 0x20, ecap)
  , ("HRCap1Regs", 0x6AC0, 0x20, []), ("HRCap2Regs", 0x6AE0, 0x20, [])
  , ("EQep1Regs", 0x6B00, 0x40, []), ("EQep2Regs", 0x6B40, 0x40, [])
  , ("LinaRegs", 0x6C00, 0x80, [])
  , ("GpioCtrlRegs", 0x6F80, 0x40,
       regs 32 [(0, "GPACTRL"), (2, "GPAQSEL1"), (4, "GPAQSEL2"), (6, "GPAMUX1"), (8, "GPAMUX2"), (0xA, "GPADIR"), (0xC, "GPAPUD"),
        (0x10, "GPBCTRL"), (0x12, "GPBQSEL1"), (0x16, "GPBMUX1"), (0x1A, "GPBDIR"), (0x1C, "GPBPUD")])
  , ("GpioDataRegs", 0x6FC0, 0x20,
       regs 32 [(0, "GPADAT"), (2, "GPASET"), (4, "GPACLEAR"), (6, "GPATOGGLE"), (8, "GPBDAT"), (0xA, "GPBSET"), (0xC, "GPBCLEAR"), (0xE, "GPBTOGGLE"),
        (0x18, "AIODAT"), (0x1A, "AIOSET"), (0x1C, "AIOCLEAR"), (0x1E, "AIOTOGGLE")])
  , ("GpioIntRegs", 0x6FE0, 0x20, [])
  , ("SysCtrlRegs", 0x7010, 0x30,
       regs 16 [(0x1, "PLLSTS"), (0xB, "LOSPCP"), (0xC, "PCLKCR0"), (0xD, "PCLKCR1"), (0xE, "LPMCR0"), (0x10, "PCLKCR3"),
        (0x11, "PLLCR"), (0x12, "SCSR"), (0x13, "WDCNTR"), (0x15, "WDKEY"), (0x19, "WDCR")])
  , ("SpiaRegs", 0x7040, 0x10, spi)
  , ("SciaRegs", 0x7050, 0x10, sci)
  , ("NmiIntruptRegs", 0x7060, 0x10, [])
  , ("XIntruptRegs", 0x7070, 0x10, regs 16 [(0, "XINT1CR"), (1, "XINT2CR"), (2, "XINT3CR"), (8, "XINT1CTR"), (9, "XINT2CTR"), (0xA, "XINT3CTR")])
  , ("AdcRegs", 0x7100, 0x80,
       regs 16 $ [(0, "ADCCTL1"), (1, "ADCCTL2"), (4, "ADCINTFLG"), (5, "ADCINTFLGCLR"), (6, "ADCINTOVF"), (7, "ADCINTOVFCLR"),
        (8, "INTSEL1N2"), (9, "INTSEL3N4"), (0xA, "INTSEL5N6"), (0xB, "INTSEL7N8"), (0xC, "INTSEL9N10"), (0x10, "SOCPRICTL"),
        (0x12, "ADCSAMPLEMODE"), (0x14, "ADCINTSOCSEL1"), (0x15, "ADCINTSOCSEL2"), (0x18, "ADCSOCFLG1"), (0x1A, "ADCSOCFRC1"),
        (0x1C, "ADCSOCOVF1"), (0x1E, "ADCSOCOVFCLR1")] ++ [ (0x20 + k, "ADCSOC" ++ show k ++ "CTL") | k <- [0 .. 15] ]
        ++ [(0x40, "ADCREFTRIM"), (0x41, "ADCOFFTRIM"), (0x4C, "COMPHYSTCTL"), (0x4F, "ADCREV")])
  , ("SpibRegs", 0x7740, 0x10, spi)
  , ("ScibRegs", 0x7750, 0x10, sci)
  , ("I2caRegs", 0x7900, 0x40,
       regs 16 [(0, "I2COAR"), (1, "I2CIER"), (2, "I2CSTR"), (3, "I2CCLKL"), (4, "I2CCLKH"), (5, "I2CCNT"), (6, "I2CDRR"), (7, "I2CSAR"),
        (8, "I2CDXR"), (9, "I2CMDR"), (0xA, "I2CISRC"), (0xB, "I2CEMDR"), (0xC, "I2CPSC"), (0x20, "I2CFFTX"), (0x21, "I2CFFRX")])
  , ("McbspaRegs", 0x5000, 0x40, [])
  ]
  where
    -- the interrupts of the PIE's groups 1 to 12 (in TI's header two of them,
    -- in groups 1 and 10, have one name and only the first is there)
    pie = [ ["ADCINT1", "ADCINT2", "", "XINT1", "XINT2", "ADCINT9", "TINT0", "WAKEINT"]
          , [ "EPWM" ++ show k ++ "_TZINT" | k <- [1 .. 8 :: Int] ], [ "EPWM" ++ show k ++ "_INT" | k <- [1 .. 8 :: Int] ]
          , ["ECAP1_INT", "ECAP2_INT", "ECAP3_INT", "", "", "", "HRCAP1_INT", "HRCAP2_INT"]
          , ["EQEP1_INT", "EQEP2_INT", "", "HRCAP3_INT", "HRCAP4_INT", "", "", "USB0_INT"]
          , ["SPIRXINTA", "SPITXINTA", "SPIRXINTB", "SPITXINTB", "MRINTA", "MXINTA"]
          , [ "DINTCH" ++ show k | k <- [1 .. 6 :: Int] ], ["I2CINT1A", "I2CINT2A"]
          , ["SCIRXINTA", "SCITXINTA", "SCIRXINTB", "SCITXINTB", "ECAN0INTA", "ECAN1INTA"]
          , ["", "", "ADCINT3", "ADCINT4", "ADCINT5", "ADCINT6", "ADCINT7", "ADCINT8"]
          , [ "CLA1_INT" ++ show k | k <- [1 .. 8 :: Int] ], ["XINT3", "", "", "", "", "", "LVF", "LUF"] ]
    ecap  = regs 32 [(0, "TSCTR"), (2, "CTRPHS"), (4, "CAP1"), (6, "CAP2"), (8, "CAP3"), (0xA, "CAP4")]
            ++ regs 16 [(0x14, "ECCTL1"), (0x15, "ECCTL2"), (0x16, "ECEINT"), (0x17, "ECFLG"), (0x18, "ECCLR"), (0x19, "ECFRC")]
    timer = regs 32 [(0, "TIM"), (2, "PRD")] ++ regs 16 [(4, "TCR"), (6, "TPR"), (7, "TPRH")]
    sci   = regs 16 [(0, "SCICCR"), (1, "SCICTL1"), (2, "SCIHBAUD"), (3, "SCILBAUD"), (4, "SCICTL2"), (5, "SCIRXST"), (6, "SCIRXEMU"),
             (7, "SCIRXBUF"), (9, "SCITXBUF"), (0xA, "SCIFFTX"), (0xB, "SCIFFRX"), (0xC, "SCIFFCT"), (0xF, "SCIPRI")]
    spi   = regs 16 [(0, "SPICCR"), (1, "SPICTL"), (2, "SPISTS"), (4, "SPIBRR"), (6, "SPIRXEMU"), (7, "SPIRXBUF"), (8, "SPITXBUF"),
             (9, "SPIDAT"), (0xA, "SPIFFTX"), (0xB, "SPIFFRX"), (0xC, "SPIFFCT"), (0xF, "SPIPRI")]
    epwm  = regs 16 $ zip [0 ..] ["TBCTL", "TBSTS", "TBPHSHR", "TBPHS", "TBCTR", "TBPRD", "TBPRDHR", "CMPCTL", "CMPAHR", "CMPA", "CMPB",
                        "AQCTLA", "AQCTLB", "AQSFRC", "AQCSFRC", "DBCTL", "DBRED", "DBFED", "TZSEL", "TZDCSEL", "TZCTL",
                        "TZEINT", "TZFLG", "TZCLR", "TZFRC", "ETSEL", "ETPS", "ETFLG", "ETCLR", "ETFRC", "PCCTL"]
    ecan  = ["CANME", "CANMD", "CANTRS", "CANTRR", "CANTA", "CANAA", "CANRMP", "CANRML", "CANRFP", "CANGAM", "CANMC",
             "CANBTC", "CANES", "CANTEC", "CANREC", "CANGIF0", "CANGIM", "CANGIF1", "CANMIM", "CANMIL", "CANOPC",
             "CANTIOC", "CANRIOC", "CANTSC", "CANTOC", "CANTOS"]
