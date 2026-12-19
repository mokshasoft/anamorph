-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Thumb-2 mnemonics. The decoder produces them and the lifter matches
-- them, so a lifter case for a mnemonic the decoder never produces does
-- not compile (a string could be mistyped and never match).
module Disasm.ISA.Thumb2.Mn
  ( Mn(..)
  , Halving(..)
  , Lanes(..)
  , mnText
  , byteForm
  , unpriv
  ) where

import           Data.Char (toLower)

data Mn
  = Adc
  | Add
  | Addw
  | Adr
  | And
  | Asr
  | B
  | Bfc
  | Bfi
  | Bic
  | Bkpt
  | Bl
  | Blx
  | Bx
  | Cbnz
  | Cbz
  | Clrex
  | Clz
  | Cmn
  | Cmp
  | Cpsid
  | Cpsie
  | Dbg
  | Dmb
  | Dsb
  | Eor
  | Isb
  | Ldm
  | Ldmdb
  | Ldr
  | Ldrb
  | Ldrd
  | Ldrex
  | Ldrexb
  | Ldrexh
  | Ldrh
  | Ldrsb
  | Ldrsh
  | Lsl
  | Lsr
  | Mla
  | Mls
  | Mov
  | Movt
  | Movw
  | Mrs
  | Msr
  | Mul
  | Mvn
  | Nop
  | Orn
  | Orr
  | Pld
  | Pli
  | Pop
  | Push
  | Rbit
  | Rev
  | Rev16
  | Revsh
  | Ror
  | Rrx
  | Rsb
  | Sbc
  | Sbfx
  | Sdiv
  | Sev
  | Smlal
  | Smull
  | Ssat
  | Stm
  | Stmdb
  | Str
  | Strb
  | Strd
  | Strex
  | Strexb
  | Strexh
  | Strh
  | Sub
  | Subw
  | Svc
  | Sxtab
  | Sxtah
  | Sxtb
  | Sxth
  | Tbb
  | Tbh
  | Teq
  | Tst
  | Ubfx
  | Udf
  | Udiv
  | Umlal
  | Umull
  | Usat
  | Uxtab
  | Uxtah
  | Uxtb
  | Uxth
  | Wfe
  | Wfi
  | Yield
  | Ldrt
  | Ldrbt
  | Ldrht
  | Ldrsbt
  | Ldrsht
  | Strt
  | Strbt
  | Strht
  -- What A32 has and the Cortex-M3 does not: the A32 lifter
  -- ("Disasm.ISA.ARMv7A.Sem") gives its instructions this lifter's
  -- mnemonics, so that the two instruction sets share one meaning for each
  -- operation. (The DSP extension of Thumb-2 has most of them too.)
  | Rsc
  | Umaal
  | Ldmda
  | Ldmib
  | Stmda
  | Stmib
  | Smlabb | Smlabt | Smlatb | Smlatt | Smlawb | Smlawt | Smulwb | Smulwt
  | Smlalbb | Smlalbt | Smlaltb | Smlaltt | Smulbb | Smulbt | Smultb | Smultt
  | Smlad | Smladx | Smuad | Smuadx | Smlsd | Smlsdx | Smusd | Smusdx
  | Smlald | Smlaldx | Smlsld | Smlsldx | Smmla | Smmlar | Smmul | Smmulr | Smmls | Smmlsr
  | Qadd | Qsub | Qdadd | Qdsub
  | Pkhbt | Pkhtb
  | Usad8 | Usada8
  | Sxtb16 | Sxtab16 | Uxtb16 | Uxtab16
  | Par Halving Lanes   -- ^ SIMD on halves or bytes that leaves the GE flags: @qsub16@ is @Par Q Sub16@
  | It String     -- ^ IT with its then/else letters: @itte@ is @It "te"@
  | Cop String    -- ^ a coprocessor instruction (UNDEFINED on Cortex-M3), by name
  deriving (Eq, Show)

-- | How a SIMD instruction keeps each half or byte in range: saturating,
-- signed or unsigned, or halving. (The plain ones set the GE flags,
-- which are not modelled.)
data Halving = Q | UQ | SH | UH
  deriving (Eq, Show)

-- | What it does to the halves or bytes: add them, subtract them, or (on
-- halves) one of each with the other operand's halves exchanged.
data Lanes = Add16 | Asx | Sax | Sub16 | Add8 | Sub8
  deriving (Eq, Show)

-- | As the disassembly prints it.
mnText :: Mn -> String
mnText m = case m of
  It letters -> "it" ++ letters
  Cop name   -> name
  Par h l    -> map toLower (show h ++ show l)
  _          -> map toLower (show m)

-- | The byte form of a word load or store (16-bit immediate encodings).
byteForm :: Mn -> Maybe Mn
byteForm m = case m of
  Ldr -> Just Ldrb
  Str -> Just Strb
  _   -> Nothing

-- | The unprivileged form of a load or store (@ldrt@, @strbt@, ...).
unpriv :: Mn -> Maybe Mn
unpriv m = case m of
  Ldr -> Just Ldrt
  Ldrb -> Just Ldrbt
  Ldrh -> Just Ldrht
  Ldrsb -> Just Ldrsbt
  Ldrsh -> Just Ldrsht
  Str -> Just Strt
  Strb -> Just Strbt
  Strh -> Just Strht
  _ -> Nothing
