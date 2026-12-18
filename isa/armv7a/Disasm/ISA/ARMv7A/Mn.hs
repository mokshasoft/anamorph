-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A32 mnemonics (ARMv7-A, no VFP or Advanced SIMD). The decoder produces
-- them and a lifter will match them, so a case for a mnemonic the decoder
-- never produces cannot be mistyped into one that never matches.
--
-- The base name only: the @s@ suffix and the condition are the decoder's
-- 'Disasm.ISA.ARMv7A.Decode.D' fields.
module Disasm.ISA.ARMv7A.Mn
  ( Mn(..)
  , PPre(..)
  , POp(..)
  , mnText
  ) where

import           Data.Char (toLower)

data Mn
  -- data processing
  = And | Eor | Sub | Rsb | Add | Adc | Sbc | Rsc
  | Tst | Teq | Cmp | Cmn | Orr | Mov | Bic | Mvn
  | Lsl | Lsr | Asr | Ror | Rrx | Movw | Movt
  -- multiplies
  | Mul | Mla | Mls | Umaal | Umull | Umlal | Smull | Smlal
  | Smlabb | Smlabt | Smlatb | Smlatt | Smlawb | Smlawt | Smulwb | Smulwt
  | Smlalbb | Smlalbt | Smlaltb | Smlaltt | Smulbb | Smulbt | Smultb | Smultt
  | Smlad | Smladx | Smuad | Smuadx | Smlsd | Smlsdx | Smusd | Smusdx
  | Smlald | Smlaldx | Smlsld | Smlsldx | Smmla | Smmlar | Smmul | Smmulr | Smmls | Smmlsr
  | Sdiv | Udiv | Usad8 | Usada8
  -- saturation, packing, extension, bit fields
  | Qadd | Qsub | Qdadd | Qdsub
  | Parallel PPre POp     -- ^ SIMD on halves and bytes: @uqadd8@ is @Parallel PUQ Add8@
  | Pkhbt | Pkhtb | Sel | Ssat | Ssat16 | Usat | Usat16
  | Sxtab16 | Sxtb16 | Sxtab | Sxtb | Sxtah | Sxth
  | Uxtab16 | Uxtb16 | Uxtab | Uxtb | Uxtah | Uxth
  | Rev | Rev16 | Revsh | Rbit | Clz
  | Sbfx | Ubfx | Bfc | Bfi
  -- status registers, control, hints
  | Mrs | Msr | Cps | Cpsie | Cpsid | Setend
  | Nop | Yield | Wfe | Wfi | Sev | Dbg
  | Bkpt | Svc | Hvc | Smc | Eret | Udf
  | Clrex | Dsb | Dmb | Isb | Pld | Pldw | Pli
  | Srsda | Srsia | Srsdb | Srsib | Rfeda | Rfeia | Rfedb | Rfeib
  -- branches
  | B | Bl | Blx | Bx | Bxj
  -- loads and stores
  | Ldr | Ldrb | Ldrh | Ldrsb | Ldrsh | Ldrd
  | Str | Strb | Strh | Strd
  | Ldrt | Ldrbt | Ldrht | Ldrsbt | Ldrsht | Strt | Strbt | Strht
  | Ldrex | Ldrexb | Ldrexh | Ldrexd | Strex | Strexb | Strexh | Strexd
  | Swp | Swpb
  | Ldm | Ldmda | Ldmdb | Ldmib | Stm | Stmda | Stmdb | Stmib | Push | Pop
  -- coprocessors
  | Cdp | Cdp2 | Mcr | Mcr2 | Mrc | Mrc2 | Mcrr | Mcrr2 | Mrrc | Mrrc2
  | Ldc | Ldcl | Ldc2 | Ldc2l | Stc | Stcl | Stc2 | Stc2l
  deriving (Eq, Show)

-- | The kind of a parallel addition or subtraction: signed, saturating,
-- halving, and the same unsigned.
data PPre = PS | PQ | PSH | PU | PUQ | PUH
  deriving (Eq, Show)

-- | What a parallel addition or subtraction does to the halves or bytes.
data POp = Add16 | Asx | Sax | Sub16 | Add8 | Sub8
  deriving (Eq, Show)

-- | As the disassembly prints it.
mnText :: Mn -> String
mnText m = case m of
  Parallel p o -> map toLower (drop 1 (show p) ++ show o)
  _            -> map toLower (show m)
