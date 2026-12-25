-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
-- | From overlapping registers to variables.
--
-- On the machine a register and its named parts ('Disasm.IR.rmViews': C28x
-- ACC is AH:AL) are one piece of storage: writing ACC changes AL. In C each
-- name is a variable of its own. 'separate' is the one place that crosses
-- from the first reading to the second. Before it, every pass asks the
-- register model what overlaps; after it nothing does, and the passes run
-- with 'Disasm.IR.flatModel'.
--
-- For every part, at every point, it knows which variable holds the
-- current bits: the part's own, the whole's, or both. Then
--
--  * a read of a part held by the whole becomes a narrowing of the whole:
--    @ACC = x; y = AL@ gives @y = (uint16_t)ACC@;
--  * before a read of the whole, parts newer than it are merged into it:
--    @AL = x; f(ACC)@ gives @ACC = (uint32_t)AH << 16 | AL; f(ACC)@;
--  * where paths meet that hold the bits in different variables, the
--    predecessors copy them into one.
--
-- So code that only uses ACC, or only AL, reads exactly as before.
module Disasm.Decompile.Storage
  ( separate
  , separateSigs
  , sepCfgA
  ) where

import qualified Anamorph.Flow.Sep as SP
import qualified Anamorph.IR.Expr as UE
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.Bridge (blocksFrom, blockU, convB, regU)
import           Disasm.Decompile.CFG (TBlock)
import           Disasm.IR (RegModel(rmRegs, rmViews), callClobbers, rmParts, viewRows)
import           Disasm.IR.Typed (SomeReg(SomeReg))
import           Disasm.IR.Typed.Simplify (machine)

-- | Rewrite a function so that no read depends on a write to an
-- overlapping register. The parameters (by name: those variables hold a
-- value at entry) are given. The rewriting is Anamorph.Flow.Sep, extracted
-- from the Agda where it is proved (formal/Anamorph/Flow/Sep/). At a block's
-- end each successor gets the bits where it expects them; no liveness is
-- asked, so the live sets are not used.
separate :: RegModel -> [String] -> M.Map Word64 (S.Set String) -> Word64 -> [TBlock] -> [TBlock]
separate rm params _live entry bs = blocksFrom bs (SP.separate (sepCfgA rm [] params entry) (map blockU bs))

-- | 'separate' with the signatures of the functions called (what a call
-- gives a callee the annotation does not).
separateSigs :: RegModel -> [(Integer, [UE.Reg])] -> [String] -> Word64 -> [TBlock] -> [TBlock]
separateSigs rm sigs params entry bs = blocksFrom bs (SP.separate (sepCfgA rm sigs params entry) (map blockU bs))

-- | Separation's configuration, as the compiled code takes it.
sepCfgA :: RegModel -> [(Integer, [UE.Reg])] -> [String] -> Word64 -> SP.SepCfg
sepCfgA rm sigs params entry = SP.MkSepCfg
  { SP.scRows     = [ r | (r, _) <- viewRows (rmViews rm) ]
  , SP.scParts    = rmParts rm
  , SP.scRegAt    = \n -> fmap (\(SomeReg r) -> regU r) (M.lookup n (rmRegs rm))
  , SP.scClobbers = callClobbers rm . convB
  , SP.scParams   = params
  , SP.scEntry    = toInteger entry
  , SP.scMachine  = machine
  , SP.scSigs     = sigs
  }
