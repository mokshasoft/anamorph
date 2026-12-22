-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Copy and constant propagation, on the typed IR: compiled from Agda
-- (formal/Anamorph/Flow/Prop.agda, plan 0.16, section 3), where what it
-- does is written and proved. This gives it the register model and turns
-- the blocks over.
module Disasm.Decompile.Propagate
  ( Env
  , modeDataflow
  , selectRegisters
  , propagateAll
  , exprSize
  ) where

import qualified Anamorph.Flow.Prop as P
import qualified Data.Map.Strict as M
import           Data.Word (Word64)
import           Disasm.Decompile.Bridge (blocksFrom, blockU, convB, regU)
import           Disasm.Decompile.CFG (TBlock)
import           Disasm.IR
  ( RegModel(rmModes, rmModesAtCalls, rmRegs, rmVirtual)
  , callClobbers
  , rmIO
  , rmOverlaps
  , rmParts
  , rmSplit
  )
import           Disasm.IR.Typed (Expr, SomeReg(SomeReg))
import           Disasm.IR.Typed.Simplify (machine, toU)

-- | Bindings by register name.
type Env = P.Env

-- | The register model, as the propagation compiled from Agda takes it.
-- Each field is the function of the same name here.
propCfg :: RegModel -> P.PropCfg
propCfg rm = P.MkPropCfg
  { P.pcIO           = rmIO rm
  , P.pcVirtual      = rmVirtual rm
  , P.pcModes        = rmModes rm
  , P.pcModesAtCalls = rmModesAtCalls rm
  , P.pcOverlaps     = rmOverlaps rm
  , P.pcParts        = rmParts rm
  , P.pcSplit        = rmSplit rm
  , P.pcClobbers     = callClobbers rm . convB
  , P.pcRegAt        = \n -> fmap (\(SomeReg r) -> regU r) (M.lookup n (rmRegs rm))
  , P.pcMachine      = machine
  }

-- | Propagate every block, in address order (Prop.agda's propagateModes:
-- where the checks refuse, again with the modes real registers).
propagateAll :: RegModel -> Word64 -> M.Map Integer Env -> [TBlock] -> [TBlock]
propagateAll rm entry seeds bs = blocksFrom bs (P.propagateModes (propCfg rm) (toInteger entry) seeds (map blockU bs))

-- | The constant each mode register holds on entry to every block, where
-- all predecessors agree.
modeDataflow :: RegModel -> Word64 -> [TBlock] -> M.Map Integer Env
modeDataflow rm entry bs = P.modeDataflow (propCfg rm) (toInteger entry) (map blockU bs)

-- | The mode's value put in where it says which register is meant.
selectRegisters :: RegModel -> Word64 -> [TBlock] -> [TBlock]
selectRegisters rm entry bs
  | not (any (P.selects cfg) (concatMap P.blockExprs ubs)) = bs   -- (as the Agda: unchanged)
  | otherwise = blocksFrom bs (P.selectChecked cfg (toInteger entry) ubs)
  where cfg = propCfg rm
        ubs = map blockU bs

-- | Number of nodes, counted up to a bound; widenings and narrowings are free.
exprSize :: Int -> Expr w -> Int
exprSize lim e = fromInteger (P.exprSize (toInteger lim) (toU e))
