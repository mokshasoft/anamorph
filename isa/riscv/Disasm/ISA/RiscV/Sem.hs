-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The lifter of "Disasm.ISA.RiscV.Lift" as the decompiler uses it, and the
-- register file with the calling convention (the RISC-V psABI 1.0, with
-- floats in integer registers: ilp32 and lp64).
module Disasm.ISA.RiscV.Sem
  ( semantics
  , codeOf
  ) where

import qualified Anamorph.IR.Expr as U
import           Anamorph.Isa.Writes (together)
import           Data.Word (Word16)
import           Disasm.Core
  ( Instruction(insnAddr, insnOps, insnRaw)
  , Operand(Field)
  , Semantics
  , mkSemantics
  )
import           Disasm.Decompile.Bridge (regB, stmtB)
import           Disasm.IR
  ( Control(Accessors)
  , RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , views
  )
import           Disasm.IR.Typed (Reads(ReadsAny, ReadsRegs), Stmt(Todo), regFile)
import           Disasm.ISA.RiscV.Insn (Rx(X1, X10, X11), Xlen(X32, X64))
import           Disasm.ISA.RiscV.Lift (Lifted(Leads, Sets), controls, lift, nowhere, regOf, wordOf)
import           Disasm.ISA.RiscV.Table
  ( Decoded(dInsn)
  , csrName
  , decode
  , mnemonic
  , operands
  , render
  )
import           Numeric (showHex)

semantics :: Xlen -> Semantics
semantics x = mkSemantics (liftT x) (regModel x)

-- | The bits of an instruction as the plugin keeps them: the halfwords,
-- the high one first.
codeOf :: [Word16] -> Integer
codeOf = foldl (\acc h -> acc * 65536 + toInteger h) 0

liftT :: Xlen -> Instruction -> [Stmt]
liftT x insn = case decode x (codeOf (insnRaw insn)) of
  Left _ -> [Todo (unwords (".insn" : [ "0x" ++ showHex h "" | h <- insnRaw insn ])) ReadsAny]
  Right d
    -- (a debugger or an emulator does what a0 says with what a1 points to)
    | not (null [ () | Field "semihosting" _ <- insnOps insn ]) ->
        [Todo "semihosting" (ReadsRegs (map (regB . regOf x) [X10, X11]))]
    | otherwise ->
        let pc = toInteger (insnAddr insn)
        in case lift x (csrName x) (render (mnemonic d) (operands x pc d)) pc (dInsn d) of
             Sets ws  -> map stmtB (together (: []) temporary ws)
             Leads ss -> map stmtB ss
  where
    -- (no instruction here writes two things, so none is needed)
    temporary n w = U.MkReg ("tmp" ++ show n) w

regModel :: Xlen -> RegModel
regModel x = RegModel
  { rmViews        = views []
  , rmVirtual      = const False
  , rmModes        = []
  , rmModesAtCalls = []
  , rmArgRegs      = args
  , rmRareArgs     = []
  , rmPair         = case x of { X32 -> Just ("a0", "a1"); X64 -> Nothing }
  , rmFloatReg     = const False
  , rmCallerSave   = ["ra", "x0"] ++ [ 't' : show n | n <- [0 .. 6 :: Int] ] ++ args
  , rmRetRegs      = ["a0", "a1"]
  , rmRareRets     = []
  , rmArgOrder     = [map (: []) args]
  , rmRegs         = regFile (map regB (map (regOf x) [X1 ..] ++ nowhere x : [ U.MkReg n (wordOf x) | n <- control ]))
  , rmSP           = Just "sp"
  , rmStackDown    = True
  , rmLinkReg      = Just "ra"
  , rmCallPush     = 0
  , rmControl      = \r -> if r `elem` control then Just (Accessors ("__csrr_" ++ r ++ "()") ("__csrw_" ++ r)) else Nothing
  , rmDeclares     = declares x
  , rmDevice       = const Nothing
  , rmHandler      = Nothing
  , rmCodeBits     = 0
  , rmCodePtr      = const Nothing
  , rmMemSym       = \_ _ -> Nothing
  , rmPtrSym       = const Nothing
  , rmAddrBits     = case x of { X32 -> 32; X64 -> 64 }
  , rmIntBits      = 32
  , rmPointerArgs  = []
  }
  where
    args = [ 'a' : show n | n <- [0 .. 7 :: Int] ]
    control = map (csrName x) (controls x)

-- | The instructions C has no word for, and the control registers: those
-- that are used. (A control register by its number, which every assembler
-- takes.)
declares :: Xlen -> (String -> Bool) -> [String]
declares x used =
  [ "#define " ++ f ++ " __asm volatile (\"" ++ i ++ "\" ::: \"memory\")"
  | (n, f, i) <- [ ("__fence", "__fence(p, s)", "fence \" #p \", \" #s \"")
                 , ("__fence_tso", "__fence_tso()", "fence.tso")
                 , ("__fence_i", "__fence_i()", ".insn 4, 0x100f")
                 , ("__pause", "__pause()", ".insn 4, 0x100000f")
                 , ("__ebreak", "__ebreak()", "ebreak")
                 , ("__wfi", "__wfi()", "wfi")
                 , ("__sfence_vma", "__sfence_vma()", "sfence.vma")
                 , ("__csrs", "__csrs(r, v)", "csrsi \" #r \", \" #v \"")
                 , ("__csrc", "__csrc(r, v)", "csrci \" #r \", \" #v \"") ]
  , used n ]
  ++ [ "static inline " ++ word ++ " __csrr_" ++ r ++ "(void) { " ++ word ++ " v; __asm volatile (\"csrr %0, " ++ n ++ "\" : \"=r\" (v)); return v; }"
     | (r, n) <- control, used ("__csrr_" ++ r) ]
  ++ [ "static inline void __csrw_" ++ r ++ "(" ++ word ++ " v) { __asm volatile (\"csrw " ++ n ++ ", %0\" :: \"r\" (v) : \"memory\"); }"
     | (r, n) <- control, used ("__csrw_" ++ r) ]
  where
    word = case x of { X32 -> "uint32_t"; X64 -> "uint64_t" }
    control = [ (csrName x c, "0x" ++ showHex c "") | c <- controls x ]
