-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | A32 semantics for the decompiler (ARMv7-A, the ARM instruction set).
--
-- There is one lifter for ARM: Thumb-2's ("Disasm.ISA.Thumb2.Sem"). An
-- A32 instruction is given its mnemonic and operands ('translate'), so
-- that an operation means one thing in both instruction sets; what A32
-- has and the Cortex-M3 does not was added there, not here. What stays
-- here is what is A32's own:
--
-- * Every instruction has a condition. It is applied as an IT's is
--   ('Disasm.ISA.Thumb2.Sem.predicate'); a conditional branch is one.
-- * The pc reads the address + 8, and a code pointer's bit 0 is kept: it
--   says the code is Thumb (BX, BLX and a load of the pc go to either
--   instruction set, so the instruction set is part of the target). BLX to
--   a label always goes to Thumb: to its address + 1.
-- * Operands the core's 'C.Operand' has no word for: a register shifted by
--   a register, and an index subtracted or shifted other than left. Their
--   value is computed first, into the registers "shift" and "index", and
--   the instruction then uses that register (as Thumb-2 does with "rrx").
--   The carry such a shift, or a rotated constant, leaves for a logical
--   instruction that sets the flags is set first too.
-- * A write to the pc by a data-processing instruction: @mov pc, rm@ is a
--   BX (ARMv7), the others are not lifted.
--
-- Checked against the CPU by isa/armv7a/test/CpuA32.hs, under qemu-arm.
module Disasm.ISA.ARMv7A.Sem
  ( semantics
  , liftInsn
  , liftT
  , regModel
  ) where

import           Data.Bits ((.|.), rotateR, shiftL)
import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, listToMaybe)
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( Instruction(insnAddr, insnMnemonic, insnOps, insnRaw)
  , MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Semantics
  , mkSemantics
  , semLift
  )
import qualified Disasm.Core as C
import           Disasm.IR
  ( RegModel
        ( rmCallerSave, rmCodeBits, rmCodePtr, rmControl, rmDeclares, rmDevice, rmMemSym, rmPtrSym,
          rmRegs )
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Sub)
  , Expr(Bin, RegE, Shift, Trunc)
  , Reads(ReadsAny, ReadsRegs)
  , Reg
  , ShOp(Shr)
  , SomeReg(SomeReg)
  , Stmt(Ret, Set, Switch, Todo)
  , W(W1, W32)
  , cnst
  , reg
  , regFile
  )
import           Disasm.ISA.ARMv7A.Decode
  ( D(dCond, dMn, dOps, dS)
  , Mode(Off, Post, Pre)
  , Op(ImmD, ImmH, List, MemI, MemR, ModImm, R, RBang, ShImm, ShReg, Target, Txt)
  , Shift(SAsr, SLsl, SLsr, SRrx)
  , decode
  , render
  , shiftName
  , writesPc
  )
import qualified Disasm.ISA.ARMv7A.Mn as A
import qualified Disasm.ISA.Thumb2.Decode as T
import qualified Disasm.ISA.Thumb2.Mn as Mn
import           Disasm.ISA.Thumb2.Sem
  ( At(At)
  , ccCS
  , cmsis
  , flagRegs
  , lift
  , predicate
  , rrx
  , shiftByImm
  , shiftByReg
  )
import qualified Disasm.ISA.Thumb2.Sem as Thumb2

semantics :: Semantics
semantics = mkSemantics liftT regModel

-- | The legacy (64-bit-pattern) lifter.
liftInsn :: Instruction -> [L.Stmt]
liftInsn = map lowerStmt . semLift semantics

-- | Thumb-2's register model (AAPCS), without the Cortex-M3's system
-- registers and the STM32's devices, with the two registers of operands
-- (see the header). Code pointers are even, unless they lead to Thumb.
regModel :: RegModel
regModel = Thumb2.regModel
  { rmRegs       = M.union (regFile [SomeReg shiftReg, SomeReg indexReg]) (rmRegs Thumb2.regModel)
  , rmCallerSave = rmCallerSave Thumb2.regModel ++ ["shift", "index"]
  , rmControl    = const Nothing
  , rmDeclares   = const cmsis
  , rmDevice     = const Nothing
  , rmMemSym     = \_ _ -> Nothing
  , rmPtrSym     = const Nothing
  , rmCodePtr    = const Nothing
  , rmCodeBits   = 0
  }

type E = Expr 'W32

shiftReg, indexReg :: Reg 'W32
shiftReg = reg "shift"
indexReg = reg "index"

k32 :: Integer -> E
k32 = cnst

liftT :: Instruction -> [Stmt]
liftT insn = case insnRaw insn of
  [hi, lo] | Right d <- decode a (fromIntegral hi `shiftL` 16 .|. fromIntegral lo) -> liftD a lit cases index d
  _ -> [Todo (insnMnemonic insn) ReadsAny]
  where
    a = insnAddr insn
    lit = listToMaybe [ v | C.Field "literal" v <- insnOps insn ]
    cases = [ fromInteger t | C.Field "case" t <- insnOps insn ]
    index = [ fromInteger i | C.Field "index" i <- insnOps insn ]

-- | An instruction at an address, with the value a load from near the pc
-- loads, and the cases and index of a jump by a table.
liftD :: Word64 -> Maybe Integer -> [Word64] -> [Int] -> D -> [Stmt]
liftD a lit cases index d
  | dCond d < 14, dMn d /= A.B = predicate (dCond d) (a + 4) body
  | otherwise = body
  where
    body = case translate (a + 8) d of
      -- (jumps by a table, "Disasm.ISA.ARMv7A": switchTable)
      _ | A.Add <- dMn d, [R 15, R 15, ShImm x SLsl 2] <- dOps d, not (null cases) -> [Switch (regE x) cases]
        | A.Mov <- dMn d, [R 15, R _] <- dOps d, [i] <- index, not (null cases) -> [Switch (regE i) cases]
      Just (pre, t) -> pre ++ lift (At (a + 8) False) lit cases t True
      Nothing       -> Todo (render d) (opReads d) : [Ret | writesPc d]

regE :: Int -> E
regE n = RegE (reg (T.regName n))

-- | What an unlifted instruction may read: its registers and the flags.
opReads :: D -> Reads
opReads d = ReadsRegs (map (SomeReg . (reg :: String -> Reg 'W32) . T.regName) (nub (concatMap regs (dOps d))) ++ map SomeReg flagRegs)
  where regs o = case o of
          R n -> [n]
          RBang n -> [n]
          ShImm r _ _ -> [r]
          ShReg r _ s -> [r, s]
          MemI b _ _ _ _ -> [b]
          MemR b _ i _ _ _ -> [b, i]
          List rs _ -> rs
          _ -> []

-- | The instruction as Thumb-2's lifter has it, after what computes its
-- operands; given what the pc reads. Nothing: not lifted.
translate :: Word64 -> D -> Maybe ([Stmt], T.D)
translate pcv d = case (dMn d, dOps d) of
  -- (a register shifted by a register is never a jump's operand here)
  (A.Mov, [R 15, R m]) | not (dS d) -> plain Mn.Bx [reg' m]
  (mn, R 15 : _) | mn `elem` dataProc -> Nothing
  (mn, ops) | mn `elem` [A.Dsb, A.Dmb, A.Isb], all isTxt ops -> plain (thumbMn mn) []
  (A.Parallel p l, [R rd, R rn, R rm]) | Just h <- lookup p halvings, Just l' <- lookup l lanes ->
      plain (Mn.Par h l') [reg' rd, reg' rn, reg' rm]
  (mn, _) | mn `elem` [A.Pld, A.Pldw, A.Pli, A.Clrex] -> plain Mn.Nop []
  (mn, R rd : ImmH n : sh) | mn `elem` [A.Ssat, A.Usat] -> do
      sh' <- case sh of
        [R m] -> Just [reg' m]
        [ShImm m k s] | k `elem` [SLsl, SAsr] -> Just [reg' m, C.Raw (shiftName k ++ " #" ++ show s)]
        _ -> Nothing
      mn' <- mnOf mn
      plain mn' (reg' rd : C.Imm n : sh')
  (mn, ops) -> do
      mn' <- mnOf mn
      (pres, ops') <- unzip <$> mapM operand ops
      let carry = [ Set ccCS c | logicalS, Just c <- map carryOut ops ]
      pure (concat pres ++ carry, mk mn' ops')
  where
    plain mn ops = Just ([], mk mn ops)
    mk mn ops = T.D { T.dMn = mn, T.dFlags = if dS d then T.S else T.NoS, T.dWide = False
                    , T.dCond = if dMn d == A.B && dCond d < 14 then Just (dCond d) else Nothing
                    , T.dOps = ops, T.dLen = 4, T.dNote = Nothing }
    isTxt o = case o of { Txt _ -> True; _ -> False }
    thumbMn mn = fromMaybe Mn.Nop (mnOf mn)
    logicalS = dMn d `elem` [A.Tst, A.Teq] || (dS d && dMn d `elem` [A.And, A.Eor, A.Orr, A.Bic, A.Mov, A.Mvn])
    -- the carry an operand leaves that Thumb-2's lifter cannot see in it
    carryOut o = case o of
      ShReg m k s -> Just (snd (shiftByReg (shiftMn k) (value m) (value s)))
      ModImm _ b rot | rot /= 0 -> Just (Trunc (Shift Shr (k32 (toInteger (rotated b rot))) (k32 31)) :: Expr 'W1)
      _ -> Nothing
    value n = if n == 15 then k32 (toInteger pcv) else RegE (reg (T.regName n))
    operand o = case o of
      R n -> Just ([], reg' n)
      RBang n -> Just ([], C.Reg (T.regName n ++ "!"))
      ImmH n -> Just ([], C.Imm n)
      ImmD n -> Just ([], C.Imm n)
      ModImm _ b rot -> Just ([], C.Imm (toInteger (rotated b rot)))
      Target t -> Just ([], C.Addr t)
      ShImm r k n -> Just ([], C.Shifted (T.regName r) (shiftName k) (toInteger n))
      ShReg m k s -> Just ([Set shiftReg (fst (shiftByReg (shiftMn k) (value m) (value s)))], C.Reg "shift")
      MemI b neg n m _ -> Just ([], C.Mem (T.regName b) (if n == 0 && not neg then NoOff else ImmOff neg n) (mode m))
      MemR b False i SLsl n m -> Just ([], C.Mem (T.regName b) (RegOff (T.regName i) (toInteger n)) (mode m))
      MemR b neg i k n m ->
        let x = case k of
                  SRrx -> rrx (value i)
                  _    -> shiftByImm (shiftName k) (value i) (toInteger n)
        in Just ([Set indexReg (if neg then Bin Sub (k32 0) x else x)], C.Mem (T.regName b) (RegOff "index" 0) (mode m))
      List rs False -> Just ([], C.RegList (map T.regName rs))
      _ -> Nothing
    mode m = case m of { Off -> Offset; Pre -> PreIndex; Post -> PostIndex }
    reg' = C.Reg . T.regName
    shiftMn k = case k of { SLsl -> Mn.Lsl; SLsr -> Mn.Lsr; SAsr -> Mn.Asr; _ -> Mn.Ror }

rotated :: Int -> Int -> Word32
rotated b rot = fromIntegral b `rotateR` rot

-- | The SIMD instructions on halves and bytes that leave the GE flags.
halvings :: [(A.PPre, Mn.Halving)]
halvings = [(A.PQ, Mn.Q), (A.PUQ, Mn.UQ), (A.PSH, Mn.SH), (A.PUH, Mn.UH)]

lanes :: [(A.POp, Mn.Lanes)]
lanes = [ (A.Add16, Mn.Add16), (A.Asx, Mn.Asx), (A.Sax, Mn.Sax), (A.Sub16, Mn.Sub16)
        , (A.Add8, Mn.Add8), (A.Sub8, Mn.Sub8) ]

-- | The data-processing instructions: one that writes the pc is a jump.
dataProc :: [A.Mn]
dataProc = [ A.And, A.Eor, A.Sub, A.Rsb, A.Add, A.Adc, A.Sbc, A.Rsc, A.Orr, A.Mov, A.Bic, A.Mvn
           , A.Lsl, A.Lsr, A.Asr, A.Ror, A.Rrx ]

-- | Thumb-2's mnemonic for an A32 one, where the operation is the same.
mnOf :: A.Mn -> Maybe Mn.Mn
mnOf m = lookup m
  [ (A.And, Mn.And), (A.Eor, Mn.Eor), (A.Sub, Mn.Sub), (A.Rsb, Mn.Rsb), (A.Add, Mn.Add), (A.Adc, Mn.Adc)
  , (A.Sbc, Mn.Sbc), (A.Rsc, Mn.Rsc), (A.Tst, Mn.Tst), (A.Teq, Mn.Teq), (A.Cmp, Mn.Cmp), (A.Cmn, Mn.Cmn)
  , (A.Orr, Mn.Orr), (A.Mov, Mn.Mov), (A.Bic, Mn.Bic), (A.Mvn, Mn.Mvn)
  , (A.Lsl, Mn.Lsl), (A.Lsr, Mn.Lsr), (A.Asr, Mn.Asr), (A.Ror, Mn.Ror), (A.Rrx, Mn.Rrx)
  , (A.Movw, Mn.Movw), (A.Movt, Mn.Movt)
  , (A.Mul, Mn.Mul), (A.Mla, Mn.Mla), (A.Mls, Mn.Mls), (A.Umaal, Mn.Umaal), (A.Umull, Mn.Umull)
  , (A.Umlal, Mn.Umlal), (A.Smull, Mn.Smull), (A.Smlal, Mn.Smlal)
  , (A.Smlabb, Mn.Smlabb), (A.Smlabt, Mn.Smlabt), (A.Smlatb, Mn.Smlatb), (A.Smlatt, Mn.Smlatt)
  , (A.Smlawb, Mn.Smlawb), (A.Smlawt, Mn.Smlawt), (A.Smulwb, Mn.Smulwb), (A.Smulwt, Mn.Smulwt)
  , (A.Smlalbb, Mn.Smlalbb), (A.Smlalbt, Mn.Smlalbt), (A.Smlaltb, Mn.Smlaltb), (A.Smlaltt, Mn.Smlaltt)
  , (A.Smulbb, Mn.Smulbb), (A.Smulbt, Mn.Smulbt), (A.Smultb, Mn.Smultb), (A.Smultt, Mn.Smultt)
  , (A.Smlad, Mn.Smlad), (A.Smladx, Mn.Smladx), (A.Smuad, Mn.Smuad), (A.Smuadx, Mn.Smuadx)
  , (A.Smlsd, Mn.Smlsd), (A.Smlsdx, Mn.Smlsdx), (A.Smusd, Mn.Smusd), (A.Smusdx, Mn.Smusdx)
  , (A.Smlald, Mn.Smlald), (A.Smlaldx, Mn.Smlaldx), (A.Smlsld, Mn.Smlsld), (A.Smlsldx, Mn.Smlsldx)
  , (A.Smmla, Mn.Smmla), (A.Smmlar, Mn.Smmlar), (A.Smmul, Mn.Smmul), (A.Smmulr, Mn.Smmulr)
  , (A.Smmls, Mn.Smmls), (A.Smmlsr, Mn.Smmlsr)
  , (A.Sdiv, Mn.Sdiv), (A.Udiv, Mn.Udiv), (A.Usad8, Mn.Usad8), (A.Usada8, Mn.Usada8)
  , (A.Qadd, Mn.Qadd), (A.Qsub, Mn.Qsub), (A.Qdadd, Mn.Qdadd), (A.Qdsub, Mn.Qdsub)
  , (A.Pkhbt, Mn.Pkhbt), (A.Pkhtb, Mn.Pkhtb), (A.Ssat, Mn.Ssat), (A.Usat, Mn.Usat)
  , (A.Sxtab16, Mn.Sxtab16), (A.Sxtb16, Mn.Sxtb16), (A.Sxtab, Mn.Sxtab), (A.Sxtb, Mn.Sxtb)
  , (A.Sxtah, Mn.Sxtah), (A.Sxth, Mn.Sxth), (A.Uxtab16, Mn.Uxtab16), (A.Uxtb16, Mn.Uxtb16)
  , (A.Uxtab, Mn.Uxtab), (A.Uxtb, Mn.Uxtb), (A.Uxtah, Mn.Uxtah), (A.Uxth, Mn.Uxth)
  , (A.Rev, Mn.Rev), (A.Rev16, Mn.Rev16), (A.Revsh, Mn.Revsh), (A.Rbit, Mn.Rbit), (A.Clz, Mn.Clz)
  , (A.Sbfx, Mn.Sbfx), (A.Ubfx, Mn.Ubfx), (A.Bfc, Mn.Bfc), (A.Bfi, Mn.Bfi)
  , (A.Nop, Mn.Nop), (A.Yield, Mn.Yield), (A.Wfe, Mn.Wfe), (A.Wfi, Mn.Wfi), (A.Sev, Mn.Sev)
  , (A.Bkpt, Mn.Bkpt), (A.Svc, Mn.Svc), (A.Dsb, Mn.Dsb), (A.Dmb, Mn.Dmb), (A.Isb, Mn.Isb)
  , (A.B, Mn.B), (A.Bl, Mn.Bl), (A.Blx, Mn.Blx), (A.Bx, Mn.Bx)
  , (A.Ldr, Mn.Ldr), (A.Ldrb, Mn.Ldrb), (A.Ldrh, Mn.Ldrh), (A.Ldrsb, Mn.Ldrsb), (A.Ldrsh, Mn.Ldrsh)
  , (A.Ldrd, Mn.Ldrd), (A.Str, Mn.Str), (A.Strb, Mn.Strb), (A.Strh, Mn.Strh), (A.Strd, Mn.Strd)
  , (A.Ldrt, Mn.Ldrt), (A.Ldrbt, Mn.Ldrbt), (A.Ldrht, Mn.Ldrht), (A.Ldrsbt, Mn.Ldrsbt)
  , (A.Ldrsht, Mn.Ldrsht), (A.Strt, Mn.Strt), (A.Strbt, Mn.Strbt), (A.Strht, Mn.Strht)
  , (A.Ldm, Mn.Ldm), (A.Ldmda, Mn.Ldmda), (A.Ldmdb, Mn.Ldmdb), (A.Ldmib, Mn.Ldmib)
  , (A.Stm, Mn.Stm), (A.Stmda, Mn.Stmda), (A.Stmdb, Mn.Stmdb), (A.Stmib, Mn.Stmib)
  , (A.Push, Mn.Push), (A.Pop, Mn.Pop) ]
