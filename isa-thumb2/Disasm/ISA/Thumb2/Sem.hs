-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs #-}
-- | ARMv7-M Thumb-2 semantics for the decompiler: lift a decoded
-- instruction into the width-typed IR ("Disasm.IR.Typed"), plus the
-- register model (AAPCS calling convention). This is the whole ARM side of
-- decompilation; the decompiler itself is CPU-agnostic.
--
-- The instruction is re-decoded from its raw halfwords to get structure
-- (base mnemonic, S bit, operands); the IT condition is read back from
-- the mnemonic suffix the plugin printed.
--
-- Every core register is 32 bits. Flags are virtual registers, as in the
-- C28x plugin:
--   cmp.k (1 bit) = 1 after CMP/CMN (cmp.lhs ? cmp.rhs reads as a relation),
--   cmp.k = 0 after a flag-setting result (cmp.lhs = result, cmp.rhs = 0,
--           cmp.c (1 bit) = carry when it is known).
-- Conditions that need a flag we do not model (V after ADDS, ...) stay a
-- visible @flags(..)@ hole rather than a guess.
--
-- IT-predicated instructions: register writes become @r = c ? new : r@
-- (exact); anything else predicated (stores, loads, calls) stays a TODO
-- that prints the condition and instruction.
module Disasm.ISA.Thumb2.Sem
  ( semantics
  , liftInsn
  , liftT
  , regModel
  ) where

import           Data.Bits ((.&.), xor)
import           Data.List (isPrefixOf, nub, stripPrefix)
import           Data.Word (Word64)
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
        ( RegModel, rmAddrBits, rmArgRegs, rmArgsPositional, rmCallerSave, rmCallPush, rmCodePtr,
          rmIO, rmLinkReg, rmMemSym, rmModes, rmOverlaps, rmParts, rmPtrSym, rmRegs, rmRetRegs,
          rmSP, rmSplit, rmStackDown, rmVirtual )
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, SDiv, Sub, UDiv, Xor)
  , Expr(Bin, MemE, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , RelOp(Eq, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , UnOp(Neg)
  , W(W1, W16, W32, W64, W8)
  , cnst
  , hasMem
  , reg
  , regFile
  , std
  )
import           Disasm.ISA.Thumb2.Decode
  ( D(dCond, dFlags, dMn, dOps)
  , Flags(NoS, S, S16)
  , condName
  , decode
  )
import qualified Disasm.ISA.Thumb2.Decode as Decode
import qualified Disasm.ISA.Thumb2.Mn as Mn
import qualified Disasm.ISA.Thumb2.STM32F1 as Chip

semantics :: Semantics
semantics = mkSemantics liftT regModel

-- | AAPCS: arguments in r0-r3, result in r0(/r1); r4-r11 and sp are
-- callee-saved; r0-r3, ip (r12), lr and the flags are not.
regModel :: RegModel
regModel = RegModel
  { rmOverlaps   = \r -> [r]
  , rmParts      = \r -> [r]
  , rmSplit      = const []
  , rmVirtual    = \r -> "cmp." `isPrefixOf` r
  , rmModes      = []
  , rmArgRegs    = ["r0", "r1", "r2", "r3"]
  , rmCallerSave = ["r0", "r1", "r2", "r3", "ip", "lr", "cmp.k", "cmp.lhs", "cmp.rhs", "cmp.c"]
  , rmRetRegs    = ["r0", "r1"]
  , rmArgsPositional = True
  , rmRegs       = regFile (map someReg (map Decode.regName [0 .. 15]
                            ++ ["primask", "faultmask", "basepri", "basepri_max", "control", "msp", "psp"
                               , "cmp.k", "cmp.c", "cmp.lhs", "cmp.rhs"]))
  , rmSP         = Just "sp"
  , rmStackDown  = True
  , rmLinkReg    = Just "lr"
  , rmCallPush   = 0
  , rmIO         = (`elem` ["primask", "faultmask", "basepri", "basepri_max", "control", "msp", "psp"])
  , rmCodePtr    = \v -> if odd v && v >= 0x08000000 && v < 0x08080000 then Just (fromInteger (v - 1)) else Nothing
  , rmMemSym     = Chip.memSym
  , rmPtrSym     = Chip.ptrSym
  , rmAddrBits   = 32
  }

-- | The legacy (64-bit-pattern) lifter the decompiler uses today.
liftInsn :: Instruction -> [L.Stmt]
liftInsn = map lowerStmt . semLift semantics

liftT :: Instruction -> [Stmt]
liftT insn = case insnRaw insn of
  (hw1 : rest) -> case decode (insnAddr insn) hw1 (case rest of { (w:_) -> Just w; [] -> Nothing }) of
    Nothing -> [Todo (text insn) (opReads (insnOps insn))]
    Just d  ->
      let cond = itCond d (insnMnemonic insn)
          ss   = lift (insnAddr insn) lit cases d (cond == Nothing)
      in case cond of
           Nothing -> ss
           Just c  -> predicate c (text insn) (opReads (insnOps insn)) ss
  [] -> [Todo (text insn) ReadsAny]
  where
    lit = case [v | C.Field "literal" v <- insnOps insn] of { (v:_) -> Just v; [] -> Nothing }
    cases = [fromInteger v | C.Field "case" v <- insnOps insn]

-- ---------------------------------------------------------------------------
-- registers

type R = Reg 'W32
type E = Expr 'W32
type B = Expr 'W1

-- | A core or system register, by the name the decoder prints.
r32 :: String -> R
r32 = reg

cmpK, cmpC :: Reg 'W1
cmpK = reg "cmp.k"
cmpC = reg "cmp.c"

cmpL, cmpR, sp :: R
cmpL = r32 "cmp.lhs"
cmpR = r32 "cmp.rhs"
sp = r32 "sp"

-- | A register named in an operand, at its width.
someReg :: String -> SomeReg
someReg n
  | n == "cmp.k" = SomeReg cmpK
  | n == "cmp.c" = SomeReg cmpC
  | otherwise    = SomeReg (r32 n)

k32 :: Integer -> E
k32 = cnst

-- | What an unlifted instruction may read: its register operands (and
-- the flags, which a predicated or flag-reading one may use).
opReads :: [C.Operand] -> Reads
opReads ops = ReadsRegs (map someReg (nub (concatMap regs ops ++ ["cmp.k", "cmp.lhs", "cmp.rhs", "cmp.c"])))
  where regs o = case o of
          C.Reg r           -> [r]
          C.Shifted r _ _   -> [r]
          C.RegList rs      -> rs
          C.Mem b off _     -> b : [ x | RegOff x _ <- [off] ]
          _                 -> []

text :: Instruction -> String
text insn = insnMnemonic insn ++ " " ++ unwords (map show' (insnOps insn))
  where show' o = case o of
          C.Reg r -> r; C.Imm n -> "#" ++ show n; _ -> "..."

-- | The IT condition of an instruction, from the printed mnemonic
-- (base ++ "s"? ++ cond ++ ".w"?). Conditional branches carry their own
-- condition and are not predicated.
itCond :: D -> String -> Maybe Int
itCond d mn
  | dCond d /= Nothing = Nothing
  | otherwise = do
      rest <- stripPrefix (Mn.mnText (dMn d)) mn
      let rest1 = if dFlags d == S then drop 1 rest else rest
          c     = take 2 rest1
      lookup c [(condName i, i) | i <- [0 .. 13]]

-- | Guard an instruction's effect with an IT condition.
predicate :: Int -> String -> Reads -> [Stmt] -> [Stmt]
predicate c txt reads ss
  | all pureSet ss = [Set r (Sel (condition c) e (RegE r)) | Set r e <- ss]
  | otherwise      = [Todo ("if (" ++ condName c ++ ") " ++ txt) reads]
                     ++ [Set sp (Unk "sp?") | any setsSp ss]   -- frame unknown from here
  where
    setsSp (Set r _) = regName r == "sp"
    setsSp _         = False
    pureSet (Set r e) = not ("cmp." `isPrefixOf` regName r) && not (hasMem e)
    pureSet _         = False

-- ---------------------------------------------------------------------------
-- conditions

k1 :: B
k1 = Rel Eq (RegE cmpK) (cnst 1)

lhs, rhs :: E
lhs = RegE cmpL
rhs = RegE cmpR

carry :: B
carry = RegE cmpC

-- | Predicate for an ARM condition code.
condition :: Int -> B
condition c = case c of
  0  -> Rel Eq lhs rhs
  1  -> Rel Ne lhs rhs
  2  -> Sel k1 (Rel UGe lhs rhs) (Rel Ne carry (cnst 0))
  3  -> Sel k1 (Rel ULt lhs rhs) (Rel Eq carry (cnst 0))
  4  -> Sel k1 (Rel Lt (Bin Sub lhs rhs) (k32 0)) (Rel Lt lhs (k32 0))
  5  -> Sel k1 (Rel Ge (Bin Sub lhs rhs) (k32 0)) (Rel Ge lhs (k32 0))
  8  -> Sel k1 (Rel UGt lhs rhs) (Unk "flags(hi)")
  9  -> Sel k1 (Rel ULe lhs rhs) (Unk "flags(ls)")
  10 -> Sel k1 (Rel Ge lhs rhs) (Unk "flags(ge)")
  11 -> Sel k1 (Rel Lt lhs rhs) (Unk "flags(lt)")
  12 -> Sel k1 (Rel Gt lhs rhs) (Unk "flags(gt)")
  13 -> Sel k1 (Rel Le lhs rhs) (Unk "flags(le)")
  _  -> Unk ("flags(" ++ condName c ++ ")")

compareFlags :: E -> E -> [Stmt]
compareFlags a b = [Set cmpK (cnst 1), Set cmpL a, Set cmpR b, Set cmpC (Rel UGe a b)]

-- | Flags from a result register; @mc@ = carry when known (Nothing keeps
-- the previous carry, which is right for logical ops without a shift).
resultFlags :: R -> Maybe B -> [Stmt]
resultFlags r mc = [Set cmpK (cnst 0), Set cmpL (RegE r), Set cmpR (k32 0)]
                   ++ maybe [] (\c -> [Set cmpC c]) mc

-- ---------------------------------------------------------------------------
-- instructions

mask32 :: Integer
mask32 = 0xFFFFFFFF

-- | Sign-extend the low n bits.
sextBits :: Int -> E -> E
sextBits 8 e  = SExt (Trunc e :: Expr 'W8)
sextBits 16 e = SExt (Trunc e :: Expr 'W16)
sextBits n e  = let s = 2 ^ (n - 1) :: Integer
                in Bin Sub (Bin Xor (Bin And e (k32 (2 ^ n - 1))) (k32 s)) (k32 s)

-- | The CPS operand names the mask: "i" (PRIMASK) or "f" (FAULTMASK).
isF :: [C.Operand] -> Bool
isF ops = or [ 'f' `elem` t | C.Raw t <- ops ]

maskReg :: [C.Operand] -> R
maskReg ops = r32 (if isF ops then "faultmask" else "primask")

-- | Bit n of a value.
bitOf :: E -> Integer -> B
bitOf e n = Trunc (Shift Shr e (k32 n))

-- | Rotate right. The left-shift count is computed at 64 bits, as the
-- original lifter did (a count over 32 gives 0, and so does the shift).
ror :: E -> E -> E
ror e n = Bin Or (Shift Shr e n) (Shift Shl e (Bin Sub (cnst 32 :: Expr 'W64) (ZExt n)))

lift :: Word64 -> Maybe Integer -> [Word64] -> D -> Bool -> [Stmt]
lift addr lit cases d flagsOk = case (dMn d, dOps d) of
  -- moves -----------------------------------------------------------------
  (Mn.Mov, [C.Reg "pc", C.Reg "lr"]) -> [Ret]
  (Mn.Mov, [C.Reg rd, o])            -> setF rd (val o) Nothing
  (Mn.Mvn, [C.Reg rd, o])            -> setF rd (Bin Xor (val o) (k32 mask32)) Nothing
  (Mn.Movw, [C.Reg rd, C.Imm n])     -> [Set (r32 rd) (k32 n)]
  (Mn.Movt, [C.Reg rd, C.Imm n])     -> [Set (r32 rd) (Bin Or (Bin And (rE rd) (k32 0xFFFF)) (k32 (n * 65536)))]
  (Mn.Adr, [C.Reg rd, C.Imm n])      -> [Set (r32 rd) (k32 (pcAlign + n))]

  -- arithmetic / logic ----------------------------------------------------
  (mn, [C.Reg rd, o]) | Just f <- binop mn -> arith mn rd (f (rE rd) (val o)) (rE rd) (val o)
  (mn, [C.Reg rd, C.Reg rn, o]) | Just f <- binop mn -> arith mn rd (f (val (C.Reg rn)) (val o)) (val (C.Reg rn)) (val o)
  (Mn.Addw, [C.Reg rd, C.Reg rn, C.Imm n]) -> [Set (r32 rd) (Bin Add (val (C.Reg rn)) (k32 n))]
  (Mn.Subw, [C.Reg rd, C.Reg rn, C.Imm n]) -> [Set (r32 rd) (Bin Sub (val (C.Reg rn)) (k32 n))]
  (Mn.Lsl, [C.Reg rd, C.Reg rm, C.Imm n]) ->
      setF rd (Shift Shl (rE rm) (k32 n)) (Just (bitOf (rE rm) (32 - n)))
  (Mn.Lsr, [C.Reg rd, C.Reg rm, C.Imm n]) ->
      setF rd (Shift Shr (rE rm) (k32 n)) (Just (bitOf (rE rm) (n - 1)))
  (Mn.Asr, [C.Reg rd, C.Reg rm, C.Imm n]) ->
      setF rd (Shift Sar (rE rm) (k32 n)) (Just (bitOf (rE rm) (min 31 (n - 1))))
  (Mn.Ror, [C.Reg rd, C.Reg rm, C.Imm n]) -> setF rd (ror (rE rm) (k32 n)) Nothing
  (Mn.Rrx, _)                       -> todo
  (sh, [C.Reg rd, C.Reg rm, C.Reg rs]) | Just f <- shiftReg sh -> setF rd (f (rE rm) (Bin And (rE rs) (k32 0xFF))) Nothing
  (sh, [C.Reg rd, C.Reg rs]) | Just f <- shiftReg sh -> setF rd (f (rE rd) (Bin And (rE rs) (k32 0xFF))) Nothing
  (Mn.Mul, [C.Reg rd, C.Reg rn, C.Reg rm]) -> setF rd (Bin Mul (rE rn) (rE rm)) Nothing
  (Mn.Mla, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> [Set (r32 rd) (Bin Add (Bin Mul (rE rn) (rE rm)) (rE ra))]
  (Mn.Mls, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> [Set (r32 rd) (Bin Sub (rE ra) (Bin Mul (rE rn) (rE rm)))]
  (Mn.Sdiv, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (Bin SDiv (rE rn) (rE rm))]
  (Mn.Udiv, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (Bin UDiv (rE rn) (rE rm))]

  -- compares --------------------------------------------------------------
  (Mn.Cmp, [C.Reg rn, o]) -> compareFlags (rE rn) (val o)
  (Mn.Cmn, [C.Reg rn, o]) -> compareFlags (rE rn) (Un Neg (val o))
  (Mn.Tst, [C.Reg rn, o]) -> [Set cmpK (cnst 0), Set cmpL (Bin And (rE rn) (val o)), Set cmpR (k32 0)]
  (Mn.Teq, [C.Reg rn, o]) -> [Set cmpK (cnst 0), Set cmpL (Bin Xor (rE rn) (val o)), Set cmpR (k32 0)]

  -- extension and bit fields ----------------------------------------------
  (Mn.Uxtb, [C.Reg rd, o]) -> [Set (r32 rd) (Bin And (val o) (k32 0xFF))]
  (Mn.Uxth, [C.Reg rd, o]) -> [Set (r32 rd) (Bin And (val o) (k32 0xFFFF))]
  (Mn.Sxtb, [C.Reg rd, o]) -> [Set (r32 rd) (sextBits 8 (val o))]
  (Mn.Sxth, [C.Reg rd, o]) -> [Set (r32 rd) (sextBits 16 (val o))]
  (Mn.Ubfx, [C.Reg rd, C.Reg rn, C.Imm l, C.Imm w]) ->
      [Set (r32 rd) (Bin And (Shift Shr (rE rn) (k32 l)) (k32 (2 ^ w - 1)))]
  (Mn.Sbfx, [C.Reg rd, C.Reg rn, C.Imm l, C.Imm w]) ->
      [Set (r32 rd) (sextBits (fromIntegral w) (Shift Shr (rE rn) (k32 l)))]
  (Mn.Bfi, [C.Reg rd, C.Reg rn, C.Imm l, C.Imm w]) ->
      let m = (2 ^ w - 1) * 2 ^ l :: Integer
      in [Set (r32 rd) (Bin Or (Bin And (rE rd) (k32 (mask32 `xor` m)))
                               (Shift Shl (Bin And (rE rn) (k32 (2 ^ w - 1))) (k32 l)))]
  (Mn.Bfc, [C.Reg rd, C.Imm l, C.Imm w]) ->
      [Set (r32 rd) (Bin And (rE rd) (k32 (mask32 `xor` ((2 ^ w - 1) * 2 ^ l))))]

  -- loads / stores --------------------------------------------------------
  (mn, [C.Reg rt, m@(C.Mem _ _ _)]) | Just (isLoad, bits, sgn) <- ldst mn ->
      if isLoad then load rt bits sgn m else store rt bits m
  (Mn.Ldrd, [C.Reg r1, C.Reg r2, m]) -> memAccess m (\a -> [Set (r32 r1) (MemE a), Set (r32 r2) (MemE (Bin Add a (k32 4)))])
  (Mn.Strd, [C.Reg r1, C.Reg r2, m]) -> memAccess m (\a -> [Store a (rE r1), Store (Bin Add a (k32 4)) (rE r2)])
  (Mn.Push, [C.RegList rs]) ->
      let n = toInteger (length rs) in
      Set sp (Bin Sub (RegE sp) (k32 (4 * n)))
        : [Store (Bin Add (RegE sp) (k32 (4 * i))) (rE x) | (i, x) <- zip [0 ..] rs]
  (Mn.Pop, [C.RegList rs]) -> popRegs rs
  (Mn.Ldm, [C.Reg b, C.RegList rs]) -> multi True b rs
  (Mn.Stm, [C.Reg b, C.RegList rs]) -> multi False b rs
  (Mn.Ldmdb, [C.Reg b, C.RegList rs]) -> multiDb True b rs
  (Mn.Stmdb, [C.Reg b, C.RegList rs]) -> multiDb False b rs

  -- control flow ----------------------------------------------------------
  (Mn.B, [C.Addr t]) -> case dCond d of
      Just c  -> [IfGoto (condition c) t]
      Nothing -> [Goto t]
  (Mn.Cbz, [C.Reg rn, C.Addr t])  -> [IfGoto (Rel Eq (rE rn) (k32 0)) t]
  (Mn.Cbnz, [C.Reg rn, C.Addr t]) -> [IfGoto (Rel Ne (rE rn) (k32 0)) t]
  (Mn.Bl, [C.Addr t])  -> [Call (k32 (toInteger t)) std [] []]
  (Mn.Blx, [C.Reg rm]) -> [Call (thumbPtr rm) std [] []]
  (Mn.Bx, [C.Reg "lr"]) -> [Ret]
  -- bx rN elsewhere is a jump through a register; for compiled code that
  -- is a tail call (lr untouched), i.e. call it and return its result
  (Mn.Bx, [C.Reg rm])  -> [Call (thumbPtr rm) std [] [], Ret]
  (Mn.Tbb, [C.Mem "pc" (RegOff rm _) _]) | not (null cases) -> [Switch (rE rm) cases]
  (Mn.Tbh, [C.Mem "pc" (RegOff rm _) _]) | not (null cases) -> [Switch (rE rm) cases]
  (Mn.Tbb, _) -> [Todo "switch (tbb): table not read" (opReads (dOps d)), Ret]
  (Mn.Tbh, _) -> [Todo "switch (tbh): table not read" (opReads (dOps d)), Ret]

  -- system ----------------------------------------------------------------
  -- CPSID/CPSIE change PRIMASK (i) or FAULTMASK (f): a value read from
  -- the mask before them must not be moved past them. The "?"-marked
  -- unknown value is hidden in the output but stops propagation.
  (Mn.Cpsid, ops) -> [Intrinsic (if isF ops then "__disable_fault_irq()" else "__disable_irq()"), Set (maskReg ops) (Unk "1?")]
  (Mn.Cpsie, ops) -> [Intrinsic (if isF ops then "__enable_fault_irq()" else "__enable_irq()"), Set (maskReg ops) (Unk "0?")]
  (Mn.Mrs, [C.Reg rd, C.Raw sr]) -> [Set (r32 rd) (rE sr)]
  (Mn.Msr, [C.Raw sr, C.Reg rn]) -> [Set (r32 sr) (rE rn)]
  (Mn.Dsb, _) -> [Intrinsic "__DSB()"]
  (Mn.Dmb, _) -> [Intrinsic "__DMB()"]
  (Mn.Isb, _) -> [Intrinsic "__ISB()"]
  (Mn.Wfi, _) -> [Intrinsic "__WFI()"]
  (Mn.Wfe, _) -> [Intrinsic "__WFE()"]
  (Mn.Sev, _) -> [Intrinsic "__SEV()"]
  (Mn.Bkpt, [C.Imm n]) -> [Intrinsic ("__BKPT(" ++ show n ++ ")")]
  (Mn.Svc, [C.Imm n])  -> [Intrinsic ("__svc(" ++ show n ++ ")")]
  (Mn.Nop, _)   -> []
  (Mn.Yield, _) -> []
  (Mn.It _, _) -> []
  _ -> todo
  where
    todo = [Todo (Mn.mnText (dMn d)) (opReads (dOps d))]
    rE = RegE . r32
    -- a code pointer has the Thumb bit set; the function starts one lower
    thumbPtr rm = Bin And (rE rm) (k32 0xFFFFFFFE)
    pcAlign = toInteger ((addr + 4) .&. complement3)
    complement3 = fromIntegral (mask32 `xor` 3)

    -- operand value
    val :: C.Operand -> E
    val o = case o of
      C.Reg "pc"      -> k32 (toInteger addr + 4)
      C.Reg x         -> rE x
      C.Imm n         -> k32 n
      C.Shifted x k n -> shifted (val (C.Reg x)) k n
      _               -> Unk "?"
    shifted e k n = case k of
      "lsl" -> Shift Shl e (k32 n)
      "lsr" -> Shift Shr e (k32 n)
      "asr" -> Shift Sar e (k32 n)
      "ror" -> ror e (k32 n)
      _     -> Unk "rrx"

    -- flag-setting write: the S suffix (16-bit forms only outside IT)
    setsFlags = case dFlags d of { S -> True; S16 -> flagsOk; NoS -> False }
    setF rd e mc = Set (r32 rd) e : (if setsFlags then resultFlags (r32 rd) mc else [])

    binop :: Mn.Mn -> Maybe (E -> E -> E)
    binop mn = lookup mn
      [ (Mn.Add, Bin Add), (Mn.Sub, Bin Sub), (Mn.And, Bin And), (Mn.Orr, Bin Or)
      , (Mn.Eor, Bin Xor), (Mn.Bic, \a b -> Bin And a (Bin Xor b (k32 mask32)))
      , (Mn.Orn, \a b -> Bin Or a (Bin Xor b (k32 mask32))), (Mn.Rsb, \a b -> Bin Sub b a) ]
    arith mn rd e a b
      | rd == "pc"  = todo
      | not setsFlags = [Set r e]
      | mn == Mn.Add = [Set cmpC (Unk "carry(add)"), Set r e] ++ resultFlags r Nothing
      | mn == Mn.Sub = [Set cmpC (Rel UGe a b), Set r e] ++ resultFlags r Nothing
      | mn == Mn.Rsb = [Set cmpC (Rel UGe b a), Set r e] ++ resultFlags r Nothing
      | otherwise   = Set r e : resultFlags r Nothing
      where r = r32 rd
    shiftReg :: Mn.Mn -> Maybe (E -> E -> E)
    shiftReg sh = lookup sh [(Mn.Lsl, Shift Shl), (Mn.Lsr, Shift Shr), (Mn.Asr, Shift Sar), (Mn.Ror, ror)]

    ldst :: Mn.Mn -> Maybe (Bool, Int, Bool)
    ldst mn = lookup mn
      [ (Mn.Ldr, (True, 32, False)), (Mn.Ldrb, (True, 8, False)), (Mn.Ldrh, (True, 16, False))
      , (Mn.Ldrsb, (True, 8, True)), (Mn.Ldrsh, (True, 16, True))
      , (Mn.Str, (False, 32, False)), (Mn.Strb, (False, 8, False)), (Mn.Strh, (False, 16, False)) ]

    load rt bits sgn m
      | C.Mem "pc" _ _ <- m, Just v <- lit = [Set (r32 rt) (k32 (if sgn then sextI bits v else v))]
      | rt == "pc" = todo
      | otherwise = memAccess m $ \a -> [Set (r32 rt) (loadW bits sgn a)]
    loadW :: Int -> Bool -> E -> E
    loadW bits sgn a = case (bits, sgn) of
      (8, False)  -> ZExt (MemE a :: Expr 'W8)
      (8, True)   -> SExt (MemE a :: Expr 'W8)
      (16, False) -> ZExt (MemE a :: Expr 'W16)
      (16, True)  -> SExt (MemE a :: Expr 'W16)
      _           -> MemE a
    store rt bits m = memAccess m $ \a -> case bits of
      8  -> [Store a (Trunc (val (C.Reg rt)) :: Expr 'W8)]
      16 -> [Store a (Trunc (val (C.Reg rt)) :: Expr 'W16)]
      _  -> [Store a (val (C.Reg rt))]
    sextI bits v = let m = 2 ^ bits :: Integer in if v >= m `div` 2 then v - m else v

    -- address of a memory operand, with base writeback around the access
    memAccess m k = case m of
      C.Mem b off mode ->
        let base = if b == "pc" then k32 pcAlign else rE b
            o = case off of
                  NoOff         -> k32 0
                  ImmOff neg n  -> k32 (if neg then negate n else n)
                  RegOff x 0    -> rE x
                  RegOff x s    -> Shift Shl (rE x) (k32 s)
        in case mode of
             Offset    -> k (Bin Add base o)
             PreIndex  -> Set (r32 b) (Bin Add base o) : k (rE b)
             PostIndex -> k base ++ [Set (r32 b) (Bin Add base o)]
      _ -> todo

    popRegs rs =
      let n = toInteger (length rs)
          loads = [Set (r32 x) (MemE (Bin Add (RegE sp) (k32 (4 * i)))) | (i, x) <- zip [0 ..] rs, x /= "pc"]
      in loads ++ [Set sp (Bin Add (RegE sp) (k32 (4 * n)))] ++ [Ret | "pc" `elem` rs]

    -- LDM/STM increment-after; "rN!" = writeback
    multi isLoad b0 rs =
      let (b, wb) = splitWb b0; n = toInteger (length rs)
          acc = [ if isLoad then Set (r32 x) (MemE (Bin Add (rE b) (k32 (4 * i))))
                            else Store (Bin Add (rE b) (k32 (4 * i))) (rE x)
                | (i, x) <- zip [0 ..] rs, x /= "pc" ]
      in if isLoad && "pc" `elem` rs then todo
         else acc ++ [Set (r32 b) (Bin Add (rE b) (k32 (4 * n))) | wb]
    multiDb isLoad b0 rs =
      let (b, wb) = splitWb b0; n = toInteger (length rs)
          acc = [ if isLoad then Set (r32 x) (MemE (Bin Add (rE b) (k32 (4 * (i - n)))))
                            else Store (Bin Add (rE b) (k32 (4 * (i - n)))) (rE x)
                | (i, x) <- zip [0 ..] rs ]
      in if "pc" `elem` rs then todo
         else acc ++ [Set (r32 b) (Bin Sub (rE b) (k32 (4 * n))) | wb]
    splitWb s = case reverse s of { ('!' : r) -> (reverse r, True); _ -> (s, False) }
