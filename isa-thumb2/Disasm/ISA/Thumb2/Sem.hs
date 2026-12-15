-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | ARMv7-M Thumb-2 semantics for the decompiler: lift a decoded
-- instruction into IR, plus the register model (AAPCS calling
-- convention). This is the whole ARM side of decompilation; the
-- decompiler itself is CPU-agnostic.
--
-- The instruction is re-decoded from its raw halfwords to get structure
-- (base mnemonic, S bit, operands); the IT condition is read back from
-- the mnemonic suffix the plugin printed.
--
-- Flags are virtual registers, as in the C28x plugin:
--   cmp.k = 1 after CMP/CMN (cmp.lhs ? cmp.rhs reads as a relation),
--   cmp.k = 0 after a flag-setting result (cmp.lhs = result, cmp.rhs = 0,
--           cmp.c = carry when it is known).
-- Conditions that need a flag we do not model (V after ADDS, ...) stay a
-- visible @flags(..)@ hole rather than a guess.
--
-- IT-predicated instructions: register writes become @r = c ? new : r@
-- (exact); anything else predicated (stores, loads, calls) stays a TODO
-- that prints the condition and instruction.
module Disasm.ISA.Thumb2.Sem
  ( semantics
  , liftInsn
  , regModel
  ) where

import Data.Bits ((.&.), xor)
import Data.List (isPrefixOf, nub, stripPrefix)
import Data.Word (Word64)

import Disasm.Core
import Disasm.IR
import Disasm.ISA.Thumb2.Decode
import qualified Disasm.ISA.Thumb2.STM32F1 as Chip

semantics :: Semantics
semantics = Semantics { semLift = liftInsn, semRegs = regModel }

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
  , rmRegBits    = const 32
  , rmSP         = Just "sp"
  , rmStackDown  = True
  , rmLinkReg    = Just "lr"
  , rmCallPush   = 0
  , rmIO         = (`elem` ["primask", "faultmask", "basepri", "basepri_max", "control", "msp", "psp"])
  , rmCodePtr    = \v -> if odd v && v >= 0x08000000 && v < 0x08080000 then Just (fromInteger (v - 1)) else Nothing
  , rmMemSym     = Chip.memSym
  , rmPtrSym     = Chip.ptrSym
  , rmAddrBits   = 32
  , rmClobbersOf = const Nothing
  }

liftInsn :: Instruction -> [Stmt]
liftInsn insn = case insnRaw insn of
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
    lit = case [v | Field "literal" v <- insnOps insn] of { (v:_) -> Just v; [] -> Nothing }
    cases = [fromInteger v | Field "case" v <- insnOps insn]

-- | What an unlifted instruction may read: its register operands (and
-- the flags, which a predicated or flag-reading one may use).
opReads :: [Operand] -> Reads
opReads ops = ReadsRegs (nub (concatMap regs ops ++ ["cmp.k", "cmp.lhs", "cmp.rhs", "cmp.c"]))
  where regs o = case o of
          Reg r           -> [r]
          Shifted r _ _   -> [r]
          RegList rs      -> rs
          Mem b off _     -> b : [ x | RegOff x _ <- [off] ]
          _               -> []

text :: Instruction -> String
text insn = insnMnemonic insn ++ " " ++ unwords (map show' (insnOps insn))
  where show' o = case o of
          Reg r -> r; Imm n -> "#" ++ show n; _ -> "..."

-- | The IT condition of an instruction, from the printed mnemonic
-- (base ++ "s"? ++ cond ++ ".w"?). Conditional branches carry their own
-- condition and are not predicated.
itCond :: D -> String -> Maybe Int
itCond d mn
  | dCond d /= Nothing = Nothing
  | otherwise = do
      rest <- stripPrefix (dMn d) mn
      let rest1 = if dFlags d == S then drop 1 rest else rest
          c     = take 2 rest1
      lookup c [(condName i, i) | i <- [0 .. 13]]

-- | Guard an instruction's effect with an IT condition.
predicate :: Int -> String -> Reads -> [Stmt] -> [Stmt]
predicate c txt reads ss
  | all pureSet ss = [Set r (Sel (condition c) e (RegE r)) | Set r e <- ss]
  | otherwise      = [Todo ("if (" ++ condName c ++ ") " ++ txt) reads]
                     ++ [Set "sp" (Unk "sp?") | any setsSp ss]   -- frame unknown from here
  where
    setsSp (Set "sp" _) = True
    setsSp _            = False
    pureSet (Set r e) = not ("cmp." `isPrefixOf` r) && not (hasMem e)
    pureSet _         = False
    hasMem (MemE _ _)  = True
    hasMem (Bin _ a b) = hasMem a || hasMem b
    hasMem (Un _ a)    = hasMem a
    hasMem (Sel x a b) = hasMem x || hasMem a || hasMem b
    hasMem _           = False

-- ---------------------------------------------------------------------------
-- conditions

k1 :: Expr
k1 = Bin Eq (RegE "cmp.k") (Const 1)

lhs, rhs, carry :: Expr
lhs = RegE "cmp.lhs"
rhs = RegE "cmp.rhs"
carry = RegE "cmp.c"

sx :: Expr -> Expr
sx = Un SExt32

-- | Predicate for an ARM condition code.
condition :: Int -> Expr
condition c = case c of
  0  -> Bin Eq lhs rhs
  1  -> Bin Ne lhs rhs
  2  -> Sel k1 (Bin UGe lhs rhs) (Bin Ne carry (Const 0))
  3  -> Sel k1 (Bin ULt lhs rhs) (Bin Eq carry (Const 0))
  4  -> Sel k1 (Bin Lt (sx (Bin Sub lhs rhs)) (Const 0)) (Bin Lt (sx lhs) (Const 0))
  5  -> Sel k1 (Bin Ge (sx (Bin Sub lhs rhs)) (Const 0)) (Bin Ge (sx lhs) (Const 0))
  8  -> Sel k1 (Bin UGt lhs rhs) (Unk "flags(hi)")
  9  -> Sel k1 (Bin ULe lhs rhs) (Unk "flags(ls)")
  10 -> Sel k1 (Bin Ge (sx lhs) (sx rhs)) (Unk "flags(ge)")
  11 -> Sel k1 (Bin Lt (sx lhs) (sx rhs)) (Unk "flags(lt)")
  12 -> Sel k1 (Bin Gt (sx lhs) (sx rhs)) (Unk "flags(gt)")
  13 -> Sel k1 (Bin Le (sx lhs) (sx rhs)) (Unk "flags(le)")
  _  -> Unk ("flags(" ++ condName c ++ ")")

compareFlags :: Expr -> Expr -> [Stmt]
compareFlags a b = [Set "cmp.k" (Const 1), Set "cmp.lhs" a, Set "cmp.rhs" b, Set "cmp.c" (Bin UGe a b)]

-- | Flags from a result register; @mc@ = carry when known (Nothing keeps
-- the previous carry, which is right for logical ops without a shift).
resultFlags :: String -> Maybe Expr -> [Stmt]
resultFlags r mc = [Set "cmp.k" (Const 0), Set "cmp.lhs" (RegE r), Set "cmp.rhs" (Const 0)]
                   ++ maybe [] (\c -> [Set "cmp.c" c]) mc

-- ---------------------------------------------------------------------------
-- instructions

mask32 :: Integer
mask32 = 0xFFFFFFFF

-- | Sign-extend the low n bits without a dedicated operator: (x ^ s) - s.
sextBits :: Int -> Expr -> Expr
sextBits 8 e  = Un SExt8 (Bin And e (Const 0xFF))
sextBits 16 e = Un SExt16 (Bin And e (Const 0xFFFF))
sextBits n e  = let s = 2 ^ (n - 1) :: Integer
                in Bin Sub (Bin Xor (Bin And e (Const (2 ^ n - 1))) (Const s)) (Const s)

-- | The CPS operand names the mask: "i" (PRIMASK) or "f" (FAULTMASK).
isF :: [Operand] -> Bool
isF ops = or [ 'f' `elem` t | Raw t <- ops ]

mask :: [Operand] -> String
mask ops = if isF ops then "faultmask" else "primask"

lift :: Word64 -> Maybe Integer -> [Word64] -> D -> Bool -> [Stmt]
lift addr lit cases d flagsOk = case (dMn d, dOps d) of
  -- moves -----------------------------------------------------------------
  ("mov", [Reg "pc", Reg "lr"])   -> [Ret]
  ("mov", [Reg rd, o])            -> setF rd (val o) Nothing
  ("mvn", [Reg rd, o])            -> setF rd (Bin Xor (val o) (Const mask32)) Nothing
  ("movw", [Reg rd, Imm n])       -> [Set rd (Const n)]
  ("movt", [Reg rd, Imm n])       -> [Set rd (Bin Or (Bin And (RegE rd) (Const 0xFFFF)) (Const (n * 65536)))]
  ("adr", [Reg rd, Imm n])        -> [Set rd (Const (pcAlign + n))]

  -- arithmetic / logic ----------------------------------------------------
  (mn, [Reg rd, o]) | Just f <- binop mn -> arith mn rd (f (RegE rd) (val o)) (RegE rd) (val o)
  (mn, [Reg rd, Reg rn, o]) | Just f <- binop mn -> arith mn rd (f (val (Reg rn)) (val o)) (val (Reg rn)) (val o)
  ("addw", [Reg rd, Reg rn, Imm n]) -> [Set rd (Bin Add (val (Reg rn)) (Const n))]
  ("subw", [Reg rd, Reg rn, Imm n]) -> [Set rd (Bin Sub (val (Reg rn)) (Const n))]
  ("lsl", [Reg rd, Reg rm, Imm n]) ->
      setF rd (Bin Shl (RegE rm) (Const n)) (Just (bitOf (RegE rm) (32 - n)))
  ("lsr", [Reg rd, Reg rm, Imm n]) ->
      setF rd (Bin Shr (RegE rm) (Const n)) (Just (bitOf (RegE rm) (n - 1)))
  ("asr", [Reg rd, Reg rm, Imm n]) ->
      setF rd (Bin Sar32 (RegE rm) (Const n)) (Just (bitOf (RegE rm) (min 31 (n - 1))))
  ("ror", [Reg rd, Reg rm, Imm n]) -> setF rd (ror (RegE rm) (Const n)) Nothing
  ("rrx", _)                       -> todo
  (sh, [Reg rd, Reg rm, Reg rs]) | Just f <- shiftReg sh -> setF rd (f (RegE rm) (Bin And (RegE rs) (Const 0xFF))) Nothing
  (sh, [Reg rd, Reg rs]) | Just f <- shiftReg sh -> setF rd (f (RegE rd) (Bin And (RegE rs) (Const 0xFF))) Nothing
  ("mul", [Reg rd, Reg rn, Reg rm]) -> setF rd (Bin Mul (RegE rn) (RegE rm)) Nothing
  ("mla", [Reg rd, Reg rn, Reg rm, Reg ra]) -> [Set rd (Bin Add (Bin Mul (RegE rn) (RegE rm)) (RegE ra))]
  ("mls", [Reg rd, Reg rn, Reg rm, Reg ra]) -> [Set rd (Bin Sub (RegE ra) (Bin Mul (RegE rn) (RegE rm)))]
  ("sdiv", [Reg rd, Reg rn, Reg rm]) -> [Set rd (Bin SDiv (RegE rn) (RegE rm))]
  ("udiv", [Reg rd, Reg rn, Reg rm]) -> [Set rd (Bin UDiv (RegE rn) (RegE rm))]

  -- compares --------------------------------------------------------------
  ("cmp", [Reg rn, o]) -> compareFlags (RegE rn) (val o)
  ("cmn", [Reg rn, o]) -> compareFlags (RegE rn) (Un Neg (val o))
  ("tst", [Reg rn, o]) -> [Set "cmp.k" (Const 0), Set "cmp.lhs" (Bin And (RegE rn) (val o)), Set "cmp.rhs" (Const 0)]
  ("teq", [Reg rn, o]) -> [Set "cmp.k" (Const 0), Set "cmp.lhs" (Bin Xor (RegE rn) (val o)), Set "cmp.rhs" (Const 0)]

  -- extension and bit fields ----------------------------------------------
  ("uxtb", [Reg rd, o]) -> [Set rd (Bin And (val o) (Const 0xFF))]
  ("uxth", [Reg rd, o]) -> [Set rd (Bin And (val o) (Const 0xFFFF))]
  ("sxtb", [Reg rd, o]) -> [Set rd (sextBits 8 (val o))]
  ("sxth", [Reg rd, o]) -> [Set rd (sextBits 16 (val o))]
  ("ubfx", [Reg rd, Reg rn, Imm l, Imm w]) ->
      [Set rd (Bin And (Bin Shr (RegE rn) (Const l)) (Const (2 ^ w - 1)))]
  ("sbfx", [Reg rd, Reg rn, Imm l, Imm w]) ->
      [Set rd (sextBits (fromIntegral w) (Bin Shr (RegE rn) (Const l)))]
  ("bfi", [Reg rd, Reg rn, Imm l, Imm w]) ->
      let m = (2 ^ w - 1) * 2 ^ l :: Integer
      in [Set rd (Bin Or (Bin And (RegE rd) (Const (mask32 `xor` m)))
                         (Bin Shl (Bin And (RegE rn) (Const (2 ^ w - 1))) (Const l)))]
  ("bfc", [Reg rd, Imm l, Imm w]) ->
      [Set rd (Bin And (RegE rd) (Const (mask32 `xor` ((2 ^ w - 1) * 2 ^ l))))]

  -- loads / stores --------------------------------------------------------
  (mn, [Reg rt, m@(Mem _ _ _)]) | Just (isLoad, bits, sgn) <- ldst mn ->
      if isLoad then load rt bits sgn m else store rt bits m
  ("ldrd", [Reg r1, Reg r2, m]) -> memAccess m (\a -> [Set r1 (MemE a 32), Set r2 (MemE (Bin Add a (Const 4)) 32)])
  ("strd", [Reg r1, Reg r2, m]) -> memAccess m (\a -> [Store a 32 (RegE r1), Store (Bin Add a (Const 4)) 32 (RegE r2)])
  ("push", [RegList rs]) ->
      let n = toInteger (length rs) in
      Set "sp" (Bin Sub (RegE "sp") (Const (4 * n)))
        : [Store (Bin Add (RegE "sp") (Const (4 * i))) 32 (RegE x) | (i, x) <- zip [0 ..] rs]
  ("pop", [RegList rs]) -> popRegs rs
  ("ldm", [Reg b, RegList rs]) -> multi True b rs
  ("stm", [Reg b, RegList rs]) -> multi False b rs
  ("ldmdb", [Reg b, RegList rs]) -> multiDb True b rs
  ("stmdb", [Reg b, RegList rs]) -> multiDb False b rs

  -- control flow ----------------------------------------------------------
  ("b", [Addr t]) -> case dCond d of
      Just c  -> [IfGoto (condition c) t]
      Nothing -> [Goto t]
  ("cbz", [Reg rn, Addr t])  -> [IfGoto (Bin Eq (RegE rn) (Const 0)) t]
  ("cbnz", [Reg rn, Addr t]) -> [IfGoto (Bin Ne (RegE rn) (Const 0)) t]
  ("bl", [Addr t])  -> [Call (Const (toInteger t)) [] [] []]
  ("blx", [Reg rm]) -> [Call (thumbPtr rm) [] [] []]
  ("bx", [Reg "lr"]) -> [Ret]
  -- bx rN elsewhere is a jump through a register; for compiled code that
  -- is a tail call (lr untouched), i.e. call it and return its result
  ("bx", [Reg rm])  -> [Call (thumbPtr rm) [] [] [], Ret]
  ("tbb", [Mem "pc" (RegOff rm _) _]) | not (null cases) -> [Switch (RegE rm) cases]
  ("tbh", [Mem "pc" (RegOff rm _) _]) | not (null cases) -> [Switch (RegE rm) cases]
  ("tbb", _) -> [Todo "switch (tbb): table not read" (opReads (dOps d)), Ret]
  ("tbh", _) -> [Todo "switch (tbh): table not read" (opReads (dOps d)), Ret]

  -- system ----------------------------------------------------------------
  -- CPSID/CPSIE change PRIMASK (i) or FAULTMASK (f): a value read from
  -- the mask before them must not be moved past them. The "?"-marked
  -- unknown value is hidden in the output but stops propagation.
  ("cpsid", ops) -> [Intrinsic (if isF ops then "__disable_fault_irq()" else "__disable_irq()"), Set (mask ops) (Unk "1?")]
  ("cpsie", ops) -> [Intrinsic (if isF ops then "__enable_fault_irq()" else "__enable_irq()"), Set (mask ops) (Unk "0?")]
  ("mrs", [Reg rd, Raw sr]) -> [Set rd (RegE sr)]
  ("msr", [Raw sr, Reg rn]) -> [Set sr (RegE rn)]
  ("dsb", _) -> [Intrinsic "__DSB()"]
  ("dmb", _) -> [Intrinsic "__DMB()"]
  ("isb", _) -> [Intrinsic "__ISB()"]
  ("wfi", _) -> [Intrinsic "__WFI()"]
  ("wfe", _) -> [Intrinsic "__WFE()"]
  ("sev", _) -> [Intrinsic "__SEV()"]
  ("bkpt", [Imm n]) -> [Intrinsic ("__BKPT(" ++ show n ++ ")")]
  ("svc", [Imm n])  -> [Intrinsic ("__svc(" ++ show n ++ ")")]
  ("nop", _)   -> []
  ("yield", _) -> []
  (mn, _) | "it" `isPrefixOf` mn -> []
  _ -> todo
  where
    todo = [Todo (dMn d) (opReads (dOps d))]
    -- a code pointer has the Thumb bit set; the function starts one lower
    thumbPtr rm = Bin And (RegE rm) (Const 0xFFFFFFFE)
    pcAlign = toInteger ((addr + 4) .&. complement3)
    complement3 = fromIntegral (mask32 `xor` 3)

    -- operand value
    val o = case o of
      Reg "pc"      -> Const (toInteger addr + 4)
      Reg x         -> RegE x
      Imm n         -> Const (n .&. mask32)
      Shifted x k n -> shifted (val (Reg x)) k n
      _             -> Unk "?"
    shifted e k n = case k of
      "lsl" -> Bin Shl e (Const n)
      "lsr" -> Bin Shr e (Const n)
      "asr" -> Bin Sar32 e (Const n)
      "ror" -> ror e (Const n)
      _     -> Unk "rrx"
    ror e n = Bin And (Bin Or (Bin Shr e n) (Bin Shl e (Bin Sub (Const 32) n))) (Const mask32)
    bitOf e n = Bin And (Bin Shr e (Const n)) (Const 1)

    -- flag-setting write: the S suffix (16-bit forms only outside IT)
    setsFlags = case dFlags d of { S -> True; S16 -> flagsOk; NoS -> False }
    setF rd e mc = Set rd e : (if setsFlags then resultFlags rd mc else [])

    binop mn = lookup mn
      [ ("add", Bin Add), ("sub", Bin Sub), ("and", Bin And), ("orr", Bin Or)
      , ("eor", Bin Xor), ("bic", \a b -> Bin And a (Bin Xor b (Const mask32)))
      , ("orn", \a b -> Bin Or a (Bin Xor b (Const mask32))), ("rsb", \a b -> Bin Sub b a) ]
    arith mn rd e a b
      | rd == "pc"  = todo
      | not setsFlags = [Set rd e]
      | mn == "add" = [Set "cmp.c" (Unk "carry(add)"), Set rd e] ++ resultFlags rd Nothing
      | mn == "sub" = [Set "cmp.c" (Bin UGe a b), Set rd e] ++ resultFlags rd Nothing
      | mn == "rsb" = [Set "cmp.c" (Bin UGe b a), Set rd e] ++ resultFlags rd Nothing
      | otherwise   = Set rd e : resultFlags rd Nothing
    shiftReg sh = lookup sh [("lsl", Bin Shl), ("lsr", Bin Shr), ("asr", Bin Sar32), ("ror", ror)]

    ldst mn = lookup mn
      [ ("ldr", (True, 32, False)), ("ldrb", (True, 8, False)), ("ldrh", (True, 16, False))
      , ("ldrsb", (True, 8, True)), ("ldrsh", (True, 16, True))
      , ("str", (False, 32, False)), ("strb", (False, 8, False)), ("strh", (False, 16, False)) ]

    load rt bits sgn m
      | Mem "pc" _ _ <- m, Just v <- lit = [Set rt (Const (if sgn then sextI bits v else v))]
      | rt == "pc" = todo
      | otherwise = memAccess m $ \a ->
          let v = MemE a bits
          in [Set rt (if sgn then (if bits == 8 then Un SExt8 v else Un SExt16 v) else v)]
    store rt bits m = memAccess m (\a -> [Store a bits (val (Reg rt))])
    sextI bits v = let m = 2 ^ bits :: Integer in if v >= m `div` 2 then v - m else v

    -- address of a memory operand, with base writeback around the access
    memAccess m k = case m of
      Mem b off mode ->
        let base = if b == "pc" then Const pcAlign else RegE b
            o = case off of
                  NoOff         -> Const 0
                  ImmOff neg n  -> Const (if neg then negate n else n)
                  RegOff x 0    -> RegE x
                  RegOff x s    -> Bin Shl (RegE x) (Const s)
        in case mode of
             Offset    -> k (Bin Add base o)
             PreIndex  -> Set b (Bin Add base o) : k (RegE b)
             PostIndex -> k base ++ [Set b (Bin Add base o)]
      _ -> todo

    popRegs rs =
      let n = toInteger (length rs)
          loads = [Set x (MemE (Bin Add (RegE "sp") (Const (4 * i))) 32) | (i, x) <- zip [0 ..] rs, x /= "pc"]
      in loads ++ [Set "sp" (Bin Add (RegE "sp") (Const (4 * n)))] ++ [Ret | "pc" `elem` rs]

    -- LDM/STM increment-after; "rN!" = writeback
    multi isLoad b0 rs =
      let (b, wb) = splitWb b0; n = toInteger (length rs)
          acc = [ if isLoad then Set x (MemE (Bin Add (RegE b) (Const (4 * i))) 32)
                            else Store (Bin Add (RegE b) (Const (4 * i))) 32 (RegE x)
                | (i, x) <- zip [0 ..] rs, x /= "pc" ]
      in if isLoad && "pc" `elem` rs then todo
         else acc ++ [Set b (Bin Add (RegE b) (Const (4 * n))) | wb]
    multiDb isLoad b0 rs =
      let (b, wb) = splitWb b0; n = toInteger (length rs)
          acc = [ if isLoad then Set x (MemE (Bin Add (RegE b) (Const (4 * (i - n)))) 32)
                            else Store (Bin Add (RegE b) (Const (4 * (i - n)))) 32 (RegE x)
                | (i, x) <- zip [0 ..] rs ]
      in if "pc" `elem` rs then todo
         else acc ++ [Set b (Bin Sub (RegE b) (Const (4 * n))) | wb]
    splitWb s = case reverse s of { ('!' : r) -> (reverse r, True); _ -> (s, False) }
