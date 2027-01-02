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
-- Every core register is 32 bits. Flags are virtual 1-bit registers, one
-- for each thing a condition code asks (as in the x86 plugin): cc.eq (Z),
-- cc.cs (C), cc.mi (N), cc.vs (V), and cc.hi, cc.lt, cc.le for the ones that
-- combine them. So a compare followed by a branch reads as a relation, and
-- every condition has a value after every flag-setting instruction.
--
-- IT-predicated instructions: register writes become @r = c ? new : r@;
-- anything that touches memory or control flow is jumped over when the
-- condition is false. Both are exact.
--
-- The A32 instruction set (ARMv7-A, "Disasm.ISA.ARMv7A.Sem") is lifted by
-- this lifter too: its decoder's instructions are given this one's
-- mnemonics and operands, so an operation has one meaning in both. What
-- differs between the two is in 'At': what the pc reads, and whether a
-- code pointer's bit 0 is dropped (Thumb) or kept as the instruction set
-- it goes to (A32, where BX and BLX can go to Thumb code).
--
-- Checked against the instruction set by P4 (test/CpuArm.hs, under qemu),
-- and in A32 by isa/armv7a/test/CpuA32.hs.
module Disasm.ISA.Thumb2.Sem
  ( semantics
  , liftInsn
  , liftT
  , regModel
  , At(..)
  , lift
  , predicate
  , cmsis
  , flagRegs
  , ccCS
  , shiftByImm
  , passed
  , keeping
  , keepable
  , shiftByReg
  , rrx
  ) where

import           Data.Bits ((.&.), xor)
import           Data.Char (toUpper)
import           Data.List (intercalate, isInfixOf, isPrefixOf, nub, stripPrefix)
import           Data.Maybe (isNothing)
import           Data.Word (Word64)
import           Disasm.Core
  ( Instruction(insnAddr, insnMnemonic, insnOps, insnRaw, insnUnits)
  , MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Passed(paName, paStack)
  , Semantics
  , inSlots
  , mkSemantics
  , semLift
  )
import qualified Disasm.Core as C
import           Disasm.IR
  ( Control(Accessors)
  , RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , views
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, SDiv, Sub, UDiv, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName, regW)
  , RelOp(Eq, Gt, Le, Lt, Ne, UGe, UGt, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , SW(SW1)
  , UnOp(Clz)
  , W(W1, W16, W32, W64, W8)
  , cnst
  , hasMem
  , reg
  , regFile
  , std
  , widthOf
  , withKnown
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

-- | Whether the C compiler passes these where their names say (AAPCS, no
-- float registers): the first four words in r0 to r3, the rest on the stack.
passed :: [Passed] -> Bool
passed ps = rs == take (length rs) ["r0", "r1", "r2", "r3"] && (length rs == length ps || length rs == 4) && inSlots 0 4 ps
  where rs = [ paName p | p <- ps, isNothing (paStack p) ]

-- | AAPCS: arguments in r0-r3, result in r0(/r1); r4-r11 and sp are
-- callee-saved; r0-r3, ip (r12), lr and the flags are not.
-- | The instructions C has no word for, by the names CMSIS gives them.
cmsis :: [String]
cmsis =
  [ "#ifndef __CM_CMSIS_VERSION     /* CMSIS has them too */" ]
  ++ [ "static inline void " ++ f ++ "(void) { __asm volatile (\"" ++ i ++ "\" ::: \"memory\"); }"
     | (f, i) <- [ ("__disable_irq", "cpsid i"), ("__enable_irq", "cpsie i"), ("__disable_fault_irq", "cpsid f"), ("__enable_fault_irq", "cpsie f")
                 , ("__DSB", "dsb"), ("__DMB", "dmb"), ("__ISB", "isb"), ("__WFI", "wfi"), ("__WFE", "wfe"), ("__SEV", "sev") ] ]
  ++ [ "static inline uint32_t __get_" ++ map toUpper r ++ "(void) { uint32_t v; __asm volatile (\"mrs %0, " ++ r ++ "\" : \"=r\" (v)); return v; }"
     | r <- controls ++ readOnly ]
  ++ [ "static inline void __set_" ++ map toUpper r ++ "(uint32_t v) { __asm volatile (\"msr " ++ r ++ ", %0\" :: \"r\" (v) : \"memory\"); }"
     | r <- controls ]
  ++ [ "#define __BKPT(n) __asm volatile (\"bkpt \" #n)", "#endif"
     , "#define __svc(n) __asm volatile (\"svc \" #n ::: \"r0\", \"r1\", \"r2\", \"r3\", \"memory\")" ]

-- | Registers of the CPU that only MRS and MSR reach.
controls :: [String]
controls = ["primask", "faultmask", "basepri", "basepri_max", "control", "msp", "psp"]

-- | Those that only MRS does: the number of the exception that runs.
readOnly :: [String]
readOnly = ["ipsr"]

regModel :: RegModel
regModel = RegModel
  { rmViews      = views []
  , rmVirtual    = \r -> "cc." `isPrefixOf` r
  , rmModes      = []
  , rmModesAtCalls = []
  , rmArgRegs    = ["r0", "r1", "r2", "r3"]
  , rmRareArgs   = []
  , rmPair       = Just ("r0", "r1")
  , rmFloatReg   = const False
  , rmCallerSave = ["r0", "r1", "r2", "r3", "ip", "lr", "tmp", "rrx"] ++ map regName flagRegs
  , rmRetRegs    = ["r0", "r1"]
  , rmRareRets   = ["r2", "r3"]           -- the remainder, from __aeabi_ldivmod
  , rmArgOrder = [map (: []) ["r0", "r1", "r2", "r3"]]
  , rmRegs       = regFile (map (SomeReg . r32) (map Decode.regName [0 .. 15]
                            ++ controls ++ readOnly)
                            ++ SomeReg tmp : SomeReg rrxValue : map SomeReg flagRegs)
  , rmSP         = Just "sp"
  , rmStackDown  = True
  , rmLinkReg    = Just "lr"
  , rmCallPush   = 0
  , rmControl    = \r -> if r `elem` controls ++ readOnly then Just (Accessors ("__get_" ++ map toUpper r ++ "()") ("__set_" ++ map toUpper r)) else Nothing
  , rmDeclares   = \used -> cmsis ++ Chip.declares used
  , rmDevice     = Chip.device
    -- (the CPU saves what a call may change: handlers are C functions)
  , rmHandler    = Nothing
  , rmCodeBits   = 1
  , rmCodePtr    = \v -> if odd v && v >= 0x08000000 && v < 0x08080000 then Just (fromInteger (v - 1)) else Nothing
  , rmMemSym     = Chip.memSym
  , rmPtrSym     = Chip.ptrSym
  , rmAddrBits   = 32
  , rmIntBits    = 32
  , rmPointerArgs = []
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
          ss   = lift (At (insnAddr insn + 4) True) lit cases d (cond == Nothing)
      in case cond of
           Nothing -> ss
           -- (a run with one condition: one branch past it,
           -- 'Disasm.ISA.Thumb2.runOf')
           Just c | [e] <- [ e | C.Field "run" e <- insnOps insn ] -> IfGoto (notB (condition c)) (fromInteger e) : ss
                  | not (null [ () | C.Field "inrun" _ <- insnOps insn ]) -> ss
                  | otherwise -> predicate c (insnAddr insn + fromIntegral (insnUnits insn)) ss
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

sp :: R
sp = r32 "sp"

-- | Holds a 64-bit intermediate result inside one instruction.
tmp :: Reg 'W64
tmp = reg "tmp"

-- | The value of an operand rotated through the carry.
rrxValue :: R
rrxValue = r32 "rrx"

ccEQ, ccCS, ccMI, ccVS, ccHI, ccLT, ccLE, ccIT :: Reg 'W1
ccEQ = reg "cc.eq"
ccCS = reg "cc.cs"
ccMI = reg "cc.mi"
ccVS = reg "cc.vs"
ccHI = reg "cc.hi"
ccLT = reg "cc.lt"
ccLE = reg "cc.le"
-- | the condition of a predicated instruction that changes the flags
ccIT = reg "cc.it"

flagRegs :: [Reg 'W1]
flagRegs = [ccEQ, ccCS, ccMI, ccVS, ccHI, ccLT, ccLE, ccIT]

k32 :: Integer -> E
k32 = cnst

-- | What an unlifted instruction may read: its register operands (and
-- the flags, which a predicated or flag-reading one may use).
opReads :: [C.Operand] -> Reads
opReads ops = ReadsRegs (map (SomeReg . r32) (nub (concatMap regs ops)) ++ map SomeReg flagRegs)
  where regs o = case o of
          C.Reg r           -> [fst (splitWb r)]
          C.Shifted r _ _   -> [r]
          C.RegList rs      -> rs
          C.Mem b off _     -> b : [ x | RegOff x _ <- [off] ]
          _                 -> []

-- | A base register written back (@r1!@, as the decoders of Thumb-2 and
-- A32 print it) is the register and a flag: whatever reads an operand's
-- name reads it through this, or it reads a register that does not exist
-- (an unlifted @ldm r1!@ once read @r1!@, so r1 looked unread).
splitWb :: String -> (String, Bool)
splitWb s = case reverse s of { ('!' : r) -> (reverse r, True); _ -> (s, False) }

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

-- | Guard an instruction's effect with an IT condition (or an A32
-- instruction's own); @next@ is the address after it.
predicate :: Int -> Word64 -> [Stmt] -> [Stmt]
predicate c next ss
  | not (all pureSet ss) = IfGoto (notB (condition c)) next : ss
  -- (the flags the condition reads may be among those written)
  | any setsFlag ss      = Set ccIT (condition c) : map (keep (RegE ccIT)) ss
  | otherwise            = map (keep (condition c)) ss
  where
    pureSet (Set _ e) = not (hasMem e)
    pureSet _         = False
    setsFlag (Set r _) = regName r `elem` map regName flagRegs
    setsFlag _         = False
    keep g s = case s of
      Set r e -> case regW r of
        -- @cmp a, b; cmpne c, d@ leaves eq = (a == b || c == d)
        SW1 | condition c == RegE r       -> Set r (Logic LAnd (RegE r) e)
            | condition c == Not (RegE r) -> Set r (Logic LOr (RegE r) e)
        _ -> Set r (Sel g e (RegE r))
      _ -> s

-- ---------------------------------------------------------------------------
-- conditions

notB :: B -> B
notB (Not b) = b
notB b       = Not b

-- | Predicate for an ARM condition code (an odd one is the even one before
-- it, negated).
condition :: Int -> B
condition c = case c of
  0  -> RegE ccEQ
  2  -> RegE ccCS
  4  -> RegE ccMI
  6  -> RegE ccVS
  8  -> RegE ccHI
  11 -> RegE ccLT
  10 -> Not (RegE ccLT)
  13 -> RegE ccLE
  12 -> Not (RegE ccLE)
  _ | c < 10    -> Not (condition (c - 1))
    | otherwise -> Unk ("flags(" ++ condName c ++ ")")

negative :: Expr w -> B
negative e = withKnown (widthOf e) (Rel Lt e (cnst 0))

-- | SDIV: the quotients that C does not define (and the IR gives no value)
-- are 0 by 0, where the CPU is not told to trap, and the one of 2^32 wrapped.
quotient :: E -> E -> E
quotient a b = Sel (isZero b) (k32 0) (Sel (Rel Eq b (k32 0xFFFFFFFF)) (Bin Sub (k32 0) a) (Bin SDiv a b))

isZero :: E -> B
isZero e = Rel Eq e (k32 0)

-- | The flags of a - b, all from the operands.
compareFlags :: E -> E -> [Stmt]
compareFlags a b = [Set ccEQ (Rel Eq a b), Set ccMI (negative (Bin Sub a b))] ++ subFlags a b

-- | Those that are not a property of the result. (Also for SUBS, which may
-- write over an operand: these come before the write, 'resultZN' after it.)
subFlags :: E -> E -> [Stmt]
subFlags a b =
  [ Set ccCS (Rel UGe a b), Set ccHI (Rel UGt a b), Set ccLT (Rel Lt a b), Set ccLE (Rel Le a b)
  , Set ccVS (negative (Bin And (Bin Xor a b) (Bin Xor a (Bin Sub a b)))) ]

-- | The same of a + b. Adding a constant is subtracting its negation, and
-- reads better so (except 0 and the smallest number, whose negations are
-- themselves).
addFlags :: E -> E -> [Stmt]
addFlags a b = case b of
  Const n | n /= 0, n /= 0x80000000 -> subFlags a (k32 (negate n))
  _ -> [ Set ccCS carry, Set ccHI (Logic LAnd carry (Not (isZero s)))
       , Set ccLT (Rel Lt wide (cnst 0)), Set ccLE (Rel Le wide (cnst 0))
       , Set ccVS (negative (Bin And (Bin Xor a s) (Bin Xor b s))) ]
  where
    s = Bin Add a b
    carry = Rel ULt s a
    wide = Bin Add (SExt a) (SExt b) :: Expr 'W64

resultZN :: E -> [Stmt]
resultZN v = [Set ccEQ (isZero v), Set ccMI (negative v)]

-- | The flags of a logical result, a move or a shift: V stays, and C does
-- unless a shift sets it (already done, see 'setF').
resultFlags :: E -> [Stmt]
resultFlags v = flagsOf (isZero v) (negative v)

-- | The same from whether a result is zero and negative (a 64-bit one too).
flagsOf :: B -> B -> [Stmt]
flagsOf z n =
  [ Set ccEQ z, Set ccMI n
  , Set ccHI (Logic LAnd (RegE ccCS) (Not z))
  , Set ccLT less, Set ccLE (Logic LOr z less) ]
  where less = Rel Ne n (RegE ccVS)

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

-- | The masks a cps names, each with its register and the name CMSIS has for
-- it: one, both or none. (The a is of other profiles: M has no such mask.)
masks :: [C.Operand] -> [(R, String)]
masks ops = [ m | C.Raw t <- ops, c <- t, Just m <- [lookup c [('i', (r32 "primask", "irq")), ('f', (r32 "faultmask", "fault_irq"))]] ]

-- | Bit n of a value.
bitOf :: E -> Integer -> B
bitOf e n = Trunc (Shift Shr e (k32 n))

-- | Rotate right by 0 to 31. (A left shift by 32 gives 0.)
ror :: E -> E -> E
ror e n = Bin Or (Shift Shr e n) (Shift Shl e (Bin Sub (k32 32) n))

-- | A register shifted by a constant, by the shift's name (as an operand
-- has it). An "rrx" is the value 'rrx' gave the register "rrx" first, as
-- it reads the carry the instruction may then change.
shiftByImm :: String -> E -> Integer -> E
shiftByImm k e n = case k of
  "lsl" -> Shift Shl e (k32 n)
  "lsr" -> Shift Shr e (k32 n)
  "asr" -> Shift Sar e (k32 n)
  "ror" -> ror e (k32 n)
  _     -> RegE rrxValue

-- | A value rotated right by one through the carry.
rrx :: E -> E
rrx e = Bin Or (Shift Shr e (k32 1)) (Shift Shl (ZExt (RegE ccCS)) (k32 31))

-- | A value shifted by the low byte of a register (the count): the result,
-- and the carry it leaves (a count of 0 leaves C as it was).
shiftByReg :: Mn.Mn -> E -> E -> (E, B)
shiftByReg sh a count = (value, Sel (isZero n) (RegE ccCS) out)
  where
    n = Bin And count (k32 0xFF)
    before = Bin Sub n (k32 1)
    n31 = Bin And count (k32 31)
    (value, out)
      | sh == Mn.Lsl = (Shift Shl a n, Trunc (Shift Shr (Shift Shl (ZExt a :: Expr 'W64) n) (k32 32)))
      | sh == Mn.Lsr = (Shift Shr a n, Trunc (Shift Shr a before))
      | sh == Mn.Asr = (Shift Sar a n, Trunc (Shift Sar a before))
      | otherwise    = (ror a n31, negative (ror a n31))

-- | SIMD on the halves or bytes of two values: each lane of the result
-- from the same lane of both (or, exchanged, the other lane of the second).
parallel :: Mn.Halving -> Mn.Lanes -> E -> E -> E
parallel h l a b = foldl1 (Bin Or) [ Shift Shl (Bin And (keep (op i)) (k32 mask)) (k32 (toInteger (w * i))) | i <- [0 .. n - 1] ]
  where
    (w, n) = if l `elem` [Mn.Add8, Mn.Sub8] then (8, 4) else (16, 2 :: Int)
    mask = 2 ^ w - 1 :: Integer
    signed = h `elem` [Mn.Q, Mn.SH]
    lane v i = let x = Shift Shr v (k32 (toInteger (w * i)))
               in if signed then sextBits w x else Bin And x (k32 mask)
    op i = case l of
      Mn.Asx | i == 0 -> Bin Sub (lane a 0) (lane b 1)
             | otherwise -> Bin Add (lane a 1) (lane b 0)
      Mn.Sax | i == 0 -> Bin Add (lane a 0) (lane b 1)
             | otherwise -> Bin Sub (lane a 1) (lane b 0)
      _ | l `elem` [Mn.Add16, Mn.Add8] -> Bin Add (lane a i) (lane b i)
        | otherwise -> Bin Sub (lane a i) (lane b i)
    -- (a sum fits in 32 bits; halving keeps the bit below the sign: by an
    -- arithmetic shift, unsigned too, as a difference may be negative)
    keep v = case h of
      Mn.Q  -> inRange (negate (2 ^ (w - 1))) (2 ^ (w - 1) - 1) v
      Mn.UQ -> inRange 0 mask v
      _     -> Shift Sar v (k32 1)
    inRange lo hi v = Sel (Rel Lt v (k32 lo)) (k32 lo) (Sel (Rel Gt v (k32 hi)) (k32 hi) v)

-- | What differs between the two instruction sets in what an instruction
-- means.
data At = At
  { atPc    :: Word64  -- ^ what the pc reads: the address + 4 in Thumb, + 8 in A32
  , atThumb :: Bool    -- ^ Thumb: a code pointer has bit 0 set, and the code
                       -- is one lower. A32: bit 0 is kept, as it says which
                       -- instruction set the code is in (BX, BLX, a load of the pc)
  }

-- | Lift a decoded instruction, without its IT condition: what the pc
-- reads and the instruction set, the value a load from near the pc loads,
-- a jump table's cases, the instruction, and whether a 16-bit form sets
-- the flags (outside an IT block).
lift :: At -> Maybe Integer -> [Word64] -> D -> Bool -> [Stmt]
lift at lit cases d flagsOk = rotated ++ case (dMn d, dOps d) of
  -- moves -----------------------------------------------------------------
  (Mn.Mov, [C.Reg "pc", C.Reg "lr"]) -> [Ret]
  (Mn.Mov, [C.Reg rd, o])            -> logic rd o (val o)
  (Mn.Mvn, [C.Reg rd, o])            -> logic rd o (Bin Xor (val o) (k32 mask32))
  (Mn.Movw, [C.Reg rd, C.Imm n])     -> [Set (r32 rd) (k32 n)]
  (Mn.Movt, [C.Reg rd, C.Imm n])     -> [Set (r32 rd) (Bin Or (Bin And (rE rd) (k32 0xFFFF)) (k32 (n * 65536)))]
  (Mn.Adr, [C.Reg rd, C.Imm n])      -> [Set (r32 rd) (k32 (pcAlign + n))]

  -- arithmetic / logic ----------------------------------------------------
  (mn, [C.Reg rd, o]) | Just f <- binop mn -> arith mn rd (f (rE rd) (val o)) (rE rd) o
  (mn, [C.Reg rd, C.Reg rn, o]) | Just f <- binop mn -> arith mn rd (f (val (C.Reg rn)) (val o)) (val (C.Reg rn)) o
  (Mn.Adc, [C.Reg rd, o])            -> withCarry rd (rE rd) (val o) False
  (Mn.Adc, [C.Reg rd, C.Reg rn, o])  -> withCarry rd (rE rn) (val o) False
  (Mn.Sbc, [C.Reg rd, o])            -> withCarry rd (rE rd) (val o) True
  (Mn.Sbc, [C.Reg rd, C.Reg rn, o])  -> withCarry rd (rE rn) (val o) True
  (Mn.Addw, [C.Reg rd, C.Reg rn, C.Imm n]) -> [Set (r32 rd) (Bin Add (base rn) (k32 n))]
  (Mn.Subw, [C.Reg rd, C.Reg rn, C.Imm n]) -> [Set (r32 rd) (Bin Sub (base rn) (k32 n))]
  (Mn.Lsl, [C.Reg rd, C.Reg rm, C.Imm n]) ->
      setF rd (Shift Shl (rE rm) (k32 n)) (Just (bitOf (rE rm) (32 - n)))
  (Mn.Lsr, [C.Reg rd, C.Reg rm, C.Imm n]) ->
      setF rd (Shift Shr (rE rm) (k32 n)) (Just (bitOf (rE rm) (n - 1)))
  (Mn.Asr, [C.Reg rd, C.Reg rm, C.Imm n]) ->
      setF rd (Shift Sar (rE rm) (k32 n)) (Just (bitOf (rE rm) (min 31 (n - 1))))
  (Mn.Ror, [C.Reg rd, C.Reg rm, C.Imm n]) -> setF rd (ror (rE rm) (k32 n)) (Just (bitOf (rE rm) (n - 1)))
  (Mn.Rrx, [C.Reg rd, C.Reg rm]) -> let o = C.Shifted rm "rrx" 0 in Set rrxValue (rrx (rE rm)) : logic rd o (val o)
  (sh, [C.Reg rd, C.Reg rm, C.Reg rs]) | sh `elem` shifts -> shiftBy sh rd rm rs
  (sh, [C.Reg rd, C.Reg rs])           | sh `elem` shifts -> shiftBy sh rd rd rs
  (Mn.Mul, [C.Reg rd, C.Reg rn, C.Reg rm]) -> setF rd (Bin Mul (rE rn) (rE rm)) Nothing
  (Mn.Mla, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> setF rd (Bin Add (Bin Mul (rE rn) (rE rm)) (rE ra)) Nothing
  (Mn.Mls, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> [Set (r32 rd) (Bin Sub (rE ra) (Bin Mul (rE rn) (rE rm)))]
  (Mn.Umull, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) -> long lo hi (Bin Mul (ZExt (rE rn)) (ZExt (rE rm)))
  (Mn.Smull, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) -> long lo hi (Bin Mul (SExt (rE rn)) (SExt (rE rm)))
  (Mn.Umlal, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) -> long lo hi (Bin Add (pair lo hi) (Bin Mul (ZExt (rE rn)) (ZExt (rE rm))))
  (Mn.Smlal, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) -> long lo hi (Bin Add (pair lo hi) (Bin Mul (SExt (rE rn)) (SExt (rE rm))))
  (Mn.Sdiv, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (quotient (rE rn) (rE rm))]
  (Mn.Udiv, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (Sel (isZero (rE rm)) (k32 0) (Bin UDiv (rE rn) (rE rm)))]

  -- compares --------------------------------------------------------------
  (Mn.Cmp, [C.Reg rn, o]) -> compareFlags (rE rn) (val o)
  (Mn.Cmn, [C.Reg rn, o]) -> resultZN (Bin Add (rE rn) (val o)) ++ addFlags (rE rn) (val o)
  (Mn.Tst, [C.Reg rn, o]) -> logicFlags o (Bin And (rE rn) (val o)) Nothing
  (Mn.Teq, [C.Reg rn, o]) -> logicFlags o (Bin Xor (rE rn) (val o)) Nothing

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
  (Mn.Clz, [C.Reg rd, C.Reg rm]) -> [Set (r32 rd) (Un Clz (rE rm))]
  (Mn.Rev, [C.Reg rd, C.Reg rm]) ->
      [Set (r32 rd) (foldl1 (Bin Or) [ byteTo (rE rm) i (3 - i) | i <- [0 .. 3] ])]
  (Mn.Rev16, [C.Reg rd, C.Reg rm]) -> [Set (r32 rd) (swapBits 8 0x00FF00FF (rE rm))]
  (Mn.Revsh, [C.Reg rd, C.Reg rm]) ->
      [Set (r32 rd) (sextBits 16 (Bin Or (byteTo (rE rm) 0 1) (byteTo (rE rm) 1 0)))]
  -- swap halves, bytes, nibbles, pairs and bits, in rd itself
  (Mn.Rbit, [C.Reg rd, C.Reg rm]) ->
      [ Set (r32 rd) (swapBits n m (rE x))
      | (x, (n, m)) <- zip (rm : repeat rd)
          [(16, 0x0000FFFF), (8, 0x00FF00FF), (4, 0x0F0F0F0F), (2, 0x33333333), (1, 0x55555555)] ]
  -- (the sticky Q flag they may set is not modelled: nothing lifted reads it)
  (Mn.Ssat, C.Reg rd : C.Imm n : C.Reg rn : sh) | Just v <- satShift (rE rn) sh ->
      [Set (r32 rd) (clamp (negate (2 ^ (n - 1))) (2 ^ (n - 1) - 1) v)]
  (Mn.Usat, C.Reg rd : C.Imm n : C.Reg rn : sh) | Just v <- satShift (rE rn) sh ->
      [Set (r32 rd) (clamp 0 (2 ^ n - 1) v)]
  (Mn.Bfc, [C.Reg rd, C.Imm l, C.Imm w]) ->
      [Set (r32 rd) (Bin And (rE rd) (k32 (mask32 `xor` ((2 ^ w - 1) * 2 ^ l))))]

  -- loads / stores --------------------------------------------------------
  (mn, [C.Reg rt, m@(C.Mem _ _ _)]) | Just (isLoad, bits, sgn) <- ldst mn ->
      if isLoad then load rt bits sgn m else store rt bits m
  (Mn.Ldrd, [C.Reg r1, C.Reg r2, m]) -> memAccess m (\a -> loads (baseOf m) [(r1, a), (r2, Bin Add a (k32 4))])
  (Mn.Strd, [C.Reg r1, C.Reg r2, m]) -> memAccess m (\a -> [Store a (rE r1), Store (Bin Add a (k32 4)) (rE r2)])
  (Mn.Push, [C.RegList rs]) ->
      let n = toInteger (length rs) in
      Set sp (Bin Sub (RegE sp) (k32 (4 * n)))
        : [Store (Bin Add (RegE sp) (k32 (4 * i))) (pushed n x) | (i, x) <- zip [0 ..] rs]
  (Mn.Pop, [C.RegList rs]) -> popRegs rs
  (mn, [C.Reg b, C.RegList rs]) | Just (isLoad, first, after) <- lookup mn (blocks (toInteger (length rs))) ->
      multi isLoad b rs first after

  -- control flow ----------------------------------------------------------
  (Mn.B, [C.Addr t]) -> case dCond d of
      Just c  -> [IfGoto (condition c) t]
      Nothing -> [Goto t]
  (Mn.Cbz, [C.Reg rn, C.Addr t])  -> [IfGoto (Rel Eq (rE rn) (k32 0)) t]
  (Mn.Cbnz, [C.Reg rn, C.Addr t]) -> [IfGoto (Rel Ne (rE rn) (k32 0)) t]
  (Mn.Bl, [C.Addr t])  -> [Call (k32 (toInteger t)) std [] []]
  -- (from A32 to Thumb; the other way has no address in Thumb's terms)
  (Mn.Blx, [C.Addr t]) | not (atThumb at) -> [Call (k32 (toInteger t + 1)) std [] []]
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
  (Mn.Cpsid, ops) -> concat [ [Intrinsic ("__disable_" ++ n ++ "()"), Set r (Unk "1?")] | (r, n) <- masks ops ]
  (Mn.Cpsie, ops) -> concat [ [Intrinsic ("__enable_" ++ n ++ "()"), Set r (Unk "0?")] | (r, n) <- masks ops ]
  -- (a name that is not in the register file would be a variable nothing
  -- sets: the decoder prints others, and numbers that name no register)
  (Mn.Mrs, [C.Reg rd, C.Raw sr])
    | sr `elem` controls ++ readOnly -> [Set (r32 rd) (rE sr)]
    | otherwise -> [Todo (Mn.mnText Mn.Mrs ++ " " ++ sr) (opReads (dOps d)), Set (r32 rd) (Unk sr)]
  (Mn.Msr, [C.Raw sr, C.Reg rn])
    | sr `elem` controls -> [Set (r32 sr) (rE rn)]
    -- (N, Z, C and V from bits 31 to 28; the sticky Q flag is not modelled)
    | sr == "apsr_nzcvq" -> [Set ccCS (bitOf (rE rn) 29), Set ccVS (bitOf (rE rn) 28)] ++ flagsOf (bitOf (rE rn) 30) (bitOf (rE rn) 31)
    | otherwise -> Todo (Mn.mnText Mn.Msr ++ " " ++ sr) (opReads (dOps d)) : [ Set f (Unk sr) | "psr" `isInfixOf` sr, f <- flagRegs ]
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

  -- what A32 has beside (see "Disasm.ISA.Thumb2.Mn") ----------------------
  (Mn.Rsc, [C.Reg rd, C.Reg rn, o]) -> withCarry rd (val o) (rE rn) True
  (Mn.Umaal, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) ->
      long lo hi (Bin Add (Bin Add (Bin Mul (ZExt (rE rn)) (ZExt (rE rm))) (ZExt (rE lo))) (ZExt (rE hi)))
  (Mn.Sxtab, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (Bin Add (rE rn) (sextBits 8 (val o)))]
  (Mn.Sxtah, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (Bin Add (rE rn) (sextBits 16 (val o)))]
  (Mn.Uxtab, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (Bin Add (rE rn) (Bin And (val o) (k32 0xFF)))]
  (Mn.Uxtah, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (Bin Add (rE rn) (Bin And (val o) (k32 0xFFFF)))]
  -- (two halves at once)
  (Mn.Sxtb16, [C.Reg rd, o]) -> [Set (r32 rd) (halves (k32 0) (k32 0) (sextBits 8) (val o))]
  (Mn.Uxtb16, [C.Reg rd, o]) -> [Set (r32 rd) (halves (k32 0) (k32 0) (\v -> Bin And v (k32 0xFF)) (val o))]
  (Mn.Sxtab16, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (halves (rE rn) (Shift Shr (rE rn) (k32 16)) (sextBits 8) (val o))]
  (Mn.Uxtab16, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (halves (rE rn) (Shift Shr (rE rn) (k32 16)) (\v -> Bin And v (k32 0xFF)) (val o))]
  (Mn.Pkhbt, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (Bin Or (Bin And (rE rn) (k32 0xFFFF)) (Bin And (val o) (k32 0xFFFF0000)))]
  (Mn.Pkhtb, [C.Reg rd, C.Reg rn, o]) -> [Set (r32 rd) (Bin Or (Bin And (rE rn) (k32 0xFFFF0000)) (Bin And (val o) (k32 0xFFFF)))]
  -- products of halves (the sticky Q flag that some set is not modelled)
  (mn, [C.Reg rd, C.Reg rn, C.Reg rm]) | Just (x, y) <- lookup mn halfMuls ->
      [Set (r32 rd) (Bin Mul (half x (rE rn)) (half y (rE rm)))]
  (mn, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) | Just (x, y) <- lookup mn halfMlas ->
      [Set (r32 rd) (Bin Add (Bin Mul (half x (rE rn)) (half y (rE rm))) (rE ra))]
  (mn, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) | Just (x, y) <- lookup mn halfMlals ->
      long lo hi (Bin Add (pair lo hi) (SExt (Bin Mul (half x (rE rn)) (half y (rE rm)))))
  (Mn.Smulwb, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (byWord rn (half False (rE rm)))]
  (Mn.Smulwt, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (byWord rn (half True (rE rm)))]
  (Mn.Smlawb, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> [Set (r32 rd) (Bin Add (byWord rn (half False (rE rm))) (rE ra))]
  (Mn.Smlawt, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> [Set (r32 rd) (Bin Add (byWord rn (half True (rE rm))) (rE ra))]
  -- two products of halves, added or subtracted
  (mn, [C.Reg rd, C.Reg rn, C.Reg rm]) | Just (x, sub) <- lookup mn duals ->
      let (p, q) = dual x rn rm in [Set (r32 rd) (Bin (if sub then Sub else Add) p q)]
  (mn, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) | Just (x, sub) <- lookup mn dualAccs ->
      let (p, q) = dual x rn rm in [Set (r32 rd) (Bin Add (Bin (if sub then Sub else Add) p q) (rE ra))]
  (mn, [C.Reg lo, C.Reg hi, C.Reg rn, C.Reg rm]) | Just (x, sub) <- lookup mn dualLongs ->
      let (p, q) = dual x rn rm
      in long lo hi (Bin (if sub then Sub else Add) (Bin Add (pair lo hi) (SExt p)) (SExt q))
  -- the high word of a product (rounded: + 0x80000000 first)
  (mn, [C.Reg rd, C.Reg rn, C.Reg rm]) | Just r <- lookup mn [(Mn.Smmul, False), (Mn.Smmulr, True)] ->
      [Set (r32 rd) (highWord (rounding r (product64 rn rm)))]
  (mn, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) | Just (r, sub) <- lookup mn mostSig ->
      [Set (r32 rd) (highWord (rounding r (Bin (if sub then Sub else Add) (Shift Shl (ZExt (rE ra)) (k32 32)) (product64 rn rm))))]
  -- saturating (the Q flag not modelled)
  (Mn.Qadd, [C.Reg rd, C.Reg rm, C.Reg rn]) -> [Set (r32 rd) (sat32 (Bin Add (SExt (rE rm)) (SExt (rE rn))))]
  (Mn.Qsub, [C.Reg rd, C.Reg rm, C.Reg rn]) -> [Set (r32 rd) (sat32 (Bin Sub (SExt (rE rm)) (SExt (rE rn))))]
  (Mn.Qdadd, [C.Reg rd, C.Reg rm, C.Reg rn]) -> [Set (r32 rd) (sat32 (Bin Add (SExt (rE rm)) (SExt (doubled rn))))]
  (Mn.Qdsub, [C.Reg rd, C.Reg rm, C.Reg rn]) -> [Set (r32 rd) (sat32 (Bin Sub (SExt (rE rm)) (SExt (doubled rn))))]
  (Mn.Par h l, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (parallel h l (rE rn) (rE rm))]
  (Mn.Usad8, [C.Reg rd, C.Reg rn, C.Reg rm]) -> [Set (r32 rd) (sad rn rm)]
  (Mn.Usada8, [C.Reg rd, C.Reg rn, C.Reg rm, C.Reg ra]) -> [Set (r32 rd) (Bin Add (sad rn rm) (rE ra))]
  _ -> todo
  where
    todo = [Todo (Mn.mnText (dMn d)) (opReads (dOps d))]
    rE = RegE . r32
    -- a code pointer, as a target: in Thumb, the function starts one lower
    codePtr e = if atThumb at then Bin And e (k32 0xFFFFFFFE) else e
    thumbPtr rm = codePtr (rE rm)
    pcAlign = toInteger (atPc at .&. complement3)
    -- a register that an offset is added to: for pc, its word
    base b = if b == "pc" then k32 pcAlign else rE b
    complement3 = fromIntegral (mask32 `xor` 3)

    -- operand value
    val :: C.Operand -> E
    val o = case o of
      C.Reg "pc"      -> k32 (toInteger (atPc at))
      C.Reg x         -> rE x
      C.Imm n         -> k32 n
      C.Shifted x k n -> shiftByImm k (val (C.Reg x)) n
      _               -> Unk "?"

    -- flag-setting write: the S suffix (16-bit forms only outside IT)
    setsFlags = case dFlags d of { S -> True; S16 -> flagsOk; NoS -> False }
    setF rd e mc
      | setsFlags = carryFrom mc ++ Set (r32 rd) e : resultFlags (rE rd)
      | otherwise = [Set (r32 rd) e]
    carryFrom mc = [ Set ccCS c | Just c <- [mc] ]

    -- the carry an operand's own shift leaves (Nothing: unchanged)
    carryOf :: C.Operand -> Maybe B
    carryOf o = case o of
      C.Shifted x k n -> Just (case k of
        "lsl" -> bitOf (rE x) (32 - n)
        "asr" -> bitOf (rE x) (min 31 (n - 1))
        "lsr" -> bitOf (rE x) (n - 1)
        "ror" -> bitOf (rE x) (n - 1)
        _     -> bitOf (rE x) 0)
      -- a constant encoded as a rotated byte leaves its top bit
      C.Imm n0 | n > 0xFF, n `div` lowest n <= 0xFF -> Just (cnst (n `div` 0x80000000))
        where n = n0 .&. mask32
      _ -> Nothing
    lowest n = n .&. negate n
    -- An rrx operand takes in the carry the instruction may then change, so
    -- it has its value before anything else happens.
    rotated = [ Set rrxValue (rrx (rE x)) | C.Shifted x k _ <- dOps d, k `notElem` ["lsl", "lsr", "asr", "ror"] ]
    -- a logical result e of operand o, written to a register or only tested
    logic rd o e = if setsFlags then logicFlags o e (Just (r32 rd)) else [Set (r32 rd) e]
    logicFlags o e dest = carryFrom (carryOf o) ++ maybe (resultFlags e) (\r -> Set r e : resultFlags (RegE r)) dest

    binop :: Mn.Mn -> Maybe (E -> E -> E)
    binop mn = lookup mn
      [ (Mn.Add, Bin Add), (Mn.Sub, Bin Sub), (Mn.And, Bin And), (Mn.Orr, Bin Or)
      , (Mn.Eor, Bin Xor), (Mn.Bic, \a b -> Bin And a (Bin Xor b (k32 mask32)))
      , (Mn.Orn, \a b -> Bin Or a (Bin Xor b (k32 mask32))), (Mn.Rsb, \a b -> Bin Sub b a) ]
    arith mn rd e a o
      | rd == "pc"  = todo ++ [Ret]
      | not setsFlags = [Set r e]
      | mn == Mn.Add = addFlags a b ++ [Set r e] ++ resultZN (RegE r)
      | mn == Mn.Sub = subFlags a b ++ [Set r e] ++ resultZN (RegE r)
      | mn == Mn.Rsb = subFlags b a ++ [Set r e] ++ resultZN (RegE r)
      | otherwise   = logicFlags o e (Just r)
      where r = r32 rd
            b = val o

    -- a + b + C, and a - b - !C (which is a + ~b + C)
    withCarry rd a b0 subtracts
      | not setsFlags = [Set (r32 rd) (if subtracts then Bin Sub (Bin Sub a b0) (ZExt (Not c)) else Bin Add (Bin Add a b) (ZExt c))]
      | otherwise =
          [ Set tmp (Bin Add (Bin Add (ZExt a) (ZExt b)) (ZExt c))
          , Set ccLT less
          , Set ccVS (negative (Bin And (Bin Xor a s) (Bin Xor b s)))
          , Set ccCS (Trunc (Shift Shr (RegE tmp) (k32 32)))
          , Set (r32 rd) s ]
          ++ resultZN (rE rd)
          ++ [ Set ccHI (Logic LAnd (RegE ccCS) (Not (isZero (rE rd)))), Set ccLE (Logic LOr (isZero (rE rd)) (RegE ccLT)) ]
      where
        c = RegE ccCS
        b = if subtracts then Bin Xor b0 (k32 mask32) else b0
        s = Trunc (RegE tmp)
        less | subtracts = Rel Lt (SExt a :: Expr 'W64) (Bin Add (SExt b0) (ZExt (Not c)))
             | otherwise = Rel Lt (Bin Add (Bin Add (SExt a) (SExt b)) (ZExt c) :: Expr 'W64) (cnst 0)

    -- a shift by the low byte of a register: a count of 0 leaves C
    shifts = [Mn.Lsl, Mn.Lsr, Mn.Asr, Mn.Ror]
    shiftBy sh rd rm rs = let (value, c) = shiftByReg sh (rE rm) (rE rs) in setF rd value (Just c)

    -- what PUSH stores of a register: sp as it was before (A32's STMDB sp!
    -- may store it: GCC's __aeabi_uldivmod passes where the remainder goes so)
    pushed n x = if x == "sp" then Bin Add (RegE sp) (k32 (4 * n)) else val (C.Reg x)

    -- (A32's long products may set N and Z, from all 64 bits)
    long lo hi e = [Set tmp e, Set (r32 lo) (Trunc (RegE tmp)), Set (r32 hi) (Trunc (Shift Shr (RegE tmp) (k32 32)))]
                   ++ (if setsFlags then flagsOf (Rel Eq (RegE tmp) (cnst 0)) (negative (RegE tmp)) else [])
    pair :: String -> String -> Expr 'W64
    pair lo hi = Bin Or (Shift Shl (ZExt (rE hi)) (k32 32)) (ZExt (rE lo))

    -- the bottom (False) or top half of a value, signed
    half :: Bool -> E -> E
    half top v = if top then Shift Sar v (k32 16) else sextBits 16 v
    halfMuls = [ (Mn.Smulbb, (False, False)), (Mn.Smulbt, (False, True)), (Mn.Smultb, (True, False)), (Mn.Smultt, (True, True)) ]
    halfMlas = [ (Mn.Smlabb, (False, False)), (Mn.Smlabt, (False, True)), (Mn.Smlatb, (True, False)), (Mn.Smlatt, (True, True)) ]
    halfMlals = [ (Mn.Smlalbb, (False, False)), (Mn.Smlalbt, (False, True)), (Mn.Smlaltb, (True, False)), (Mn.Smlaltt, (True, True)) ]
    -- a word by a half: the top 32 of the 48-bit product
    byWord rn h = Trunc (Shift Sar (Bin Mul (SExt (rE rn)) (SExt h) :: Expr 'W64) (k32 16))
    -- the products of the bottom halves and of the top ones; x: rm's halves swapped
    dual x rn rm = let m = if x then ror (rE rm) (k32 16) else rE rm
                   in (Bin Mul (half False (rE rn)) (half False m), Bin Mul (half True (rE rn)) (half True m))
    duals = [ (Mn.Smuad, (False, False)), (Mn.Smuadx, (True, False)), (Mn.Smusd, (False, True)), (Mn.Smusdx, (True, True)) ]
    dualAccs = [ (Mn.Smlad, (False, False)), (Mn.Smladx, (True, False)), (Mn.Smlsd, (False, True)), (Mn.Smlsdx, (True, True)) ]
    dualLongs = [ (Mn.Smlald, (False, False)), (Mn.Smlaldx, (True, False)), (Mn.Smlsld, (False, True)), (Mn.Smlsldx, (True, True)) ]
    mostSig = [ (Mn.Smmla, (False, False)), (Mn.Smmlar, (True, False)), (Mn.Smmls, (False, True)), (Mn.Smmlsr, (True, True)) ]
    product64 :: String -> String -> Expr 'W64
    product64 rn rm = Bin Mul (SExt (rE rn)) (SExt (rE rm))
    rounding r e = if r then Bin Add e (cnst 0x80000000) else e
    highWord :: Expr 'W64 -> E
    highWord e = Trunc (Shift Shr e (k32 32))
    sat32 :: Expr 'W64 -> E
    sat32 v = Trunc (Sel (Rel Lt v (cnst (negate (2 ^ (31 :: Int))))) (cnst (negate (2 ^ (31 :: Int))))
                         (Sel (Rel Gt v (cnst (2 ^ (31 :: Int) - 1))) (cnst (2 ^ (31 :: Int) - 1)) v))
    doubled rn = sat32 (Bin Add (SExt (rE rn)) (SExt (rE rn)))
    -- the sum of the differences of the four bytes
    sad rn rm = foldl1 (Bin Add) [ let a = byteAt (rE rn) i; b = byteAt (rE rm) i
                                   in Sel (Rel UGe a b) (Bin Sub a b) (Bin Sub b a) | i <- [0 .. 3] ]
    byteAt v i = Bin And (Shift Shr v (k32 (8 * i))) (k32 0xFF)
    -- each half: its base plus what f makes of the byte at its bottom
    halves lo hi f v = Bin Or (Bin And (Bin Add lo (f v)) (k32 0xFFFF))
                              (Shift Shl (Bin Add hi (f (Shift Shr v (k32 16)))) (k32 16))

    byteTo v i j = Shift Shl (Bin And (Shift Shr v (k32 (8 * i))) (k32 0xFF)) (k32 (8 * j))
    swapBits n m v = Bin Or (Bin And (Shift Shr v (k32 n)) (k32 m)) (Shift Shl (Bin And v (k32 m)) (k32 n))
    clamp lo hi v = Sel (Rel Lt v (k32 lo)) (k32 lo) (Sel (Rel Gt v (k32 hi)) (k32 hi) v)
    satShift v ops = case ops of
      [] -> Just v
      [C.Raw t] | ("lsl", ' ' : '#' : n) <- splitAt 3 t -> Just (Shift Shl v (k32 (read n)))
                | ("asr", ' ' : '#' : n) <- splitAt 3 t -> Just (Shift Sar v (k32 (read n)))
      _ -> Nothing

    -- Loads into several registers happen at once: the one that holds the
    -- address is written last.
    loads b ras = [ Set (r32 x) (MemE a) | (x, a) <- filter ((/= b) . fst) ras ++ filter ((== b) . fst) ras ]
    baseOf m = case m of { C.Mem b _ _ -> b; _ -> "" }

    ldst :: Mn.Mn -> Maybe (Bool, Int, Bool)
    ldst mn = lookup mn
      [ (Mn.Ldr, (True, 32, False)), (Mn.Ldrb, (True, 8, False)), (Mn.Ldrh, (True, 16, False))
      , (Mn.Ldrsb, (True, 8, True)), (Mn.Ldrsh, (True, 16, True))
      , (Mn.Str, (False, 32, False)), (Mn.Strb, (False, 8, False)), (Mn.Strh, (False, 16, False))
        -- (unprivileged: the same where a program runs)
      , (Mn.Ldrt, (True, 32, False)), (Mn.Ldrbt, (True, 8, False)), (Mn.Ldrht, (True, 16, False))
      , (Mn.Ldrsbt, (True, 8, True)), (Mn.Ldrsht, (True, 16, True))
      , (Mn.Strt, (False, 32, False)), (Mn.Strbt, (False, 8, False)), (Mn.Strht, (False, 16, False)) ]

    load rt bits sgn m
      | C.Mem "pc" _ _ <- m, Just v <- lit = [Set (r32 rt) (k32 (if sgn then sextI bits v else v))]
      | rt == "pc", C.Mem "sp" (ImmOff False 4) PostIndex <- m = popRegs ["pc"]
      | rt == "pc", C.Mem _ (RegOff rm 2) Offset <- m, not (null cases) = [Switch (rE rm) cases]
      -- (a jump through a pointer, as bx is)
      | rt == "pc", C.Mem _ _ mode <- m, mode /= PostIndex = memAccess m $ \a -> [Call (codePtr (MemE a)) std [] [], Ret]
      | rt == "pc" = todo ++ [Ret]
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
        let o = case off of
                  NoOff         -> k32 0
                  ImmOff neg n  -> k32 (if neg then negate n else n)
                  RegOff x 0    -> rE x
                  RegOff x s    -> Shift Shl (rE x) (k32 s)
        in case mode of
             Offset    -> k (Bin Add (base b) o)
             PreIndex  -> Set (r32 b) (Bin Add (base b) o) : k (rE b)
             -- (an index register the load writes (A32) is added as it was
             -- before: the base is written back first, and the access is
             -- at what it was)
             PostIndex | RegOff _ _ <- off -> Set (r32 b) (Bin Add (base b) o) : k (Bin Sub (rE b) o)
                       | otherwise -> k (base b) ++ [Set (r32 b) (Bin Add (base b) o)]
      _ -> todo

    popRegs rs =
      let n = toInteger (length rs)
          loads = [Set (r32 x) (MemE (Bin Add (RegE sp) (k32 (4 * i)))) | (i, x) <- zip [0 ..] rs, x /= "pc"]
      in loads ++ [Set sp (Bin Add (RegE sp) (k32 (4 * n)))] ++ [Ret | "pc" `elem` rs]

    -- LDM/STM of n registers: load?, where the lowest register is from
    -- the base, and the base after it ("rN!" = writeback)
    blocks n =
      [ (Mn.Ldm, (True, 0, 4 * n)), (Mn.Stm, (False, 0, 4 * n))
      , (Mn.Ldmdb, (True, -4 * n, -4 * n)), (Mn.Stmdb, (False, -4 * n, -4 * n))
      , (Mn.Ldmib, (True, 4, 4 * n)), (Mn.Stmib, (False, 4, 4 * n))
      , (Mn.Ldmda, (True, 4 - 4 * n, -4 * n)), (Mn.Stmda, (False, 4 - 4 * n, -4 * n)) ]
    -- (a pc stored is what it reads; one loaded is a jump, not lifted)
    multi isLoad b0 rs first after =
      let (b, wb) = splitWb b0
          at' = [ (x, Bin Add (rE b) (k32 (first + 4 * i))) | (i, x) <- zip [0 ..] rs ]
          acc = if isLoad then loads b at' else [ Store a (val (C.Reg x)) | (x, a) <- at' ]
      in if isLoad && "pc" `elem` rs then todo ++ [Ret]
         else acc ++ [Set (r32 b) (if after < 0 then Bin Sub (rE b) (k32 (negate after)) else Bin Add (rE b) (k32 after)) | wb]

-- | The start of a replacement whose callers keep caller-save registers
-- across the call: it saves them, calls the function and puts them back. And
-- its name. (r12 holds the flags; lr comes back as it was in any case.)
keeping :: [String] -> String -> ([String], String)
keeping [] f = ([], f)
keeping rs f = (ls, k)
  where
    k = "kept_" ++ f
    flags = any ("cc." `isPrefixOf`) rs
    saved = [ r | r <- ["r0", "r1", "r2", "r3", "r12"], r `elem` rs || (flags && r == "r12") ] ++ ["lr"]
    list = "{" ++ intercalate ", " saved ++ "}"
    pad = odd (length saved)
    ls = [".section .text." ++ k ++ ",\"ax\",%progbits", ".globl " ++ k, ".type " ++ k ++ ",%function", k ++ ":"]
         ++ [ "mrs r12, apsr" | flags ] ++ ["push " ++ list] ++ [ "sub sp, sp, #4" | pad ]
         ++ ["bl " ++ f] ++ [ "add sp, sp, #4" | pad ] ++ ["pop " ++ list] ++ [ "msr apsr_nzcvq, r12" | flags ] ++ ["bx lr"]

-- | Can 'keeping' keep them?
keepable :: [String] -> Bool
keepable rs = all (\r -> r `elem` ["r0", "r1", "r2", "r3", "r12", "lr"] || "cc." `isPrefixOf` r) rs
              && not ("r12" `elem` rs && any ("cc." `isPrefixOf`) rs)
