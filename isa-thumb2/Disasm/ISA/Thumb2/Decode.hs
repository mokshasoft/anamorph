-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | ARMv7-M Thumb / Thumb-2 instruction decoding (Cortex-M3), following
-- the decode tables of the ARMv7-M Architecture Reference Manual (A5).
--
-- 'decode' turns one or two halfwords into a 'D': base mnemonic, how the
-- flag-setting suffix and condition apply, whether the assembler would
-- write @.w@, and structured operands. Spelling follows the unified
-- assembler syntax as LLVM/capstone prints it, so a listing can be
-- checked line by line against capstone.
--
-- Encodings that are UNDEFINED on ARMv7-M return 'Nothing'; the caller
-- emits a one-halfword placeholder and resynchronises. Coprocessor
-- encodings are decoded (capstone does, and a 32-bit encoding is 32 bits
-- long either way) but marked: a Cortex-M3 has no coprocessor and faults.
module Disasm.ISA.Thumb2.Decode
  ( D(..)
  , Flags(..)
  , decode
  , is32
  , regName
  , condName
  ) where

import           Data.Bits ((.&.), (.|.), shiftL, shiftR, testBit, xor)
import           Data.Word (Word16, Word32, Word64)
import           Disasm.Core
  ( MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Operand(Addr, Imm, Mem, Raw, Reg, RegList, Shifted)
  )
import qualified Disasm.ISA.Thumb2.Mn as Mn

-- | How the @s@ suffix applies.
data Flags
  = NoS          -- ^ never
  | S            -- ^ always (32-bit with S=1)
  | S16          -- ^ 16-bit data processing: sets flags outside an IT block only
  deriving (Eq, Show)

data D = D
  { dMn    :: !Mn.Mn         -- ^ base mnemonic, e.g. 'Mn.Add', 'Mn.Ldrb'
  , dFlags :: !Flags
  , dWide  :: !Bool          -- ^ print ".w"
  , dCond  :: !(Maybe Int)   -- ^ explicit condition (conditional branch)
  , dOps   :: ![Operand]
  , dLen   :: !Int           -- ^ bytes (2 or 4)
  , dNote  :: !(Maybe String)
  } deriving (Show)

-- | Does this first halfword start a 32-bit instruction?
is32 :: Word16 -> Bool
is32 hw = (hw `shiftR` 11) >= 0x1D

regName :: Int -> String
regName n = case n of
  10 -> "sl"; 11 -> "fp"; 12 -> "ip"; 13 -> "sp"; 14 -> "lr"; 15 -> "pc"
  9  -> "sb"
  _  -> 'r' : show n

condName :: Int -> String
condName c = ["eq","ne","hs","lo","mi","pl","vs","vc","hi","ls","ge","lt","gt","le","",""] !! (c .&. 15)

-- | Decode at address @addr@ (byte address of the first halfword).
decode :: Word64 -> Word16 -> Maybe Word16 -> Maybe D
decode addr hw1 mhw2
  | is32 hw1  = mhw2 >>= decode32 addr hw1
  | otherwise = decode16 addr hw1

-- ---------------------------------------------------------------------------
-- helpers

bits :: (Integral a) => a -> Int -> Int -> Int
bits x hi lo = (fromIntegral x `shiftR` lo) .&. ((1 `shiftL` (hi - lo + 1)) - 1)

bit :: (Integral a) => a -> Int -> Bool
bit x n = testBit (fromIntegral x :: Int) n

r :: Int -> Operand
r = Reg . regName

imm :: Int -> Operand
imm = Imm . fromIntegral

d16, d32 :: Mn.Mn -> Flags -> [Operand] -> Maybe D
d16 mn fl ops = Just (D mn fl False Nothing ops 2 Nothing)
d32 mn fl ops = Just (D mn fl False Nothing ops 4 Nothing)

wide :: Maybe D -> Maybe D
wide = fmap (\d -> d { dWide = True })

note :: String -> Maybe D -> Maybe D
note n = fmap (\d -> d { dNote = Just n })

signExt :: Int -> Int -> Int
signExt nbits v = if testBit v (nbits - 1) then v - (1 `shiftL` nbits) else v

target :: Word64 -> Int -> Operand
target addr off = Addr (fromIntegral ((fromIntegral addr + 4 + fromIntegral off :: Integer) .&. 0xFFFFFFFF))

regList :: Int -> [String]
regList m = [regName i | i <- [0 .. 15], testBit m i]

memImm :: Int -> Int -> Operand
memImm rn o = Mem (regName rn) (if o == 0 then NoOff else ImmOff False (fromIntegral o)) Offset

-- | ARMv7-M ThumbExpandImm.
thumbExpandImm :: Int -> Integer
thumbExpandImm i12
  | bits i12 11 10 == 0 =
      let b = fromIntegral (i12 .&. 0xFF) :: Integer
      in case bits i12 9 8 of
           0 -> b
           1 -> b * 0x00010001
           2 -> b * 0x01000100
           _ -> b * 0x01010101
  | otherwise =
      let unrot = fromIntegral (0x80 .|. (i12 .&. 0x7F)) :: Word32
          rot   = bits i12 11 7
      in fromIntegral ((unrot `shiftR` rot) .|. (unrot `shiftL` (32 - rot)))

-- | Immediate-shift operand (DecodeImmShift) on register m.
shiftedReg :: Int -> Int -> Int -> Operand
shiftedReg m ty amt = case (ty, amt) of
  (0, 0) -> r m
  (0, n) -> Shifted (regName m) "lsl" (fromIntegral n)
  (1, n) -> Shifted (regName m) "lsr" (fromIntegral (if n == 0 then 32 else n))
  (2, n) -> Shifted (regName m) "asr" (fromIntegral (if n == 0 then 32 else n))
  (_, 0) -> Shifted (regName m) "rrx" 0
  (_, n) -> Shifted (regName m) "ror" (fromIntegral n)

-- ---------------------------------------------------------------------------
-- 16-bit

decode16 :: Word64 -> Word16 -> Maybe D
decode16 addr hw = case bits hw 15 10 of
  op | op < 0x10 -> shiftAddSubMovCmp
  0x10 -> dataProc
  0x11 -> specialBx
  op | op == 0x12 || op == 0x13 ->     -- literal: capstone keeps "#0"
         d16 Mn.Ldr NoS [r (bits hw 10 8), Mem "pc" (ImmOff False (fromIntegral (bits hw 7 0 * 4))) Offset]
  op | op >= 0x14 && op <= 0x17 -> loadStoreReg
  op | op >= 0x18 && op <= 0x1F -> loadStoreImm Mn.Str Mn.Ldr 4
  op | op >= 0x20 && op <= 0x23 -> loadStoreImm Mn.Strh Mn.Ldrh 2
  op | op >= 0x24 && op <= 0x27 ->
         d16 (if bit hw 11 then Mn.Ldr else Mn.Str) NoS
             [r (bits hw 10 8), memImm 13 (bits hw 7 0 * 4)]
  op | op == 0x28 || op == 0x29 -> d16 Mn.Adr NoS [r (bits hw 10 8), imm (bits hw 7 0 * 4)]
  op | op == 0x2A || op == 0x2B -> d16 Mn.Add NoS [r (bits hw 10 8), r 13, imm (bits hw 7 0 * 4)]
  op | op >= 0x2C && op <= 0x2F -> misc
  op | (op == 0x30 || op == 0x31 || op == 0x32 || op == 0x33) && bits hw 7 0 == 0 -> Nothing
  op | op == 0x30 || op == 0x31 ->
         d16 Mn.Stm NoS [Reg (regName (bits hw 10 8) ++ "!"), RegList (regList (bits hw 7 0))]
  op | op == 0x32 || op == 0x33 ->
         let n = bits hw 10 8; l = bits hw 7 0
             base = if testBit l n then regName n else regName n ++ "!"
         in d16 Mn.Ldm NoS [Reg base, RegList (regList l)]
  op | op >= 0x34 && op <= 0x37 -> condBranch
  op | op == 0x38 || op == 0x39 -> d16 Mn.B NoS [target addr (signExt 12 (bits hw 10 0 * 2))]
  _ -> Nothing
  where
    rd = bits hw 2 0; rn3 = bits hw 5 3; rm6 = bits hw 8 6

    shiftAddSubMovCmp = case bits hw 13 11 of
      0 | bits hw 10 6 == 0 -> d16 Mn.Mov S16 [r rd, r rn3]
        | otherwise         -> d16 Mn.Lsl S16 [r rd, r rn3, imm (bits hw 10 6)]
      1 -> d16 Mn.Lsr S16 [r rd, r rn3, imm (sh32 (bits hw 10 6))]
      2 -> d16 Mn.Asr S16 [r rd, r rn3, imm (sh32 (bits hw 10 6))]
      3 -> case bits hw 10 9 of
             0 -> d16 Mn.Add S16 [r rd, r rn3, r rm6]
             1 -> d16 Mn.Sub S16 [r rd, r rn3, r rm6]
             2 -> d16 Mn.Add S16 [r rd, r rn3, imm rm6]
             _ -> d16 Mn.Sub S16 [r rd, r rn3, imm rm6]
      4 -> d16 Mn.Mov S16 [r (bits hw 10 8), imm (bits hw 7 0)]
      5 -> d16 Mn.Cmp NoS [r (bits hw 10 8), imm (bits hw 7 0)]
      6 -> d16 Mn.Add S16 [r (bits hw 10 8), imm (bits hw 7 0)]
      _ -> d16 Mn.Sub S16 [r (bits hw 10 8), imm (bits hw 7 0)]
    sh32 n = if n == 0 then 32 else n

    dataProc =
      let two mn = d16 mn S16 [r rd, r rn3]
      in case bits hw 9 6 of
           0x0 -> two Mn.And;  0x1 -> two Mn.Eor; 0x2 -> two Mn.Lsl; 0x3 -> two Mn.Lsr
           0x4 -> two Mn.Asr;  0x5 -> two Mn.Adc; 0x6 -> two Mn.Sbc; 0x7 -> two Mn.Ror
           0x8 -> d16 Mn.Tst NoS [r rd, r rn3]
           0x9 -> d16 Mn.Rsb S16 [r rd, r rn3, imm 0]
           0xA -> d16 Mn.Cmp NoS [r rd, r rn3]
           0xB -> d16 Mn.Cmn NoS [r rd, r rn3]
           0xC -> two Mn.Orr
           0xD -> d16 Mn.Mul S16 [r rd, r rn3, r rd]
           0xE -> two Mn.Bic
           _   -> two Mn.Mvn

    specialBx =
      let dn = (if bit hw 7 then 8 else 0) + rd
          m  = bits hw 6 3
      in case bits hw 9 8 of
           0 -> d16 Mn.Add NoS [r dn, r m]
           1 -> d16 Mn.Cmp NoS [r dn, r m]
           2 -> d16 Mn.Mov NoS [r dn, r m]
           _ | bit hw 7  -> d16 Mn.Blx NoS [r m]
             | otherwise -> d16 Mn.Bx NoS [r m]

    loadStoreReg =
      let mn = [Mn.Str,Mn.Strh,Mn.Strb,Mn.Ldrsb,Mn.Ldr,Mn.Ldrh,Mn.Ldrb,Mn.Ldrsh] !! bits hw 11 9
      in d16 mn NoS [r rd, Mem (regName rn3) (RegOff (regName rm6) 0) Offset]

    loadStoreImm st ld scale = do
      let base = if bit hw 11 then ld else st
      mn <- if byte then Mn.byteForm base else Just base
      d16 mn NoS [r rd, memImm rn3 (bits hw 10 6 * (if byte then 1 else scale))]
      where byte = bits hw 15 12 == 7                         -- 0111x: byte

    misc = case bits hw 11 8 of
      0x0 -> d16 (if bit hw 7 then Mn.Sub else Mn.Add) NoS [r 13, imm (bits hw 6 0 * 4)]
      0x2 -> d16 ([Mn.Sxth,Mn.Sxtb,Mn.Uxth,Mn.Uxtb] !! bits hw 7 6) NoS [r rd, r rn3]
      0x4 -> d16 Mn.Push NoS [RegList (regList (bits hw 7 0))]
      0x5 -> d16 Mn.Push NoS [RegList (regList (bits hw 7 0 .|. 0x4000))]
      0xC -> d16 Mn.Pop NoS [RegList (regList (bits hw 7 0))]
      0xD -> d16 Mn.Pop NoS [RegList (regList (bits hw 7 0 .|. 0x8000))]
      0x6 | bits hw 7 5 == 3 ->
              d16 (if bit hw 4 then Mn.Cpsid else Mn.Cpsie) NoS
                  [Raw (concat [c | (i, c) <- [(2,"a"),(1,"i"),(0,"f")], bit hw i])]
      0xA -> case bits hw 7 6 of
               0 -> d16 Mn.Rev NoS [r rd, r rn3]
               1 -> d16 Mn.Rev16 NoS [r rd, r rn3]
               3 -> d16 Mn.Revsh NoS [r rd, r rn3]
               _ -> Nothing
      0xE -> d16 Mn.Bkpt NoS [imm (bits hw 7 0)]
      0xF | bits hw 3 0 /= 0 -> itInsn
          | otherwise -> case bits hw 7 4 of
              0 -> d16 Mn.Nop NoS []
              1 -> d16 Mn.Yield NoS []
              2 -> d16 Mn.Wfe NoS []
              3 -> d16 Mn.Wfi NoS []
              4 -> d16 Mn.Sev NoS []
              _ -> Nothing
      x | x `elem` [1, 3, 9, 0xB] ->              -- CBZ / CBNZ
            let off = (if bit hw 9 then 64 else 0) + bits hw 7 3 * 2
            in d16 (if bit hw 11 then Mn.Cbnz else Mn.Cbz) NoS [r rd, target addr off]
      _ -> Nothing

    itInsn =
      let fc = bits hw 7 4; mask = bits hw 3 0
          n  = 4 - length (takeWhile (not . testBit mask) [0 .. 3])
          letters = [ if testBit mask (4 - i) == testBit fc 0 then 't' else 'e' | i <- [1 .. n - 1] ]
      in d16 (Mn.It letters) NoS [Raw (condName fc)]

    condBranch = case bits hw 11 8 of
      0xE -> d16 Mn.Udf NoS [imm (bits hw 7 0)]
      0xF -> d16 Mn.Svc NoS [imm (bits hw 7 0)]
      c   -> fmap (\d -> d { dCond = Just c })
                  (d16 Mn.B NoS [target addr (signExt 9 (bits hw 7 0 * 2))])

-- ---------------------------------------------------------------------------
-- 32-bit

decode32 :: Word64 -> Word16 -> Word16 -> Maybe D
decode32 addr hw1 hw2 = case bits hw1 12 11 of
  1 | not (bit hw1 10), not (bit hw1 9), not (bit hw1 6) -> ldmStm
    | not (bit hw1 10), not (bit hw1 9)                  -> dualExclTable
    | not (bit hw1 10)                                   -> dpShiftedReg
    | otherwise                                          -> coproc
  2 | not (bit hw2 15), not (bit hw1 9) -> dpModImm
    | not (bit hw2 15)                  -> dpPlainImm
    | otherwise                         -> branchMisc
  3 | bits hw1 10 9 == 0, not (bit hw1 4) -> storeSingle
    | bits hw1 10 9 == 0, bits hw1 6 5 == 0 -> loadSize 0
    | bits hw1 10 9 == 0, bits hw1 6 5 == 1 -> loadSize 1
    | bits hw1 10 9 == 0, bits hw1 6 5 == 2 -> loadSize 2
    | bits hw1 10 8 == 2, bits hw2 15 12 == 15 -> dpRegister   -- hw2[15:12] = 1111
    | bits hw1 10 7 == 6                    -> multiply
    | bits hw1 10 7 == 7                    -> longMulDiv
    | bit hw1 10                            -> coproc
  _ -> Nothing
  where
    rn = bits hw1 3 0
    rd = bits hw2 11 8
    rt = bits hw2 15 12
    rm = bits hw2 3 0
    sBit = bit hw1 4
    fl = if sBit then S else NoS

    -- load/store multiple ------------------------------------------------
    ldmStm =
      let w = bit hw1 5; l = bit hw1 4; list = RegList (regList (fromIntegral hw2 .&. 0xDFFF))
          base = Reg (regName rn ++ (if w then "!" else ""))
      in case bits hw1 8 7 of
           1 | not l              -> wide (d32 Mn.Stm NoS [base, list])
             | w && rn == 13      -> wide (d32 Mn.Pop NoS [list])
             | otherwise          -> wide (d32 Mn.Ldm NoS [base, list])
           2 | not l && w && rn == 13 -> wide (d32 Mn.Push NoS [list])
             | not l              -> d32 Mn.Stmdb NoS [base, list]
             | otherwise          -> d32 Mn.Ldmdb NoS [base, list]
           _ -> Nothing

    -- dual / exclusive / table branch -------------------------------------
    dualExclTable =
      let op1 = bits hw1 8 7; op2 = bits hw1 5 4; op3 = bits hw2 7 4
          p = bit hw1 8; u = bit hw1 7; w = bit hw1 5
          off8 = bits hw2 7 0 * 4
          dualMem
            | p         = Mem (regName rn) (if off8 == 0 && u then NoOff else ImmOff (not u) (fromIntegral off8)) (if w then PreIndex else Offset)
            | otherwise = Mem (regName rn) (ImmOff (not u) (fromIntegral off8)) PostIndex
      in case (op1, op2) of
           (0, 0) -> d32 Mn.Strex NoS [r rd, r rt, memImm rn off8]
           -- the "(1)"/"(0)" bits of these encodings must hold, else no match
           (0, 1) | rd == 15 -> d32 Mn.Ldrex NoS [r rt, memImm rn off8]
           (1, 0) | rd == 15, op3 == 4 -> d32 Mn.Strexb NoS [r rm, r rt, memImm rn 0]
                  | rd == 15, op3 == 5 -> d32 Mn.Strexh NoS [r rm, r rt, memImm rn 0]
           (1, 1) | bits hw2 15 8 == 0xF0, op3 == 0 -> d32 Mn.Tbb NoS [Mem (regName rn) (RegOff (regName rm) 0) Offset]
                  | bits hw2 15 8 == 0xF0, op3 == 1 -> d32 Mn.Tbh NoS [Mem (regName rn) (RegOff (regName rm) 1) Offset]
                  | rd == 15, rm == 15, op3 == 4 -> d32 Mn.Ldrexb NoS [r rt, memImm rn 0]
                  | rd == 15, rm == 15, op3 == 5 -> d32 Mn.Ldrexh NoS [r rt, memImm rn 0]
           (_, _) | op1 < 2 && op2 < 2 -> Nothing
           _ | not (bit hw1 4) -> d32 Mn.Strd NoS [r rt, r rd, dualMem]
             | otherwise       -> d32 Mn.Ldrd NoS [r rt, r rd, dualMem]

    -- data processing (shifted register) ----------------------------------
    dpShiftedReg =
      let op = bits hw1 8 5
          amt = bits hw2 14 12 * 4 + bits hw2 7 6
          ty = bits hw2 5 4
          sm = shiftedReg rm ty amt
          three mn = d32 mn fl [r rd, r rn, sm]
          test mn = wide (d32 mn NoS [r rn, sm])
      in case op of
           0x0 | rd == 15 && sBit -> test Mn.Tst
               | otherwise -> wide (three Mn.And)
           0x1 -> wide (three Mn.Bic)
           0x2 | rn == 15 -> movShift amt ty
               | otherwise -> wide (three Mn.Orr)
           0x3 | rn == 15 -> wide (d32 Mn.Mvn fl [r rd, sm])
               | otherwise -> three Mn.Orn
           0x4 | rd == 15 && sBit -> test Mn.Teq
               | otherwise -> wide (three Mn.Eor)
           0x8 | rd == 15 && sBit -> test Mn.Cmn
               | otherwise -> wide (three Mn.Add)
           0xA -> wide (three Mn.Adc)
           0xB -> wide (three Mn.Sbc)
           0xD | rd == 15 && sBit -> test Mn.Cmp
               | otherwise -> wide (three Mn.Sub)
           0xE -> three Mn.Rsb
           _   -> Nothing

    movShift amt ty = case (ty, amt) of
      (0, 0) -> wide (d32 Mn.Mov fl [r rd, r rm])
      (3, 0) -> d32 Mn.Rrx fl [r rd, r rm]
      _      -> wide (d32 ([Mn.Lsl,Mn.Lsr,Mn.Asr,Mn.Ror] !! ty) fl
                          [r rd, r rm, imm (if ty `elem` [1, 2] && amt == 0 then 32 else amt)])

    -- data processing (modified immediate) --------------------------------
    dpModImm =
      let op = bits hw1 8 5
          i12 = (if bit hw1 10 then 0x800 else 0) + bits hw2 14 12 * 256 + bits hw2 7 0
          -- capstone shows the constant signed (32-bit) for arithmetic,
          -- move and compare, unsigned for the logical operations
          v = thumbExpandImm i12
          k = if op `elem` [0x2, 0x8, 0xA, 0xB, 0xD, 0xE] && (op /= 0x2 || rn == 15) && v >= 0x80000000
                then Imm (v - 0x100000000) else Imm v
          three mn = d32 mn fl [r rd, r rn, k]
          test mn = wide (d32 mn NoS [r rn, k])
      in case op of
           0x0 | rd == 15 && sBit -> test Mn.Tst
               | otherwise -> three Mn.And
           0x1 -> three Mn.Bic
           0x2 | rn == 15 -> wide (d32 Mn.Mov fl [r rd, k])
               | otherwise -> three Mn.Orr
           0x3 | rn == 15 -> d32 Mn.Mvn fl [r rd, k]
               | otherwise -> three Mn.Orn
           0x4 | rd == 15 && sBit -> test Mn.Teq
               | otherwise -> three Mn.Eor
           0x8 | rd == 15 && sBit -> test Mn.Cmn
               | otherwise -> wide (three Mn.Add)
           0xA -> three Mn.Adc
           0xB -> three Mn.Sbc
           0xD | rd == 15 && sBit -> test Mn.Cmp
               | otherwise -> wide (three Mn.Sub)
           0xE -> wide (three Mn.Rsb)
           _   -> Nothing

    -- data processing (plain binary immediate) ----------------------------
    dpPlainImm =
      let op = bits hw1 8 4
          i12 = (if bit hw1 10 then 0x800 else 0) + bits hw2 14 12 * 256 + bits hw2 7 0
          i16 = bits hw1 3 0 * 4096 + i12
          lsb = bits hw2 14 12 * 4 + bits hw2 7 6
          w5  = bits hw2 4 0
          -- A bit field's operands, lsb and width: only a field inside the
          -- register (width >= 1, lsb + width <= 32). The rest are
          -- UNPREDICTABLE (ARMv7-M ARM, A7.7: msb < lsb for BFI/BFC,
          -- lsb + width > 32 for SBFX/UBFX), so the encoding decodes as
          -- unknown, and the lifter's masks always have a width.
          field w | w >= 1 && lsb + w <= 32 = Just [imm lsb, imm w]
                  | otherwise = Nothing
          satShift = case (bit hw1 5, lsb) of
                       (_, 0)    -> []
                       (False, n) -> [Raw ("lsl #" ++ show n)]
                       (True, n)  -> [Raw ("asr #" ++ show n)]
      in case op of
           -- asr #0 here is SSAT16 and USAT16, which only v7E-M has
           x | x `elem` [0x12, 0x1A], lsb == 0 -> Nothing
           0x00 -> d32 Mn.Addw NoS [r rd, r rn, imm i12]
           0x04 -> d32 Mn.Movw NoS [r rd, imm i16]
           0x0A -> d32 Mn.Subw NoS [r rd, r rn, imm i12]
           0x0C -> d32 Mn.Movt NoS [r rd, imm i16]
           x | x == 0x10 || x == 0x12 -> d32 Mn.Ssat NoS ([r rd, imm (w5 + 1), r rn] ++ satShift)
           0x14 -> field (w5 + 1) >>= \f -> d32 Mn.Sbfx NoS ([r rd, r rn] ++ f)
           0x16 | rn == 15  -> field (w5 - lsb + 1) >>= \f -> d32 Mn.Bfc NoS (r rd : f)
                | otherwise -> field (w5 - lsb + 1) >>= \f -> d32 Mn.Bfi NoS ([r rd, r rn] ++ f)
           x | x == 0x18 || x == 0x1A -> d32 Mn.Usat NoS ([r rd, imm w5, r rn] ++ satShift)
           0x1C -> field (w5 + 1) >>= \f -> d32 Mn.Ubfx NoS ([r rd, r rn] ++ f)
           _    -> Nothing

    -- branches and miscellaneous control ----------------------------------
    branchMisc =
      let op1 = bits hw2 14 12
          s = bit hw1 10; j1 = bit hw2 13; j2 = bit hw2 11
          i1 = not (j1 `xor` s); i2 = not (j2 `xor` s)
          off24 = signExt 25 ((if s then 1 `shiftL` 24 else 0) + (if i1 then 1 `shiftL` 23 else 0)
                    + (if i2 then 1 `shiftL` 22 else 0) + bits hw1 9 0 `shiftL` 12 + bits hw2 10 0 * 2)
          off20 = signExt 21 ((if s then 1 `shiftL` 20 else 0) + (if j2 then 1 `shiftL` 19 else 0)
                    + (if j1 then 1 `shiftL` 18 else 0) + bits hw1 5 0 `shiftL` 12 + bits hw2 10 0 * 2)
          op = bits hw1 10 4
      in case op1 of
           x | x == 1 || x == 3 -> wide (d32 Mn.B NoS [target addr off24])
           x | x == 5 || x == 7 -> d32 Mn.Bl NoS [target addr off24]
           x | x == 0 || x == 2 ->
             if bits op 5 3 /= 7
               then fmap (\d -> d { dCond = Just (bits hw1 9 6) })
                         (wide (d32 Mn.B NoS [target addr off20]))
               else misc op
           _ -> Nothing

    misc op
      | x == 0x38 || x == 0x39 = d32 Mn.Msr NoS [Raw (sysReg (bits hw2 7 0) (bits hw2 11 10)), r rn]
      | x == 0x3A = case bits hw2 7 0 of
          0 -> wide (d32 Mn.Nop NoS [])
          1 -> wide (d32 Mn.Yield NoS [])
          2 -> wide (d32 Mn.Wfe NoS [])
          3 -> wide (d32 Mn.Wfi NoS [])
          4 -> wide (d32 Mn.Sev NoS [])
          v | v >= 0xF0 -> d32 Mn.Dbg NoS [imm (v .&. 15)]
          _ -> Nothing
      | x == 0x3B = case bits hw2 7 4 of
          2 -> d32 Mn.Clrex NoS []
          4 -> d32 Mn.Dsb NoS [Raw (barrier (bits hw2 3 0))]
          5 -> d32 Mn.Dmb NoS [Raw (barrier (bits hw2 3 0))]
          6 -> d32 Mn.Isb NoS [Raw (barrier (bits hw2 3 0))]
          _ -> Nothing
      | x == 0x3E || x == 0x3F = d32 Mn.Mrs NoS [r rd, Raw (sysReg (bits hw2 7 0) 2)]
      | otherwise = Nothing
      where x = op

    barrier o = case o of
      15 -> "sy"; 14 -> "st"; 11 -> "ish"; 10 -> "ishst"; 7 -> "nsh"; 6 -> "nshst"
      3 -> "osh"; 2 -> "oshst"; _ -> "#" ++ show o

    sysReg :: Int -> Int -> String
    sysReg sysm mask = case sysm of
      0 -> apsr; 1 -> "iapsr"; 2 -> "eapsr"; 3 -> "xpsr"; 5 -> "ipsr"; 6 -> "epsr"; 7 -> "iepsr"
      8 -> "msp"; 9 -> "psp"; 16 -> "primask"; 17 -> "basepri"; 18 -> "basepri_max"
      19 -> "faultmask"; 20 -> "control"; _ -> "sysm" ++ show sysm
      where apsr = case mask of { 2 -> "apsr_nzcvq"; 1 -> "apsr_g"; 3 -> "apsr_nzcvqg"; _ -> "apsr" }

    -- load / store single ------------------------------------------------
    storeSingle =
      let mn = case bits hw1 6 5 of { 0 -> Just Mn.Strb; 1 -> Just Mn.Strh; 2 -> Just Mn.Str; _ -> Nothing }
      in if rn == 15 || bit hw1 8 then Nothing else mn >>= \m -> singleForm m False

    loadSize :: Int -> Maybe D
    loadSize sz =
      let sgn = bit hw1 8
          mn = case (sz, sgn) of
                 (0, False) -> Just Mn.Ldrb; (0, True) -> Just Mn.Ldrsb
                 (1, False) -> Just Mn.Ldrh; (1, True) -> Just Mn.Ldrsh
                 (2, False) -> Just Mn.Ldr;  _ -> Nothing
      in case mn of
           Nothing -> Nothing
           Just m | rt == 15 && sz < 2 -> hint sz sgn
                  | otherwise -> singleForm m True

    -- PLD / PLI (preload hints) and their unallocated neighbours
    hint sz sgn
      | sz == 0 && not sgn = preload Mn.Pld
      | sz == 0            = preload Mn.Pli
      | otherwise          = Nothing         -- unallocated memory hints
    preload mn
      | rn == 15 = d32 mn NoS [Mem "pc" (ImmOff (not (bit hw1 7)) (fromIntegral (bits hw2 11 0))) Offset]
      | bit hw1 7 = d32 mn NoS [memImm rn (bits hw2 11 0)]
      | bits hw2 11 6 == 0 = d32 mn NoS [Mem (regName rn) (RegOff (regName rm) (fromIntegral (bits hw2 5 4))) Offset]
      | bits hw2 11 8 == 0xC = d32 mn NoS [Mem (regName rn) (ImmOff True (fromIntegral (bits hw2 7 0))) Offset]
      | otherwise = Nothing

    singleForm mn isLoad
      | isLoad && rn == 15 =                      -- literal
          wide (d32 mn NoS [r rt, Mem "pc" (ImmOff (not (bit hw1 7)) (fromIntegral (bits hw2 11 0))) Offset])
      | bit hw1 7 =                               -- imm12
          wide (d32 mn NoS [r rt, memImm rn (bits hw2 11 0)])
      | bits hw2 11 6 == 0 =                      -- register
          wide (d32 mn NoS [r rt, Mem (regName rn) (RegOff (regName rm) (fromIntegral (bits hw2 5 4))) Offset])
      | bit hw2 11 =                              -- imm8 with P/U/W
          let p = bit hw2 10; u = bit hw2 9; w = bit hw2 8; o = fromIntegral (bits hw2 7 0)
          in case (p, u, w) of
               (True, True, False) -> Mn.unpriv mn >>= \u -> d32 u NoS [r rt, memImm rn (bits hw2 7 0)]
               (False, _, False)   -> Nothing
               (True, _, False)    -> d32 mn NoS [r rt, Mem (regName rn) (ImmOff (not u) o) Offset]
               (True, _, True)     -> d32 mn NoS [r rt, Mem (regName rn) (ImmOff (not u) o) PreIndex]
               (False, _, True)    -> d32 mn NoS [r rt, Mem (regName rn) (ImmOff (not u) o) PostIndex]
      | otherwise = Nothing

    -- data processing (register) ------------------------------------------
    dpRegister =
      let op1 = bits hw1 7 4; op2 = bits hw2 7 4
          rot = bits hw2 5 4 * 8
          rmRot = if rot == 0 then r rm else Shifted (regName rm) "ror" (fromIntegral rot)
          ext mn mna
            | rn == 15  = wide (d32 mn NoS [r rd, rmRot])
            | otherwise = d32 mna NoS [r rd, r rn, rmRot]
      in case () of
           _ | op1 < 8 && op2 == 0 ->
                 wide (d32 ([Mn.Lsl,Mn.Lsr,Mn.Asr,Mn.Ror] !! bits hw1 6 5) fl [r rd, r rn, r rm])
             | op2 >= 8 && op1 == 0 -> ext Mn.Sxth Mn.Sxtah
             | op2 >= 8 && op1 == 1 -> ext Mn.Uxth Mn.Uxtah
             | op2 >= 8 && op1 == 4 -> ext Mn.Sxtb Mn.Sxtab
             | op2 >= 8 && op1 == 5 -> ext Mn.Uxtb Mn.Uxtab
             | op1 == 9 && op2 == 8 -> wide (d32 Mn.Rev NoS [r rd, r rm])
             | op1 == 9 && op2 == 9 -> wide (d32 Mn.Rev16 NoS [r rd, r rm])
             | op1 == 9 && op2 == 10 -> d32 Mn.Rbit NoS [r rd, r rm]
             | op1 == 9 && op2 == 11 -> wide (d32 Mn.Revsh NoS [r rd, r rm])
             | op1 == 11 && op2 == 8 -> d32 Mn.Clz NoS [r rd, r rm]
             | otherwise -> Nothing

    multiply =
      let op1 = bits hw1 6 4; op2 = bits hw2 7 4     -- (bits 7 and 6 must be 0)
      in case (op1, op2) of
           (0, 0) | rt == 15  -> d32 Mn.Mul NoS [r rd, r rn, r rm]
                  | otherwise -> d32 Mn.Mla NoS [r rd, r rn, r rm, r rt]
           (0, 1) -> d32 Mn.Mls NoS [r rd, r rn, r rm, r rt]
           _ -> Nothing                                    -- DSP multiplies: v7E-M only

    longMulDiv =
      let op1 = bits hw1 6 4; op2 = bits hw2 7 4
          four mn = d32 mn NoS [r rt, r rd, r rn, r rm]
      in case (op1, op2) of
           (0, 0)  -> four Mn.Smull
           (1, 15) -> d32 Mn.Sdiv NoS [r rd, r rn, r rm]
           (2, 0)  -> four Mn.Umull
           (3, 15) -> d32 Mn.Udiv NoS [r rd, r rn, r rm]
           (4, 0)  -> four Mn.Smlal
           (6, 0)  -> four Mn.Umlal
           _ -> Nothing

    -- coprocessor (decoded for length/readability; UNDEFINED on Cortex-M3) --
    coproc = note "UNDEFINED on Cortex-M3 (no coprocessor)" $
      let two = if bit hw1 12 then "2" else ""
          cp = Raw ("p" ++ show (bits hw2 11 8))
          c n = Raw ('c' : show n)
          op = bits hw1 9 4
      in case () of
           _ | op .&. 0x3E == 0 -> Nothing
             | op .&. 0x3E == 4 ->
                 d32 (Mn.Cop ((if bit hw1 4 then "mrrc" else "mcrr") ++ two)) NoS
                     [cp, imm (bits hw2 7 4), r rt, r rn, c rm]
             | op .&. 0x20 == 0 ->
                 let p = bit hw1 8; u = bit hw1 7; w = bit hw1 5; o = bits hw2 7 0 * 4
                     mn = (if bit hw1 4 then "ldc" else "stc") ++ two ++ (if bit hw1 6 then "l" else "")
                     m | p = Mem (regName rn) (ImmOff (not u) (fromIntegral o)) (if w then PreIndex else Offset)
                       | w = Mem (regName rn) (ImmOff (not u) (fromIntegral o)) PostIndex
                       | otherwise = Raw ("[" ++ regName rn ++ "], {" ++ show (bits hw2 7 0) ++ "}")
                 in d32 (Mn.Cop mn) NoS [cp, c rt, m]
             | not (bit hw2 4) ->
                 d32 (Mn.Cop ("cdp" ++ two)) NoS [cp, imm (bits hw1 7 4), c rt, c rn, c rm, imm (bits hw2 7 5)]
             | otherwise ->
                 let isMrc = bit hw1 4
                     rtOp = if isMrc && rt == 15 then Raw "apsr_nzcv" else r rt
                 in d32 (Mn.Cop ((if isMrc then "mrc" else "mcr") ++ two)) NoS
                        [cp, imm (bits hw1 7 5), rtOp, c rn, c rm, imm (bits hw2 7 5)]
