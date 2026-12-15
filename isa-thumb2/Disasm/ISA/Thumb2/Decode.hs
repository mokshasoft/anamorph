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

import Data.Bits ((.&.), (.|.), shiftL, shiftR, testBit, xor)
import Data.Word (Word16, Word32, Word64)

import Disasm.Core (Operand(..), MemOff(..), MemMode(..))

-- | How the @s@ suffix applies.
data Flags
  = NoS          -- ^ never
  | S            -- ^ always (32-bit with S=1)
  | S16          -- ^ 16-bit data processing: sets flags outside an IT block only
  deriving (Eq, Show)

data D = D
  { dMn    :: !String        -- ^ base mnemonic, e.g. "add", "ldrb"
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

d16, d32 :: String -> Flags -> [Operand] -> Maybe D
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
         d16 "ldr" NoS [r (bits hw 10 8), Mem "pc" (ImmOff False (fromIntegral (bits hw 7 0 * 4))) Offset]
  op | op >= 0x14 && op <= 0x17 -> loadStoreReg
  op | op >= 0x18 && op <= 0x1F -> loadStoreImm "str" "ldr" 4
  op | op >= 0x20 && op <= 0x23 -> loadStoreImm "strh" "ldrh" 2
  op | op >= 0x24 && op <= 0x27 ->
         d16 (if bit hw 11 then "ldr" else "str") NoS
             [r (bits hw 10 8), memImm 13 (bits hw 7 0 * 4)]
  op | op == 0x28 || op == 0x29 -> d16 "adr" NoS [r (bits hw 10 8), imm (bits hw 7 0 * 4)]
  op | op == 0x2A || op == 0x2B -> d16 "add" NoS [r (bits hw 10 8), r 13, imm (bits hw 7 0 * 4)]
  op | op >= 0x2C && op <= 0x2F -> misc
  op | (op == 0x30 || op == 0x31 || op == 0x32 || op == 0x33) && bits hw 7 0 == 0 -> Nothing
  op | op == 0x30 || op == 0x31 ->
         d16 "stm" NoS [Reg (regName (bits hw 10 8) ++ "!"), RegList (regList (bits hw 7 0))]
  op | op == 0x32 || op == 0x33 ->
         let n = bits hw 10 8; l = bits hw 7 0
             base = if testBit l n then regName n else regName n ++ "!"
         in d16 "ldm" NoS [Reg base, RegList (regList l)]
  op | op >= 0x34 && op <= 0x37 -> condBranch
  op | op == 0x38 || op == 0x39 -> d16 "b" NoS [target addr (signExt 12 (bits hw 10 0 * 2))]
  _ -> Nothing
  where
    rd = bits hw 2 0; rn3 = bits hw 5 3; rm6 = bits hw 8 6

    shiftAddSubMovCmp = case bits hw 13 11 of
      0 | bits hw 10 6 == 0 -> d16 "mov" S16 [r rd, r rn3]
        | otherwise         -> d16 "lsl" S16 [r rd, r rn3, imm (bits hw 10 6)]
      1 -> d16 "lsr" S16 [r rd, r rn3, imm (sh32 (bits hw 10 6))]
      2 -> d16 "asr" S16 [r rd, r rn3, imm (sh32 (bits hw 10 6))]
      3 -> case bits hw 10 9 of
             0 -> d16 "add" S16 [r rd, r rn3, r rm6]
             1 -> d16 "sub" S16 [r rd, r rn3, r rm6]
             2 -> d16 "add" S16 [r rd, r rn3, imm rm6]
             _ -> d16 "sub" S16 [r rd, r rn3, imm rm6]
      4 -> d16 "mov" S16 [r (bits hw 10 8), imm (bits hw 7 0)]
      5 -> d16 "cmp" NoS [r (bits hw 10 8), imm (bits hw 7 0)]
      6 -> d16 "add" S16 [r (bits hw 10 8), imm (bits hw 7 0)]
      _ -> d16 "sub" S16 [r (bits hw 10 8), imm (bits hw 7 0)]
    sh32 n = if n == 0 then 32 else n

    dataProc =
      let two mn = d16 mn S16 [r rd, r rn3]
      in case bits hw 9 6 of
           0x0 -> two "and";  0x1 -> two "eor"; 0x2 -> two "lsl"; 0x3 -> two "lsr"
           0x4 -> two "asr";  0x5 -> two "adc"; 0x6 -> two "sbc"; 0x7 -> two "ror"
           0x8 -> d16 "tst" NoS [r rd, r rn3]
           0x9 -> d16 "rsb" S16 [r rd, r rn3, imm 0]
           0xA -> d16 "cmp" NoS [r rd, r rn3]
           0xB -> d16 "cmn" NoS [r rd, r rn3]
           0xC -> two "orr"
           0xD -> d16 "mul" S16 [r rd, r rn3, r rd]
           0xE -> two "bic"
           _   -> two "mvn"

    specialBx =
      let dn = (if bit hw 7 then 8 else 0) + rd
          m  = bits hw 6 3
      in case bits hw 9 8 of
           0 -> d16 "add" NoS [r dn, r m]
           1 -> d16 "cmp" NoS [r dn, r m]
           2 -> d16 "mov" NoS [r dn, r m]
           _ | bit hw 7  -> d16 "blx" NoS [r m]
             | otherwise -> d16 "bx" NoS [r m]

    loadStoreReg =
      let mn = ["str","strh","strb","ldrsb","ldr","ldrh","ldrb","ldrsh"] !! bits hw 11 9
      in d16 mn NoS [r rd, Mem (regName rn3) (RegOff (regName rm6) 0) Offset]

    loadStoreImm st ld scale =
      d16 ((if bit hw 11 then ld else st) ++ (if byte then "b" else "")) NoS
          [r rd, memImm rn3 (bits hw 10 6 * (if byte then 1 else scale))]
      where byte = bits hw 15 12 == 7                         -- 0111x: byte

    misc = case bits hw 11 8 of
      0x0 -> d16 (if bit hw 7 then "sub" else "add") NoS [r 13, imm (bits hw 6 0 * 4)]
      0x2 -> d16 (["sxth","sxtb","uxth","uxtb"] !! bits hw 7 6) NoS [r rd, r rn3]
      0x4 -> d16 "push" NoS [RegList (regList (bits hw 7 0))]
      0x5 -> d16 "push" NoS [RegList (regList (bits hw 7 0 .|. 0x4000))]
      0xC -> d16 "pop" NoS [RegList (regList (bits hw 7 0))]
      0xD -> d16 "pop" NoS [RegList (regList (bits hw 7 0 .|. 0x8000))]
      0x6 | bits hw 7 5 == 3 ->
              d16 (if bit hw 4 then "cpsid" else "cpsie") NoS
                  [Raw (concat [c | (i, c) <- [(2,"a"),(1,"i"),(0,"f")], bit hw i])]
      0xA -> case bits hw 7 6 of
               0 -> d16 "rev" NoS [r rd, r rn3]
               1 -> d16 "rev16" NoS [r rd, r rn3]
               3 -> d16 "revsh" NoS [r rd, r rn3]
               _ -> Nothing
      0xE -> d16 "bkpt" NoS [imm (bits hw 7 0)]
      0xF | bits hw 3 0 /= 0 -> itInsn
          | otherwise -> case bits hw 7 4 of
              0 -> d16 "nop" NoS []
              1 -> d16 "yield" NoS []
              2 -> d16 "wfe" NoS []
              3 -> d16 "wfi" NoS []
              4 -> d16 "sev" NoS []
              _ -> Nothing
      x | x `elem` [1, 3, 9, 0xB] ->              -- CBZ / CBNZ
            let off = (if bit hw 9 then 64 else 0) + bits hw 7 3 * 2
            in d16 (if bit hw 11 then "cbnz" else "cbz") NoS [r rd, target addr off]
      _ -> Nothing

    itInsn =
      let fc = bits hw 7 4; mask = bits hw 3 0
          n  = 4 - length (takeWhile (not . testBit mask) [0 .. 3])
          letters = [ if testBit mask (4 - i) == testBit fc 0 then 't' else 'e' | i <- [1 .. n - 1] ]
      in d16 ("it" ++ letters) NoS [Raw (condName fc)]

    condBranch = case bits hw 11 8 of
      0xE -> d16 "udf" NoS [imm (bits hw 7 0)]
      0xF -> d16 "svc" NoS [imm (bits hw 7 0)]
      c   -> fmap (\d -> d { dCond = Just c })
                  (d16 "b" NoS [target addr (signExt 9 (bits hw 7 0 * 2))])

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
           1 | not l              -> wide (d32 "stm" NoS [base, list])
             | w && rn == 13      -> wide (d32 "pop" NoS [list])
             | otherwise          -> wide (d32 "ldm" NoS [base, list])
           2 | not l && w && rn == 13 -> wide (d32 "push" NoS [list])
             | not l              -> d32 "stmdb" NoS [base, list]
             | otherwise          -> d32 "ldmdb" NoS [base, list]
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
           (0, 0) -> d32 "strex" NoS [r rd, r rt, memImm rn off8]
           -- the "(1)"/"(0)" bits of these encodings must hold, else no match
           (0, 1) | rd == 15 -> d32 "ldrex" NoS [r rt, memImm rn off8]
           (1, 0) | rd == 15, op3 == 4 -> d32 "strexb" NoS [r rm, r rt, memImm rn 0]
                  | rd == 15, op3 == 5 -> d32 "strexh" NoS [r rm, r rt, memImm rn 0]
           (1, 1) | bits hw2 15 8 == 0xF0, op3 == 0 -> d32 "tbb" NoS [Mem (regName rn) (RegOff (regName rm) 0) Offset]
                  | bits hw2 15 8 == 0xF0, op3 == 1 -> d32 "tbh" NoS [Mem (regName rn) (RegOff (regName rm) 1) Offset]
                  | rd == 15, rm == 15, op3 == 4 -> d32 "ldrexb" NoS [r rt, memImm rn 0]
                  | rd == 15, rm == 15, op3 == 5 -> d32 "ldrexh" NoS [r rt, memImm rn 0]
           (_, _) | op1 < 2 && op2 < 2 -> Nothing
           _ | not (bit hw1 4) -> d32 "strd" NoS [r rt, r rd, dualMem]
             | otherwise       -> d32 "ldrd" NoS [r rt, r rd, dualMem]

    -- data processing (shifted register) ----------------------------------
    dpShiftedReg =
      let op = bits hw1 8 5
          amt = bits hw2 14 12 * 4 + bits hw2 7 6
          ty = bits hw2 5 4
          sm = shiftedReg rm ty amt
          three mn = d32 mn fl [r rd, r rn, sm]
          test mn = wide (d32 mn NoS [r rn, sm])
      in case op of
           0x0 | rd == 15 && sBit -> test "tst"
               | otherwise -> wide (three "and")
           0x1 -> wide (three "bic")
           0x2 | rn == 15 -> movShift amt ty
               | otherwise -> wide (three "orr")
           0x3 | rn == 15 -> wide (d32 "mvn" fl [r rd, sm])
               | otherwise -> three "orn"
           0x4 | rd == 15 && sBit -> test "teq"
               | otherwise -> wide (three "eor")
           0x8 | rd == 15 && sBit -> test "cmn"
               | otherwise -> wide (three "add")
           0xA -> wide (three "adc")
           0xB -> wide (three "sbc")
           0xD | rd == 15 && sBit -> test "cmp"
               | otherwise -> wide (three "sub")
           0xE -> three "rsb"
           _   -> Nothing

    movShift amt ty = case (ty, amt) of
      (0, 0) -> wide (d32 "mov" fl [r rd, r rm])
      (3, 0) -> d32 "rrx" fl [r rd, r rm]
      _      -> wide (d32 (["lsl","lsr","asr","ror"] !! ty) fl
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
           0x0 | rd == 15 && sBit -> test "tst"
               | otherwise -> three "and"
           0x1 -> three "bic"
           0x2 | rn == 15 -> wide (d32 "mov" fl [r rd, k])
               | otherwise -> three "orr"
           0x3 | rn == 15 -> d32 "mvn" fl [r rd, k]
               | otherwise -> three "orn"
           0x4 | rd == 15 && sBit -> test "teq"
               | otherwise -> three "eor"
           0x8 | rd == 15 && sBit -> test "cmn"
               | otherwise -> wide (three "add")
           0xA -> three "adc"
           0xB -> three "sbc"
           0xD | rd == 15 && sBit -> test "cmp"
               | otherwise -> wide (three "sub")
           0xE -> wide (three "rsb")
           _   -> Nothing

    -- data processing (plain binary immediate) ----------------------------
    dpPlainImm =
      let op = bits hw1 8 4
          i12 = (if bit hw1 10 then 0x800 else 0) + bits hw2 14 12 * 256 + bits hw2 7 0
          i16 = bits hw1 3 0 * 4096 + i12
          lsb = bits hw2 14 12 * 4 + bits hw2 7 6
          w5  = bits hw2 4 0
          satShift = case (bit hw1 5, lsb) of
                       (_, 0)    -> []
                       (False, n) -> [Raw ("lsl #" ++ show n)]
                       (True, n)  -> [Raw ("asr #" ++ show n)]
      in case op of
           0x00 -> d32 "addw" NoS [r rd, r rn, imm i12]
           0x04 -> d32 "movw" NoS [r rd, imm i16]
           0x0A -> d32 "subw" NoS [r rd, r rn, imm i12]
           0x0C -> d32 "movt" NoS [r rd, imm i16]
           x | x == 0x10 || x == 0x12 -> d32 "ssat" NoS ([r rd, imm (w5 + 1), r rn] ++ satShift)
           0x14 -> d32 "sbfx" NoS [r rd, r rn, imm lsb, imm (w5 + 1)]
           0x16 | rn == 15  -> d32 "bfc" NoS [r rd, imm lsb, imm (w5 - lsb + 1)]
                | otherwise -> d32 "bfi" NoS [r rd, r rn, imm lsb, imm (w5 - lsb + 1)]
           x | x == 0x18 || x == 0x1A -> d32 "usat" NoS ([r rd, imm w5, r rn] ++ satShift)
           0x1C -> d32 "ubfx" NoS [r rd, r rn, imm lsb, imm (w5 + 1)]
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
           x | x == 1 || x == 3 -> wide (d32 "b" NoS [target addr off24])
           x | x == 5 || x == 7 -> d32 "bl" NoS [target addr off24]
           x | x == 0 || x == 2 ->
             if bits op 5 3 /= 7
               then fmap (\d -> d { dCond = Just (bits hw1 9 6) })
                         (wide (d32 "b" NoS [target addr off20]))
               else misc op
           _ -> Nothing

    misc op
      | x == 0x38 || x == 0x39 = d32 "msr" NoS [Raw (sysReg (bits hw2 7 0) (bits hw2 11 10)), r rn]
      | x == 0x3A = case bits hw2 7 0 of
          0 -> wide (d32 "nop" NoS [])
          1 -> wide (d32 "yield" NoS [])
          2 -> wide (d32 "wfe" NoS [])
          3 -> wide (d32 "wfi" NoS [])
          4 -> wide (d32 "sev" NoS [])
          v | v >= 0xF0 -> d32 "dbg" NoS [imm (v .&. 15)]
          _ -> Nothing
      | x == 0x3B = case bits hw2 7 4 of
          2 -> d32 "clrex" NoS []
          4 -> d32 "dsb" NoS [Raw (barrier (bits hw2 3 0))]
          5 -> d32 "dmb" NoS [Raw (barrier (bits hw2 3 0))]
          6 -> d32 "isb" NoS [Raw (barrier (bits hw2 3 0))]
          _ -> Nothing
      | x == 0x3E || x == 0x3F = d32 "mrs" NoS [r rd, Raw (sysReg (bits hw2 7 0) 2)]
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
      let mn = case bits hw1 6 5 of { 0 -> "strb"; 1 -> "strh"; 2 -> "str"; _ -> "" }
      in if null mn || rn == 15 then Nothing else singleForm mn False

    loadSize :: Int -> Maybe D
    loadSize sz =
      let sgn = bit hw1 8
          mn = case (sz, sgn) of
                 (0, False) -> "ldrb"; (0, True) -> "ldrsb"
                 (1, False) -> "ldrh"; (1, True) -> "ldrsh"
                 (2, False) -> "ldr";  _ -> ""
      in if null mn then Nothing
         else if rt == 15 && sz < 2 then hint sz sgn
         else singleForm mn True

    -- PLD / PLI (preload hints) and their unallocated neighbours
    hint sz sgn
      | sz == 0 && not sgn = preload "pld"
      | sz == 0            = preload "pli"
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
               (True, True, False) -> d32 (mn ++ "t") NoS [r rt, memImm rn (bits hw2 7 0)]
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
                 wide (d32 (["lsl","lsr","asr","ror"] !! bits hw1 6 5) fl [r rd, r rn, r rm])
             | op2 >= 8 && op1 == 0 -> ext "sxth" "sxtah"
             | op2 >= 8 && op1 == 1 -> ext "uxth" "uxtah"
             | op2 >= 8 && op1 == 4 -> ext "sxtb" "sxtab"
             | op2 >= 8 && op1 == 5 -> ext "uxtb" "uxtab"
             | op1 == 9 && op2 == 8 -> wide (d32 "rev" NoS [r rd, r rm])
             | op1 == 9 && op2 == 9 -> wide (d32 "rev16" NoS [r rd, r rm])
             | op1 == 9 && op2 == 10 -> d32 "rbit" NoS [r rd, r rm]
             | op1 == 9 && op2 == 11 -> wide (d32 "revsh" NoS [r rd, r rm])
             | op1 == 11 && op2 == 8 -> d32 "clz" NoS [r rd, r rm]
             | otherwise -> Nothing

    multiply =
      let op1 = bits hw1 6 4; op2 = bits hw2 5 4
      in case (op1, op2) of
           (0, 0) | rt == 15  -> d32 "mul" NoS [r rd, r rn, r rm]
                  | otherwise -> d32 "mla" NoS [r rd, r rn, r rm, r rt]
           (0, 1) -> d32 "mls" NoS [r rd, r rn, r rm, r rt]
           _ -> Nothing                                    -- DSP multiplies: v7E-M only

    longMulDiv =
      let op1 = bits hw1 6 4; op2 = bits hw2 7 4
          four mn = d32 mn NoS [r rt, r rd, r rn, r rm]
      in case (op1, op2) of
           (0, 0)  -> four "smull"
           (1, 15) -> d32 "sdiv" NoS [r rd, r rn, r rm]
           (2, 0)  -> four "umull"
           (3, 15) -> d32 "udiv" NoS [r rd, r rn, r rm]
           (4, 0)  -> four "smlal"
           (6, 0)  -> four "umlal"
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
                 d32 ((if bit hw1 4 then "mrrc" else "mcrr") ++ two) NoS
                     [cp, imm (bits hw2 7 4), r rt, r rn, c rm]
             | op .&. 0x20 == 0 ->
                 let p = bit hw1 8; u = bit hw1 7; w = bit hw1 5; o = bits hw2 7 0 * 4
                     mn = (if bit hw1 4 then "ldc" else "stc") ++ two ++ (if bit hw1 6 then "l" else "")
                     m | p = Mem (regName rn) (ImmOff (not u) (fromIntegral o)) (if w then PreIndex else Offset)
                       | w = Mem (regName rn) (ImmOff (not u) (fromIntegral o)) PostIndex
                       | otherwise = Raw ("[" ++ regName rn ++ "], {" ++ show (bits hw2 7 0) ++ "}")
                 in d32 mn NoS [cp, c rt, m]
             | not (bit hw2 4) ->
                 d32 ("cdp" ++ two) NoS [cp, imm (bits hw1 7 4), c rt, c rn, c rm, imm (bits hw2 7 5)]
             | otherwise ->
                 let isMrc = bit hw1 4
                     rtOp = if isMrc && rt == 15 then Raw "apsr_nzcv" else r rt
                 in d32 ((if isMrc then "mrc" else "mcr") ++ two) NoS
                        [cp, imm (bits hw1 7 5), rtOp, c rn, c rm, imm (bits hw2 7 5)]
