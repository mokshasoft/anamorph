-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | x86-64 instruction decoder: the general-purpose integer subset that
-- C compilers emit (no x87, SSE or AVX: the round-trip corpus is built
-- with -mgeneral-regs-only, and the firmware CPUs have no SIMD either).
--
-- Anything outside the subset decodes to 'Nothing'; the plugin then
-- prints one @.byte@ and steps a single byte, as the other plugins do.
--
-- Text follows GNU objdump's Intel syntax (@objdump -d -M intel@), so a
-- listing can be diffed against it (tools/x86_check.py).
module Disasm.ISA.X86_64.Decode
  ( D(..)
  , Mn(..)
  , mnText
  , Op(..)
  , MemX(..)
  , decode
  , formatD
  , regName
  , condName
  ) where

import           Data.Bits ((.&.), shiftR, testBit)
import           Data.Char (toLower)
import           Data.Int (Int16, Int32, Int8)
import           Data.List (intercalate)
import           Data.Word (Word64, Word8)
import           Numeric (showHex)

-- | A memory operand: size in bits (0 = none printed, as for @lea@),
-- base and index register numbers (0-15), scale, displacement (Nothing
-- when not encoded), rip-relative target, segment override.
data MemX = MemX
  { mSize  :: !Int
  , mBase  :: !(Maybe Int)
  , mIdx   :: !(Maybe (Int, Int))
  , mDisp  :: !(Maybe Integer)
  , mRip   :: !(Maybe Word64)      -- ^ absolute address when rip-relative
  , mSeg   :: !(Maybe String)
  } deriving (Eq, Show)

data Op
  = R !Int !Int        -- ^ register number, size in bits (8: al..r15b incl. spl..dil)
  | RH !Int            -- ^ ah, ch, dh, bh (0-3)
  | M !MemX
  | I !Integer !Int    -- ^ immediate (sign-extended value), operand size for printing
  | One                -- ^ the implicit shift count 1
  | T !Word64          -- ^ branch target
  | S !String          -- ^ fixed text (string-instruction operands)
  deriving (Eq, Show)

-- | Every mnemonic the decoder produces. The semantics plugin matches on
-- this without a wildcard, so a mnemonic it does not handle is a compile
-- error there, not a silent TODO. Conditional families carry their
-- condition code (0-15, see 'condName').
data Mn
  = Add | Or | Adc | Sbb | And | Sub | Xor | Cmp | Test
  | Inc | Dec | Neg | Not | Mul | Imul | Div | Idiv
  | Rol | Ror | Rcl | Rcr | Shl | Shr | Sal | Sar | Shld | Shrd
  | Mov | Movabs | Movzx | Movsx | Movsxd | Lea | Xchg
  | Cbw | Cwde | Cdqe | Cwd | Cdq | Cqo
  | Push | Pop | Leave | Call | Ret | Jmp
  | Jcc !Int | Setcc !Int | Cmovcc !Int
  | Bt | Bts | Btr | Btc | Bsf | Bsr | Tzcnt | Lzcnt | Popcnt | Bswap
  | Movs | Stos
  | Nop | Pause | Endbr64 | Endbr32 | Clc | Stc | Cld | Std
  | Int3 | Ud2 | Hlt | Syscall | Cpuid
  deriving (Eq, Show)

-- | The mnemonic as objdump prints it.
mnText :: Mn -> String
mnText m = case m of
  Jcc c    -> 'j' : condName c
  Setcc c  -> "set" ++ condName c
  Cmovcc c -> "cmov" ++ condName c
  _        -> map toLower (show m)

data D = D
  { dMn  :: !Mn
  , dOps :: [Op]
  , dLen :: !Int
  , dPfx :: [String]            -- ^ printed prefixes (rep, notrack, ...)
  } deriving (Eq, Show)

data Pfx = Pfx
  { p66 :: !Bool, pF2 :: !Bool, pF3 :: !Bool, pSeg :: !(Maybe String)
  , pRex :: !(Maybe Word8), pSegB :: !(Maybe Word8) }

noPfx :: Pfx
noPfx = Pfx False False False Nothing Nothing Nothing

-- | Decode the instruction at @addr@; @byteAt i@ is the byte at @addr + i@.
decode :: Word64 -> (Int -> Maybe Word8) -> Maybe D
decode addr byteAt = fixRip <$> prefixes 0 noPfx
  where
    fixRip d = d { dOps = map (rip (dLen d)) (dOps d) }
    rip n (M m) | Just _ <- mRip m, Just k <- mDisp m = M m { mRip = Just (fromInteger (toInteger addr + toInteger n + k)) }
    rip _ o = o

    prefixes i p
      | i > 14 = Nothing
      | otherwise = do
          x <- byteAt i
          case x of
            0x66 -> prefixes (i + 1) p { p66 = True }
            0xF2 -> prefixes (i + 1) p { pF2 = True }
            0xF3 -> prefixes (i + 1) p { pF3 = True }
            0x2E -> prefixes (i + 1) p { pSeg = Just "cs", pSegB = Just x }
            0x3E -> prefixes (i + 1) p { pSeg = Just "ds", pSegB = Just x }
            0x26 -> prefixes (i + 1) p { pSeg = Just "es", pSegB = Just x }
            0x36 -> prefixes (i + 1) p { pSeg = Just "ss", pSegB = Just x }
            0x64 -> prefixes (i + 1) p { pSeg = Just "fs", pSegB = Just x }
            0x65 -> prefixes (i + 1) p { pSeg = Just "gs", pSegB = Just x }
            _ | x >= 0x40 && x <= 0x4F -> opcode (i + 1) p { pRex = Just x }
              | otherwise -> opcode i p

    opcode i p = do
      op <- byteAt i
      if op == 0x0F then byteAt (i + 1) >>= \op2 -> two (i + 2) p op2
                    else one (i + 1) p op

    -- REX bits and operand size
    rexW :: Pfx -> Bool
    rexR, rexX, rexB, osz :: Pfx -> Int
    rexW p = maybe False (`testBit` 3) (pRex p)
    rexR p = maybe 0 (\r -> if testBit r 2 then 8 else 0) (pRex p)
    rexX p = maybe 0 (\r -> if testBit r 1 then 8 else 0) (pRex p)
    rexB p = maybe 0 (\r -> if testBit r 0 then 8 else 0) (pRex p)
    osz p | rexW p = 64 | p66 p = 16 | otherwise = 32

    reg :: Pfx -> Int -> Int -> Op
    reg p s n
      | s == 8, n >= 4, n < 8, pRex p == Nothing = RH (n - 4)
      | otherwise = R n s

    -- ModRM (+ SIB + displacement): reg field (REX.R applied), an rm
    -- operand builder for a size, the mod field, and the next index.
    modrm :: Int -> Pfx -> Maybe (Int, Int -> Op, Int, Int)
    modrm i p = do
      b <- byteAt i
      let md = fromIntegral (b `shiftR` 6) :: Int
          rg = fromIntegral ((b `shiftR` 3) .&. 7) + rexR p
          rm = fromIntegral (b .&. 7) :: Int
      if md == 3
        then pure (rg, \s -> reg p s (rm + rexB p), 3, i + 1)
        else do
          (base, idx, ripRel, j) <-
            if rm == 4
              then do
                sib <- byteAt (i + 1)
                let sc = 2 ^ (fromIntegral (sib `shiftR` 6) :: Int)
                    ix = fromIntegral ((sib `shiftR` 3) .&. 7) + rexX p
                    bs = fromIntegral (sib .&. 7) :: Int
                    idx = if ix == 4 then Nothing else Just (ix, sc)
                    base = if bs == 5 && md == 0 then Nothing else Just (bs + rexB p)
                pure (base, idx, False, i + 2)
              else if rm == 5 && md == 0
                then pure (Nothing, Nothing, True, i + 1)
                else pure (Just (rm + rexB p), Nothing, False, i + 1)
          let noBase = base == Nothing
          (disp, k) <-
            if md == 1 then do { d <- byteAt j; pure (Just (toInteger (fromIntegral d :: Int8)), j + 1) }
            else if md == 2 || noBase then do { d <- s32 j; pure (Just d, j + 4) }
            else pure (Nothing, j)
          let mem s = M MemX { mSize = s, mBase = base, mIdx = idx, mDisp = disp
                             , mRip = if ripRel then Just 0 else Nothing, mSeg = pSeg p }
          pure (rg, mem, md, k)

    u8 j = toInteger <$> byteAt j
    s8 j = (\b -> toInteger (fromIntegral b :: Int8)) <$> byteAt j
    le n j = do { bs <- mapM byteAt [j .. j + n - 1]; pure (foldr (\b acc -> acc * 256 + toInteger b) 0 bs) }
    s16 j = (\v -> toInteger (fromIntegral v :: Int16)) <$> le 2 j
    s32 j = (\v -> toInteger (fromIntegral v :: Int32)) <$> le 4 j
    -- immediate of an operand size: imm16 for 16-bit, else imm32 sign-extended
    immz p j = if osz p == 16 then (\v -> (v, 2)) <$> s16 j else (\v -> (v, 4)) <$> s32 j

    mk p mn ops n = Just D { dMn = mn, dOps = ops, dLen = n, dPfx = pfxText p mn }
    pfxText p mn
      | pF3 p, mn == Ret = ["repz"]
      | pF3 p, mn `elem` [Movs, Stos] = ["rep"]
      | pSegB p == Just 0x3E, mn `elem` [Jmp, Call] = ["notrack"]
      | otherwise = []

    alu = [Add, Or, Adc, Sbb, And, Sub, Xor, Cmp]
    shifts = [Rol, Ror, Rcl, Rcr, Shl, Shr, Sal, Sar]

    rel8 i = do { d <- s8 i; pure (T (fromInteger (toInteger addr + toInteger (i + 1) + d))) }
    rel32 i = do { d <- s32 i; pure (T (fromInteger (toInteger addr + toInteger (i + 4) + d))) }

    -- one-byte opcodes ----------------------------------------------------
    one i p op
      | op < 0x40 && op .&. 7 < 6 = do
          let mn = alu !! fromIntegral (op `shiftR` 3)
              s = osz p
          case op .&. 7 of
            0 -> do { (r, rm, _, j) <- modrm i p; mk p mn [rm 8, reg p 8 r] j }
            1 -> do { (r, rm, _, j) <- modrm i p; mk p mn [rm s, reg p s r] j }
            2 -> do { (r, rm, _, j) <- modrm i p; mk p mn [reg p 8 r, rm 8] j }
            3 -> do { (r, rm, _, j) <- modrm i p; mk p mn [reg p s r, rm s] j }
            4 -> do { v <- s8 i; mk p mn [R 0 8, I v 8] (i + 1) }
            _ -> do { (v, n) <- immz p i; mk p mn [R 0 s, I v s] (i + n) }
      | op >= 0x50 && op <= 0x57 = mk p Push [R (fromIntegral op - 0x50 + rexB p) (if p66 p then 16 else 64)] i
      | op >= 0x58 && op <= 0x5F = mk p Pop [R (fromIntegral op - 0x58 + rexB p) (if p66 p then 16 else 64)] i
      | op == 0x63 = do { (r, rm, _, j) <- modrm i p; mk p Movsxd [reg p (osz p) r, rm 32] j }
      | op == 0x68 = do { v <- s32 i; mk p Push [I v 64] (i + 4) }
      | op == 0x6A = do { v <- s8 i; mk p Push [I v 64] (i + 1) }
      | op == 0x69 = do { (r, rm, _, j) <- modrm i p; (v, n) <- immz p j; mk p Imul [reg p (osz p) r, rm (osz p), I v (osz p)] (j + n) }
      | op == 0x6B = do { (r, rm, _, j) <- modrm i p; v <- s8 j; mk p Imul [reg p (osz p) r, rm (osz p), I v (osz p)] (j + 1) }
      | op >= 0x70 && op <= 0x7F = do { t <- rel8 i; mk p (Jcc (fromIntegral op - 0x70)) [t] (i + 1) }
      | op == 0x80 = do { (r, rm, _, j) <- modrm i p; v <- s8 j; mk p (alu !! (r .&. 7)) [rm 8, I v 8] (j + 1) }
      | op == 0x81 = do { (r, rm, _, j) <- modrm i p; (v, n) <- immz p j; mk p (alu !! (r .&. 7)) [rm (osz p), I v (osz p)] (j + n) }
      | op == 0x83 = do { (r, rm, _, j) <- modrm i p; v <- s8 j; mk p (alu !! (r .&. 7)) [rm (osz p), I v (osz p)] (j + 1) }
      | op == 0x84 = do { (r, rm, _, j) <- modrm i p; mk p Test [rm 8, reg p 8 r] j }
      | op == 0x85 = do { (r, rm, _, j) <- modrm i p; mk p Test [rm (osz p), reg p (osz p) r] j }
      | op == 0x86 = do { (r, rm, _, j) <- modrm i p; mk p Xchg [rm 8, reg p 8 r] j }
      | op == 0x87 = do { (r, rm, _, j) <- modrm i p; mk p Xchg [rm (osz p), reg p (osz p) r] j }
      | op == 0x88 = do { (r, rm, _, j) <- modrm i p; mk p Mov [rm 8, reg p 8 r] j }
      | op == 0x89 = do { (r, rm, _, j) <- modrm i p; mk p Mov [rm (osz p), reg p (osz p) r] j }
      | op == 0x8A = do { (r, rm, _, j) <- modrm i p; mk p Mov [reg p 8 r, rm 8] j }
      | op == 0x8B = do { (r, rm, _, j) <- modrm i p; mk p Mov [reg p (osz p) r, rm (osz p)] j }
      | op == 0x8D = do { (r, rm, md, j) <- modrm i p; if md == 3 then Nothing else mk p Lea [reg p (osz p) r, rm 0] j }
      | op == 0x8F = do { (r, rm, _, j) <- modrm i p; if r .&. 7 /= 0 then Nothing else mk p Pop [rm 64] j }
      | op == 0x90 = if pF3 p then mk p Pause [] i
                     else if rexB p /= 0 then mk p Xchg [R 8 (osz p), R 0 (osz p)] i
                     else if p66 p then mk p Xchg [R 0 16, R 0 16] i
                     else mk p Nop [] i
      | op >= 0x91 && op <= 0x97 = mk p Xchg [R (fromIntegral op - 0x90 + rexB p) (osz p), R 0 (osz p)] i
      | op == 0x98 = mk p (case osz p of { 64 -> Cdqe; 16 -> Cbw; _ -> Cwde }) [] i
      | op == 0x99 = mk p (case osz p of { 64 -> Cqo; 16 -> Cwd; _ -> Cdq }) [] i
      | op == 0xA8 = do { v <- s8 i; mk p Test [R 0 8, I v 8] (i + 1) }
      | op == 0xA9 = do { (v, n) <- immz p i; mk p Test [R 0 (osz p), I v (osz p)] (i + n) }
      | op `elem` [0xA4, 0xA5, 0xAA, 0xAB] =
          let s = if even op then 8 else osz p
              kw = sizeKw s
          in case op of
               0xA4 -> mk p Movs [S "BYTE PTR es:[rdi]", S "BYTE PTR ds:[rsi]"] i
               0xA5 -> mk p Movs [S (kw ++ "es:[rdi]"), S (kw ++ "ds:[rsi]")] i
               0xAA -> mk p Stos [S "BYTE PTR es:[rdi]", R 0 8] i
               _    -> mk p Stos [S (kw ++ "es:[rdi]"), R 0 s] i
      | op >= 0xB0 && op <= 0xB7 = do { v <- s8 i; mk p Mov [reg p 8 (fromIntegral op - 0xB0 + rexB p), I v 8] (i + 1) }
      | op >= 0xB8 && op <= 0xBF =
          let r = fromIntegral op - 0xB8 + rexB p in
          if rexW p then do { v <- le 8 i; mk p Movabs [R r 64, I v 64] (i + 8) }
          else if p66 p then do { v <- s16 i; mk p Mov [R r 16, I v 16] (i + 2) }
          else do { v <- le 4 i; mk p Mov [R r 32, I v 32] (i + 4) }
      | op == 0xC0 = do { (r, rm, _, j) <- modrm i p; v <- u8 j; mk p (shifts !! (r .&. 7)) [rm 8, I v 8] (j + 1) }
      | op == 0xC1 = do { (r, rm, _, j) <- modrm i p; v <- u8 j; mk p (shifts !! (r .&. 7)) [rm (osz p), I v 8] (j + 1) }
      | op == 0xD0 = do { (r, rm, _, j) <- modrm i p; mk p (shifts !! (r .&. 7)) [rm 8, One] j }
      | op == 0xD1 = do { (r, rm, _, j) <- modrm i p; mk p (shifts !! (r .&. 7)) [rm (osz p), One] j }
      | op == 0xD2 = do { (r, rm, _, j) <- modrm i p; mk p (shifts !! (r .&. 7)) [rm 8, R 1 8] j }
      | op == 0xD3 = do { (r, rm, _, j) <- modrm i p; mk p (shifts !! (r .&. 7)) [rm (osz p), R 1 8] j }
      | op == 0xC2 = do { v <- le 2 i; mk p Ret [I v 16] (i + 2) }
      | op == 0xC3 = mk p Ret [] i
      | op == 0xC6 = do { (r, rm, _, j) <- modrm i p; v <- s8 j; if r .&. 7 /= 0 then Nothing else mk p Mov [rm 8, I v 8] (j + 1) }
      | op == 0xC7 = do { (r, rm, _, j) <- modrm i p; (v, n) <- immz p j; if r .&. 7 /= 0 then Nothing else mk p Mov [rm (osz p), I v (osz p)] (j + n) }
      | op == 0xC9 = mk p Leave [] i
      | op == 0xCC = mk p Int3 [] i
      | op == 0xE8 = do { t <- rel32 i; mk p Call [t] (i + 4) }
      | op == 0xE9 = do { t <- rel32 i; mk p Jmp [t] (i + 4) }
      | op == 0xEB = do { t <- rel8 i; mk p Jmp [t] (i + 1) }
      | op == 0xF4 = mk p Hlt [] i
      | op == 0xF6 || op == 0xF7 = do
          (r, rm, _, j) <- modrm i p
          let s = if op == 0xF6 then 8 else osz p
          case r .&. 7 of
            k | k < 2 -> if s == 8 then do { v <- s8 j; mk p Test [rm s, I v s] (j + 1) }
                                   else do { (v, n) <- immz p j; mk p Test [rm s, I v s] (j + n) }
            k -> mk p ([Test, Test, Not, Neg, Mul, Imul, Div, Idiv] !! k) [rm s] j
      | op == 0xFE = do { (r, rm, _, j) <- modrm i p; case r .&. 7 of { 0 -> mk p Inc [rm 8] j; 1 -> mk p Dec [rm 8] j; _ -> Nothing } }
      | op == 0xFF = do
          (r, rm, _, j) <- modrm i p
          case r .&. 7 of
            0 -> mk p Inc [rm (osz p)] j
            1 -> mk p Dec [rm (osz p)] j
            2 -> mk p Call [rm 64] j
            4 -> mk p Jmp [rm 64] j
            6 -> mk p Push [rm 64] j
            _ -> Nothing
      | op == 0xF8 = mk p Clc [] i
      | op == 0xF9 = mk p Stc [] i
      | op == 0xFC = mk p Cld [] i
      | op == 0xFD = mk p Std [] i
      | otherwise = Nothing

    -- two-byte opcodes (0F xx) ---------------------------------------------
    two i p op
      | op == 0x05 = mk p Syscall [] i
      | op == 0x0B = mk p Ud2 [] i
      | op == 0x1E, pF3 p = do
          b <- byteAt i
          case b of { 0xFA -> mk p Endbr64 [] (i + 1); 0xFB -> mk p Endbr32 [] (i + 1); _ -> Nothing }
      | op == 0x1F = do { (_, rm, _, j) <- modrm i p; mk p Nop [rm (osz p)] j }
      | op >= 0x40 && op <= 0x4F = do
          (r, rm, _, j) <- modrm i p
          let c = fromIntegral op - 0x40
          mk p (Cmovcc c) [reg p (osz p) r, rm (osz p)] j
      | op >= 0x80 && op <= 0x8F = do { t <- rel32 i; mk p (Jcc (fromIntegral op - 0x80)) [t] (i + 4) }
      | op >= 0x90 && op <= 0x9F = do
          (_, rm, _, j) <- modrm i p
          let c = fromIntegral op - 0x90
          mk p (Setcc c) [rm 8] j
      | op == 0xA2 = mk p Cpuid [] i
      | op == 0xA3 = do { (r, rm, _, j) <- modrm i p; mk p Bt [rm (osz p), reg p (osz p) r] j }
      | op == 0xAB = do { (r, rm, _, j) <- modrm i p; mk p Bts [rm (osz p), reg p (osz p) r] j }
      | op == 0xB3 = do { (r, rm, _, j) <- modrm i p; mk p Btr [rm (osz p), reg p (osz p) r] j }
      | op == 0xBB = do { (r, rm, _, j) <- modrm i p; mk p Btc [rm (osz p), reg p (osz p) r] j }
      | op == 0xA4 = do { (r, rm, _, j) <- modrm i p; v <- u8 j; mk p Shld [rm (osz p), reg p (osz p) r, I v 8] (j + 1) }
      | op == 0xA5 = do { (r, rm, _, j) <- modrm i p; mk p Shld [rm (osz p), reg p (osz p) r, R 1 8] j }
      | op == 0xAC = do { (r, rm, _, j) <- modrm i p; v <- u8 j; mk p Shrd [rm (osz p), reg p (osz p) r, I v 8] (j + 1) }
      | op == 0xAD = do { (r, rm, _, j) <- modrm i p; mk p Shrd [rm (osz p), reg p (osz p) r, R 1 8] j }
      | op == 0xAF = do { (r, rm, _, j) <- modrm i p; mk p Imul [reg p (osz p) r, rm (osz p)] j }
      | op == 0xB6 = do { (r, rm, _, j) <- modrm i p; mk p Movzx [reg p (osz p) r, rm 8] j }
      | op == 0xB7 = do { (r, rm, _, j) <- modrm i p; mk p Movzx [reg p (osz p) r, rm 16] j }
      | op == 0xBE = do { (r, rm, _, j) <- modrm i p; mk p Movsx [reg p (osz p) r, rm 8] j }
      | op == 0xBF = do { (r, rm, _, j) <- modrm i p; mk p Movsx [reg p (osz p) r, rm 16] j }
      | op == 0xB8, pF3 p = do { (r, rm, _, j) <- modrm i p; mk p Popcnt [reg p (osz p) r, rm (osz p)] j }
      | op == 0xBA = do
          (r, rm, _, j) <- modrm i p
          v <- u8 j
          case r .&. 7 of
            k | k >= 4 -> mk p ([Bt, Bts, Btr, Btc] !! (k - 4)) [rm (osz p), I v 8] (j + 1)
            _ -> Nothing
      | op == 0xBC = do { (r, rm, _, j) <- modrm i p; mk p (if pF3 p then Tzcnt else Bsf) [reg p (osz p) r, rm (osz p)] j }
      | op == 0xBD = do { (r, rm, _, j) <- modrm i p; mk p (if pF3 p then Lzcnt else Bsr) [reg p (osz p) r, rm (osz p)] j }
      | op >= 0xC8 && op <= 0xCF = mk p Bswap [R (fromIntegral op - 0xC8 + rexB p) (osz p)] i
      | otherwise = Nothing

-- ---------------------------------------------------------------------------
-- text

condName :: Int -> String
condName c = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"] !! (c .&. 15)

regName :: Int -> Int -> String
regName s n = case s of
  64 -> r64 !! n
  32 -> if n < 8 then ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"] !! n else 'r' : show n ++ "d"
  16 -> if n < 8 then ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"] !! n else 'r' : show n ++ "w"
  _  -> if n < 8 then ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"] !! n else 'r' : show n ++ "b"
  where r64 = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

sizeKw :: Int -> String
sizeKw s = case s of
  8 -> "BYTE PTR "; 16 -> "WORD PTR "; 32 -> "DWORD PTR "; 64 -> "QWORD PTR "; _ -> ""

hex :: Integer -> String
hex v = "0x" ++ showHex v ""

formatD :: D -> String
formatD d = unwords (dPfx d ++ [mnText (dMn d)]) ++ (if null (dOps d) then "" else " " ++ intercalate "," (map fmt (dOps d)))
            ++ concat [ "        # " ++ showHex a "" | M m <- dOps d, Just a <- [mRip m] ]
  where
    fmt o = case o of
      R n s -> regName s n
      RH n  -> ["ah", "ch", "dh", "bh"] !! n
      I v s -> hex (v `mod` (2 ^ s))
      One   -> "1"
      T a   -> showHex a ""
      S t   -> t
      M m   -> sizeKw (mSize m) ++ maybe "" (++ ":") (mSeg m) ++ inner m
    inner m = case (mBase m, mIdx m, mRip m) of
      (_, _, Just _)          -> "[rip" ++ disp (mDisp m) ++ "]"
      (Nothing, Nothing, _)   -> (if mSeg m == Nothing then "ds:" else "") ++ maybe "0x0" hex32 (mDisp m)
      (b, ix, _) ->
        "[" ++ intercalate "+" ([regName 64 r | Just r <- [b]] ++ [regName 64 r ++ "*" ++ show sc | Just (r, sc) <- [ix]])
        ++ disp (mDisp m) ++ "]"
    disp Nothing = ""
    disp (Just k) | k < 0     = "-" ++ hex (negate k)
                  | otherwise = "+" ++ hex k
    hex32 k = hex (k `mod` (2 ^ (64 :: Int)))
