-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | ARMv7-M Thumb-2 plugin (Cortex-M3, e.g. the STM32F103 COM board).
--
-- Byte-addressed, little-endian, instructions are one or two halfwords.
-- Decoding is in "Disasm.ISA.Thumb2.Decode"; this module adds what needs
-- context: the IT block an instruction sits in.
--
-- IT state without a sweep: 'isaDecode' is called per address (the
-- decompiler follows control flow, it does not sweep), so the decoder
-- looks back itself. An instruction is inside an IT block when one of the
-- four halfword positions before it holds an IT instruction from which
-- whole instructions step exactly onto it within the block's length. The
-- nearest such IT wins. This reproduces what a linear sweep tracks.
--
-- Text follows LLVM/capstone unified syntax, so a listing can be diffed
-- against capstone (tools/arm_check.py).
module Disasm.ISA.Thumb2
  ( isa
  , itCondAt
  , fetch
  ) where

import           Data.Bits ((.&.), (.|.), complement, shiftL, testBit)
import           Data.List (intercalate)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgBase, imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa(Isa, isaAlign, isaDecode, isaEndian, isaFormat, isaName, isaSem, isaUnit)
  , MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Operand(Addr, Field, Imm, Mem, Raw, Reg, RegList, Rel, Shifted)
  )
import           Disasm.ISA.Thumb2.Decode
  ( D(dCond, dFlags, dLen, dMn, dNote, dOps, dWide)
  , Flags(S, S16)
  , condName
  , decode
  , is32
  )
import qualified Disasm.ISA.Thumb2.Mn as Mn
import qualified Disasm.ISA.Thumb2.Sem as Sem
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "Thumb2"
  , isaUnit   = ByteAddressed
  , isaEndian = LittleEndian
  , isaDecode = decodeAt
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 2
  }

-- | Little-endian halfword at a byte address.
fetch :: Image -> Word64 -> Maybe Word16
fetch img a = do
  lo <- imgRead img a
  hi <- imgRead img (a + 1)
  pure (lo .|. (hi `shiftL` 8))

decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = case fetch img a of
  Nothing  -> Left (DecodeError a "fetch past end of image")
  Just hw1 ->
    let mhw2 = if is32 hw1 then fetch img (a + 2) else Nothing
    in Right $ case decode a hw1 mhw2 of
         Nothing -> placeholder a hw1
         Just d  ->
           let cond = case dCond d of
                        Just c  -> Just c
                        Nothing | isIt d    -> Nothing
                                | otherwise -> itCondAt img a
               inIt = itCondAt img a /= Nothing
           in Instruction
                { insnAddr     = a
                , insnUnits    = dLen d
                , insnMnemonic = mnemonic d inIt cond
                , insnOps      = dOps d ++ literal img a d ++ switchTable img a d
                , insnRaw      = hw1 : [w | Just w <- [mhw2], dLen d == 4]
                , insnComment  = dNote d
                }
  where isIt d = case dMn d of { Mn.It _ -> True; _ -> False }

-- | A PC-relative load from flash: attach the value it loads, as
-- @Field "literal" v@ (shown as a "; =0x..." comment, used by the
-- semantics). Flash is read-only at run time, so the value is exact.
literal :: Image -> Word64 -> D -> [Operand]
literal img a d = case (dMn d, dOps d) of
  (mn, [_, Mem "pc" off Offset]) | Just n <- size mn ->
    let base = (a + 4) .&. complement 3
        ea   = case off of
                 ImmOff True k -> base - fromIntegral k
                 ImmOff _ k    -> base + fromIntegral k
                 _             -> base
        rd k = fromIntegral <$> imgRead img (ea + k) :: Maybe Integer
    in case mapM rd [0 .. n - 1] of
         Just bs -> [Field "literal" (sum [b * 256 ^ i | (i, b) <- zip [0 :: Int ..] bs])]
         Nothing -> []
  _ -> []
  where size mn = lookup mn [(Mn.Ldr, 4), (Mn.Ldrh, 2), (Mn.Ldrb, 1)]

-- | TBB/TBH [pc, rm]: read the jump table that follows the instruction
-- and attach each case's target as @Field "case" t@. The table has no
-- length field; it ends where the earliest case target begins (the code
-- a compiler places right after it), capped at 256 entries.
--
-- When the bounds check right before it is the usual @cmp rm, #n@ followed
-- by @bhs@/@bhi@ to the default, that gives the exact length instead. The
-- check can also end in a jump to the table (@cmp; bhs default; b table@).
switchTable :: Image -> Word64 -> D -> [Operand]
switchTable img a d = case (dMn d, dOps d) of
  (Mn.Tbb, [Mem "pc" (RegOff rm _) _]) -> go 1 0 maxBound (cap rm) []
  (Mn.Tbh, [Mem "pc" (RegOff rm _) _]) -> go 2 0 maxBound (cap rm) []
  _ -> []
  where
    tbl = a + 4
    cap rm = case (check rm a, [ check rm s | s <- jumpsHere ]) of
      (Just n, _)                                 -> n
      (_, ns@(_ : _)) | Just ks <- sequence ns -> maximum ks
      _                                           -> 256
    -- unconditional jumps to the table's instruction, from shortly before it
    jumpsHere = [ s | k <- [1 .. 128], let s = a - 2 * k, s < a, Just b <- [at s]
                    , dMn b == Mn.B, dLen b == 2, dCond b == Nothing, dOps b == [Addr a] ]
    -- the bounds check that ends right before an address
    check rm s = case [ if c == 8 then n + 1 else n
                  | p <- [s - 2, s - 4], Just b <- [at p], dMn b == Mn.B, fromIntegral (dLen b) == s - p
                  , Just c <- [dCond b], c `elem` [2, 8]
                      , q <- [p - 2, p - 4], Just k <- [at q], dMn k == Mn.Cmp, fromIntegral (dLen k) == p - q
                      , [Reg r, Imm n] <- [dOps k], r == rm ] of
               (n : _) | n > 0 -> Just (fromInteger n)
               _ -> Nothing
    at p = do { h1 <- fetch img p; decode p h1 (fetch img (p + 2)) }
    go :: Word64 -> Word64 -> Word64 -> Word64 -> [Word64] -> [Operand]
    go sz i lim lenLim acc
      | i >= lenLim || (lenLim == 256 && tbl + i * sz >= lim) = [Field "case" (toInteger t) | t <- reverse acc]
      | otherwise = case entry sz (tbl + i * sz) of
          Nothing -> [Field "case" (toInteger t) | t <- reverse acc]
          Just e  -> let t = tbl + 2 * e in go sz (i + 1) (min lim t) lenLim (t : acc)
    entry 1 p = fromIntegral <$> imgRead img p
    entry _ p = do { lo <- imgRead img p; hi <- imgRead img (p + 1); pure (fromIntegral lo + 256 * fromIntegral hi) }

-- | Unknown or UNDEFINED encodings: one halfword, as capstone's skipdata.
placeholder :: Word64 -> Word16 -> Instruction
placeholder a hw = Instruction
  { insnAddr = a, insnUnits = 2, insnMnemonic = ".byte"
  , insnOps = [Raw (hexB (hw .&. 0xFF) ++ ", " ++ hexB (hw `div` 256))]
  , insnRaw = [hw], insnComment = Nothing }
  where hexB b = "0x" ++ (if b < 16 then "0" else "") ++ showHex b ""

-- | Condition imposed by an enclosing IT block, if any.
-- The IT is up to 14 bytes back: itself, and three 4-byte instructions.
itCondAt :: Image -> Word64 -> Maybe Int
itCondAt img a = firstJust [ fromIt p | k <- [1 .. 7 :: Int], let p = a - fromIntegral (2 * k)
                                       , p >= imgBase img, p < a ]
  where
    fromIt p = do
      hw <- fetch img p
      let fc = fromIntegral ((hw `div` 16) .&. 0xF) :: Int
          mask = fromIntegral (hw .&. 0xF) :: Int
      if hw .&. 0xFF00 /= 0xBF00 || mask == 0 then Nothing else do
        let len = 4 - length (takeWhile (not . testBit mask) [0 .. 3])
        idx <- walk (p + 2) 0
        if idx >= len then Nothing else
          let b = if idx == 0 then testBit fc 0 else testBit mask (4 - idx)
          in Just ((fc .&. 0xE) .|. (if b then 1 else 0))
    -- count whole instructions from q until a; must land exactly on a
    walk q n
      | q == a    = Just n
      | q > a     = Nothing
      | otherwise = do
          hw <- fetch img q
          walk (q + (if is32 hw then 4 else 2)) (n + 1 :: Int)
    firstJust xs = case [x | Just x <- xs] of { (x:_) -> Just x; [] -> Nothing }

mnemonic :: D -> Bool -> Maybe Int -> String
mnemonic d inIt cond =
  Mn.mnText (dMn d)
  ++ (case dFlags d of { S -> "s"; S16 | not inIt -> "s"; _ -> "" })
  ++ maybe "" condName cond
  ++ (if dWide d then ".w" else "")

-- | capstone's operand text.
format :: Instruction -> String
format insn = insnMnemonic insn ++ " " ++ intercalate ", " (map (fmtOp dual) ops) ++ lit
  where
    ops = [o | o <- insnOps insn, not (isLit o)]
    lit = concat [" ; =0x" ++ showHex v "" | Field "literal" v <- insnOps insn]
          ++ (case [() | Field "case" _ <- insnOps insn] of { [] -> ""; cs -> " ; switch, " ++ show (length cs) ++ " cases" })
    isLit (Field "literal" _) = True
    isLit (Field "case" _)    = True
    isLit _                   = False
    dual = take 3 (insnMnemonic insn) `elem` ["ldr", "str"] && take 1 (drop 3 (insnMnemonic insn)) == "d"

-- | @dual@: LDRD/STRD print a negative offset in hex even below 10.
fmtOp :: Bool -> Operand -> String
fmtOp dual o = case o of
  Reg x           -> x
  Imm n           -> immS n
  Addr t          -> "#0x" ++ showHex t ""
  Rel n           -> immS n
  Field n v       -> n ++ "=" ++ show v
  Shifted x "rrx" _ -> x ++ ", rrx"
  Shifted x k n   -> x ++ ", " ++ k ++ " #" ++ show n
  RegList rs      -> "{" ++ intercalate ", " rs ++ "}"
  Mem b off mode  -> case mode of
    Offset    -> "[" ++ b ++ offS off ++ "]"
    PreIndex  -> "[" ++ b ++ offS off ++ "]!"
    PostIndex -> "[" ++ b ++ "]" ++ offS off
  Raw s           -> s
  where
    offS NoOff          = ""
    offS (ImmOff True n) | dual = ", #-0x" ++ showHex n ""
    offS (ImmOff neg n) = ", " ++ (if neg then "#-" ++ drop 1 (immS n) else immS n)
    offS (RegOff x 0)   = ", " ++ x
    offS (RegOff x k)   = ", " ++ x ++ ", lsl #" ++ show k

-- | capstone prints immediates above 9 in hex.
immS :: Integer -> String
immS n
  | n < 0     = "#-" ++ drop 1 (immS (negate n))
  | n > 9     = "#0x" ++ showHex n ""
  | otherwise = '#' : show n
