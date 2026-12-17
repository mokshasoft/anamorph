-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The devices of a chip: what is at which address, how wide each
-- register is, and what it is called.
--
-- One table gives both the names in the printed C and the declarations
-- that make them mean something ('declarations'). A name stands for an
-- access of one width, so there is no way to ask for a register's name
-- without saying how much of it is accessed: 'access' gives an expression
-- for exactly those bits.
module Disasm.Chip
  ( Chip(..)
  , Style(..)
  , Block(..)
  , Reg(..)
  , regs
  , access
  , base
  , device
  , declarations
  ) where

import           Data.Char (isDigit)
import           Data.Function (on)
import           Data.List (dropWhileEnd, find, groupBy, sortOn)
import           Disasm.IR (Device(Device), MemSym(MemIO), unitsIn)
import           Numeric (showHex)

data Chip = Chip
  { chUnit   :: !Int      -- ^ bits in an address unit
  , chStyle  :: !Style
  , chBlocks :: [Block]
  }

-- | What the name of a block is in the vendor's headers.
data Style
  = Pointers              -- ^ a pointer, @GPIOB->ODR@ (CMSIS)
  | Objects               -- ^ a variable, @SciaRegs.SCICTL1@ (TI); a register of
                          --   two words is a union, @GpioDataRegs.GPASET.all@,
                          --   @GpioDataRegs.GPASET.half.MSW@
  deriving (Eq)

data Block = Block
  { bkName :: !String
  , bkBase :: !Integer
  , bkSize :: !Integer    -- ^ in address units
  , bkRegs :: [Reg]       -- ^ by offset, not overlapping
  }

data Reg = Reg
  { rgOffset :: !Integer  -- ^ in address units
  , rgName   :: !String   -- ^ a member: @ODR@, @IP[3]@ or @MBOX1.MDL@
  , rgBits   :: !Int
  }

-- | Registers of one width.
regs :: Int -> [(Integer, String)] -> [Reg]
regs n rs = [ Reg o r n | (o, r) <- rs ]

-- | An lvalue for the n bits at an address, if a device is there. (Nothing
-- for part of an address unit: no C has an lvalue for that.)
access :: Chip -> Integer -> Int -> Maybe MemSym
access c _ n | n `mod` chUnit c /= 0 = Nothing
access c a n = do
  b <- find (\b -> a >= bkBase b && a < bkBase b + bkSize b) (chBlocks c)
  let o = a - bkBase b
      within r = o >= rgOffset r && o < rgOffset r + unitsIn (chUnit c) (rgBits r)
      size = unitsIn (chUnit c) n
  MemIO <$> case find within (bkRegs b) of
    Just r | o == rgOffset r, rgBits r == n -> Just (member b r ++ (if halves c r then ".all" else ""))
           | halves c r, 2 * n == rgBits r -> Just (member b r ++ (if o == rgOffset r then ".half.LSW" else ".half.MSW"))
           | Just t <- part (o - rgOffset r) size ('&' : member b r) -> Just t
    _ -> part o size (pointer c b)
  where
    member b r = bkName b ++ (case chStyle c of { Pointers -> "->"; Objects -> "." }) ++ rgName r
    part o size p = case o `divMod` size of
      (0, 0) -> Just ("*(" ++ volatile ++ ")" ++ p)
      (k, 0) -> Just ("((" ++ volatile ++ ")" ++ p ++ ")[" ++ show k ++ "]")
      _      -> Nothing
    volatile = "volatile uint" ++ show n ++ "_t *"

-- | Is the register a union of the whole and its two words?
halves :: Chip -> Reg -> Bool
halves c r = chStyle c == Objects && rgBits r == 2 * chUnit c

-- | A constant that is where a block starts, as a pointer.
base :: Chip -> Integer -> Maybe MemSym
base c a = MemIO . pointer c <$> find ((== a) . bkBase) (chBlocks c)

pointer :: Chip -> Block -> String
pointer c b = case chStyle c of { Pointers -> bkName b; Objects -> '&' : bkName b }

-- | The device that starts at an address, if its registers are known.
device :: Chip -> Integer -> Maybe Device
device c a = case [ b | b <- chBlocks c, bkBase b == a, not (null (bkRegs b)) ] of
  b : _ -> Just (Device (structOf c b) (maximum [ o + units r | (o, r) <- rs b ])
                        [ (o, rgBits r, rgName r ++ (if halves c r then ".all" else "")) | (o, r) <- rs b ])
  [] -> Nothing
  where
    rs b = [ (rgOffset r, r) | r <- bkRegs b ]
    units r = unitsIn (chUnit c) (rgBits r)

-- | The struct of a block. Those with the same registers have one, called
-- by what their names have in common: GPIO_regs.
structOf :: Chip -> Block -> String
structOf c b = stem ++ "_regs"
  where
    alike = [ bkName x | x <- chBlocks c, layout x == layout b ]
    layout x = [ (rgOffset r, rgName r, rgBits r) | r <- bkRegs x ]
    stem = case alike of
      [n] -> n
      n : _ | length common > 1 -> common
            | otherwise -> dropWhileEnd isDigit n
      [] -> bkName b
    common = foldr1 (\x y -> map fst (takeWhile (uncurry (==)) (zip x y))) alike

-- | C declarations of the blocks, and of the structs, whose name is asked for.
declarations :: Chip -> (String -> Bool) -> [String]
declarations c wanted = concat [ struct b | (b, _) <- firsts [ (b, tag b) | b <- chBlocks c, not (null (bkRegs b)), wanted (bkName b) || wanted (tag b) ] ]
                        ++ [ define b | b <- chBlocks c, wanted (bkName b), not (null (bkRegs b)) ]
                        ++ [ bare b | b <- chBlocks c, wanted (bkName b), null (bkRegs b) ]
  where
    struct b = [ "struct " ++ tag b ++ " {" ] ++ map ("    " ++) (members 0 (sortOn rgOffset (bkRegs b))) ++ [ "};" ]
    tag = structOf c
    firsts xs = [ x | (i, x) <- zip [0 :: Int ..] xs, snd x `notElem` map snd (take i xs) ]
    define b = "#define " ++ bkName b ++ " " ++ object b ("struct " ++ tag b)
    -- nothing is known of what is in it
    bare b = "#define " ++ bkName b ++ " " ++ object b (ctype (chUnit c))
    object b t = (case chStyle c of { Pointers -> "("; Objects -> "(*" }) ++ "(volatile " ++ t ++ " *)0x" ++ showHex (bkBase b) ")"
    ctype n = "uint" ++ show n ++ "_t"
    units r = unitsIn (chUnit c) (rgBits r)
    -- the members from this offset on, arrays and inner structs together
    members _ [] = []
    members o rs@(r : _)
      | rgOffset r > o = (ctype (chUnit c) ++ " reserved" ++ showHex o ("[" ++ show (rgOffset r - o) ++ "];")) : members (rgOffset r) rs
    members o rs = case groupBy ((==) `on` (outer . rgName)) rs of
      (g@(r : _) : _) | '.' `elem` rgName r ->
        ("struct { " ++ unwords (members (rgOffset r) [ x { rgName = drop 1 (dropWhile (/= '.') (rgName x)) } | x <- g ]) ++ " } " ++ outer (rgName r) ++ ";")
          : members (end g) (drop (length g) rs)
                      | '[' `elem` rgName r ->
        (ctype (rgBits r) ++ " " ++ outer (rgName r) ++ "[" ++ show (length g) ++ "];") : members (end g) (drop (length g) rs)
                      | halves c r ->
        ("union { " ++ ctype (rgBits r) ++ " all; struct { " ++ ctype (chUnit c) ++ " LSW, MSW; } half; } " ++ rgName r ++ ";") : members (end [r]) (drop 1 rs)
                      | otherwise -> (ctype (rgBits r) ++ " " ++ rgName r ++ ";") : members (end [r]) (drop 1 rs)
      _ -> members o []
    end g = let r = last g in rgOffset r + units r
    outer = takeWhile (`notElem` "[.")
