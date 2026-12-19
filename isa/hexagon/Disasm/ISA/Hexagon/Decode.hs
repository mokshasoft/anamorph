-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Hexagon packets, decoded from the table LLVM's Hexagon.td gives
-- ("Disasm.ISA.Hexagon.Tables", isa/hexagon/tools/gen_hexagon_tables.py).
--
-- A __packet__ is one to four 32-bit words that run together; it is the unit
-- of decoding and of jumps. Bits 15:14 of each word (the parse bits) say
-- where it ends: @11@ ends it, @00@ is a duplex (two 13-bit
-- sub-instructions in one word), which ends it too; @10@ in the first word
-- marks the end of the inner hardware loop, in the second the end of the
-- outer one, and is not allowed further on. Everything pc-relative is
-- relative to the packet's first word.
--
-- A __constant extender__ (@immext@, A4_ext) gives the upper 26 bits of the
-- one operand the next word may extend; that operand then takes only its
-- low 6 bits from its own field, unscaled. In a duplex it extends the high
-- sub-instruction (slot 1).
--
-- A __new value__ (@r2.new@ in a store or a compare-and-jump) names its
-- producer by distance: field bits 2:1 count the instructions before it in
-- the packet, extenders not counted.
--
-- What this decodes is what LLVM's disassembler (HexagonDisassembler.cpp)
-- decodes, and fails where it fails, except for the checks on whole packets
-- that it makes afterwards (HexagonMCChecker: two writes of one register,
-- slots, and so on), which are not here: a packet that breaks one of those
-- still decodes.
module Disasm.ISA.Hexagon.Decode
  ( Insn(..)
  , Val(..)
  , Slot(..)
  , Packet(..)
  , Row(..)
  , Space(..)
  , Spec(..)
  , Kind(..)
  , ExtSpec(..)
  , rowOf
  , packetStart
  , decodePacket
  , render
  , slotInsns
  ) where

import           Data.Array (Array, (!), accumArray, bounds, listArray)
import           Data.Bits ((.&.), (.|.), popCount, shiftL, shiftR, testBit)
import           Data.Char (isAlphaNum)
import           Data.List (sortOn)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust)
import           Data.Word (Word32, Word64)
import           Disasm.ISA.Hexagon.Op
  ( Op
        ( A4_ext, L2_deallocframe, L4_return, L4_return_f, L4_return_fnew_pnt, L4_return_fnew_pt,
          L4_return_map_to_raw_f, L4_return_map_to_raw_fnew_pnt, L4_return_map_to_raw_fnew_pt,
          L4_return_map_to_raw_t, L4_return_map_to_raw_tnew_pnt, L4_return_map_to_raw_tnew_pt,
          L4_return_t, L4_return_tnew_pnt, L4_return_tnew_pt, L6_deallocframe_map_to_raw,
          L6_return_map_to_raw, S2_allocframe, S6_allocframe_to_raw )
  )
import           Disasm.ISA.Hexagon.Tables (classes, rows)
import           Numeric (readHex, showHex)

-- | Which decoder table a row is in.
data Space = Normal | MustExtend | SubA | SubL1 | SubL2 | SubS1 | SubS2 | Renamed
  deriving (Eq, Show)

-- | How an operand is read from its field.
data Kind
  = KReg String        -- ^ a register of this class
  | KSigned Int        -- ^ signed, sign-extended from this many bits
  | KSignedExt         -- ^ signed, as many bits as the extent
  | KUnsigned
  | KBranch            -- ^ pc-relative (to the packet), signed
  | KMinus1            -- ^ the constant -1, no field
  | KSgp               -- ^ the register pair sgp1:0, no field
  | KTied Int          -- ^ the same as an earlier operand
  deriving (Eq, Show)

-- | An operand: its name in the assembly text, and its field: runs of
-- (instruction bit, length, value bit).
data Spec = Spec { spName :: String, spKind :: Kind, spRuns :: [(Int, Int, Int)] }
  deriving (Eq, Show)

-- | The operand a constant extender extends.
data ExtSpec = ExtSpec
  { exIdx :: !Int, exSigned :: !Bool, exBits :: !Int, exAlign :: !Int
  , exAlways :: !Bool    -- ^ only ever decoded with an extender
  } deriving (Eq, Show)

data Row = Row
  { rSpace   :: !Space
  , rValue   :: !Word32
  , rMask    :: !Word32
  , rExt     :: !(Maybe ExtSpec)
  , rNewOp   :: !Int       -- ^ the operand that reads a new value, or -1
  , rNewProd :: !Int       -- ^ the operand whose register is the new value it makes, or -1
  , rAsm     :: String
  , rSpecs   :: [Spec]
  } deriving (Eq, Show)

-- | A decoded operand.
data Val = VReg String | VImm Integer | VTarget Word64
  deriving (Eq, Show)

-- | One instruction: its operands in the order of 'rSpecs'.
data Insn = Insn
  { iOp       :: !Op
  , iVals     :: [Val]
  , iExtended :: !Bool     -- ^ its extendable operand has the value an extender gave
  } deriving (Eq, Show)

-- | One word of a packet.
data Slot = Single Insn | Duplex Insn Insn   -- ^ high (slot 1), low (slot 0)
  deriving (Eq, Show)

slotInsns :: Slot -> [Insn]
slotInsns (Single i) = [i]
slotInsns (Duplex h l) = [h, l]

data Packet = Packet
  { pkAddr  :: !Word64
  , pkWords :: [(Word32, Slot)]
  , pkLoop0 :: !Bool        -- ^ ends the inner hardware loop
  , pkLoop1 :: !Bool        -- ^ ends the outer one
  } deriving (Eq, Show)

------------------------------------------------------------------------------
-- The table

parseRow :: String -> Row
parseRow s = case splitOn '\t' s of
  [hdr, asm, ops] -> case words hdr of
    [sp, v, m, ext, nop, nprod] -> Row
      { rSpace = space sp, rValue = hex v, rMask = hex m, rExt = extSpec ext
      , rNewOp = read nop, rNewProd = read nprod, rAsm = asm
      , rSpecs = [ spec o | o <- splitOn ';' ops, not (null o) ] }
    _ -> bad
  _ -> bad
  where
    bad = error ("Hexagon table: bad row " ++ s)
    hex t = case readHex t of [(n, "")] -> n; _ -> bad
    space t = fromMaybe bad (lookup t [ ("N", Normal), ("M", MustExtend), ("A", SubA), ("L1", SubL1)
                                      , ("L2", SubL2), ("S1", SubS1), ("S2", SubS2), ("R", Renamed) ])
    extSpec "-" = Nothing
    extSpec t = case splitOn ',' t of
      (i : sg : b : a : more) -> Just (ExtSpec (read i) (sg == "1") (read b) (read a) (more == ["X"]))
      _ -> bad
    spec o = case splitOn ':' o of
      [n, k, rs] -> Spec n (kind k) [ run r | r <- splitOn ',' rs, not (null r) ]
      _ -> bad
    kind k = case splitOn '.' k of
      ["r", c] -> KReg c
      ["s", "x"] -> KSignedExt
      ["s", n] -> KSigned (read n)
      ["u"] -> KUnsigned
      ["b"] -> KBranch
      ["n1"] -> KMinus1
      ["sgp"] -> KSgp
      ["t", i] -> KTied (read i)
      _ -> bad
    run r = case splitOn '.' r of
      [a, b, c] -> (read a, read b, read c)
      _ -> bad

splitOn :: Char -> String -> [String]
splitOn c s = case break (== c) s of
  (a, []) -> [a]
  (a, _ : rest) -> a : splitOn c rest

table :: Array Int Row
table = listArray (0, length rows - 1) [ parseRow s | (_, s) <- rows ]

rowOf :: Op -> Row
rowOf op = table ! fromEnum op

-- | The rows of a space, most fixed bits first (no two rows of one space
-- match one word unless one has all the fixed bits of the other: the
-- generator checks it, and the more specific one is LLVM's choice too).
inSpace :: Space -> [(Op, Row)]
inSpace sp = sortOn (negate . popCount . rMask . snd) [ (op, r) | (op, _) <- rows, let r = rowOf op, rSpace r == sp ]

-- | Rows of a 32-bit space by bits 31:28 of the word.
byClass :: Space -> Array Int [(Op, Row)]
byClass sp = accumArray (flip (:)) [] (0, 15)
  [ (c, e) | e@(_, r) <- reverse (inSpace sp), c <- [0 .. 15]
  , let top = fromIntegral c `shiftL` 28, rMask r .&. top == rValue r .&. 0xF0000000 .&. rMask r ]

normalRows, extendRows :: Array Int [(Op, Row)]
normalRows = byClass Normal
extendRows = byClass MustExtend

subRows :: Space -> [(Op, Row)]
subRows sp = case sp of
  SubA -> subA; SubL1 -> subL1; SubL2 -> subL2; SubS1 -> subS1; _ -> subS2
  where
    subA = inSpace SubA; subL1 = inSpace SubL1; subL2 = inSpace SubL2
    subS1 = inSpace SubS1; subS2 = inSpace SubS2

regClasses :: M.Map String (Array Int String)
regClasses = M.fromList [ (c, listArray (0, length rs - 1) rs) | (c, rs) <- classes ]

------------------------------------------------------------------------------
-- Packets

-- | Where the packet that holds the word at this address starts: after the
-- nearest word before it, at most three back, that ends a packet. 'Nothing'
-- when the four words before it end none (the packet would be longer than
-- four words).
packetStart :: (Word64 -> Maybe Word32) -> Word64 -> Maybe Word64
packetStart fetch a = go (1 :: Int)
  where
    go k
      | toInteger a < 4 * toInteger k = Just (a - 4 * fromIntegral (k - 1))
      | otherwise = case fetch (a - 4 * fromIntegral k) of
          Nothing -> Just (a - 4 * fromIntegral (k - 1))
          Just w | ends w -> Just (a - 4 * fromIntegral (k - 1))
                 | k == 4 -> Nothing
                 | otherwise -> go (k + 1)

ends :: Word32 -> Bool
ends w = let p = parseBits w in p == 0 || p == 3

parseBits :: Word32 -> Word32
parseBits w = (w `shiftR` 14) .&. 3

-- | Decode the packet that starts at this address.
decodePacket :: (Word64 -> Maybe Word32) -> Word64 -> Either String Packet
decodePacket fetch start = go 0 start [] False False
  where
    go :: Int -> Word64 -> [(Word32, Slot)] -> Bool -> Bool -> Either String Packet
    go idx a prev l0 l1 = do
      w <- maybe (Left "past the end of the image") Right (fetch a)
      if idx >= 4 then Left "a packet of more than four words" else pure ()
      (l0', l1') <- if parseBits w /= 2 then pure (l0, l1)
                    else case idx of
                      0 -> pure (True, l1)
                      1 -> pure (l0, True)
                      _ -> Left "an end of loop after the second word"
      let slots = map snd prev
          ext = case slots of
            Single (Insn A4_ext [VImm u] _) : _ -> Just u
            _ -> Nothing
      slot <- maybe (Left ("no instruction: 0x" ++ showHex w "")) Right (decodeSlot start ext slots w)
      if ends w
        then pure (Packet start [ (x, remap s) | (x, s) <- reverse ((w, slot) : prev) ] l0' l1')
        else go (idx + 1) (a + 4) ((w, slot) : prev) l0' l1'

-- | What LLVM's disassembler renames after a packet (remapInstruction):
-- allocframe on r29, deallocframe and dealloc_return on r31:30 and r30, are
-- written without them.
remap :: Slot -> Slot
remap (Single i@(Insn op vs e)) = Single $ case (op, vs) of
  (S2_allocframe, VReg "r29" : _ : rest) -> Insn S6_allocframe_to_raw rest e
  (L2_deallocframe, [VReg "r31:30", VReg "r30"]) -> Insn L6_deallocframe_map_to_raw [] e
  (L4_return, [VReg "r31:30", VReg "r30"]) -> Insn L6_return_map_to_raw [] e
  (_, [VReg "r31:30", p, VReg "r30"]) | Just op' <- lookup op conditional -> Insn op' [p] e
  _ -> i
  where
    conditional =
      [ (L4_return_t, L4_return_map_to_raw_t), (L4_return_f, L4_return_map_to_raw_f)
      , (L4_return_tnew_pt, L4_return_map_to_raw_tnew_pt), (L4_return_fnew_pt, L4_return_map_to_raw_fnew_pt)
      , (L4_return_tnew_pnt, L4_return_map_to_raw_tnew_pnt), (L4_return_fnew_pnt, L4_return_map_to_raw_fnew_pnt) ]
remap s = s

-- | One word, given the packet's address, the extender before it, and the
-- words before it in the packet (the nearest first).
decodeSlot :: Word64 -> Maybe Integer -> [Slot] -> Word32 -> Maybe Slot
decodeSlot pc ext prev w
  | parseBits w == 0 = do
      let iclass = fromIntegral (((w `shiftR` 28) .&. 0xE) .|. ((w `shiftR` 13) .&. 1)) :: Int
      (lo, hi) <- lookup iclass duplexes
      -- the extender is the high one's (slot 1)
      l <- decodeIn (subRows lo) pc Nothing (w .&. 0x1FFF)
      h <- decodeIn (subRows hi) pc ext ((w `shiftR` 16) .&. 0x1FFF)
      accept h
      pure (Duplex h l)
  | otherwise = do
      let cls = fromIntegral (w `shiftR` 28)
          tryIn t = decodeIn (t ! cls) pc ext w
      i <- case ext of
        Just _ | Just i <- tryIn extendRows -> Just i
        _ -> tryIn normalRows
      i' <- newValue prev w i
      accept i'
      pure (Single i')
  where
    -- after an extender only what it can extend
    accept i = if isJust ext && rExt (rowOf (iOp i)) == Nothing then Nothing else Just ()

-- | The tables of the two halves of a duplex by its class (low, high).
duplexes :: [(Int, (Space, Space))]
duplexes =
  [ (0, (SubL1, SubL1)), (1, (SubL2, SubL1)), (2, (SubL2, SubL2)), (3, (SubA, SubA))
  , (4, (SubL1, SubA)), (5, (SubL2, SubA)), (6, (SubS1, SubA)), (7, (SubS2, SubA))
  , (8, (SubS1, SubL1)), (9, (SubS1, SubL2)), (10, (SubS1, SubS1)), (11, (SubS2, SubS1))
  , (12, (SubS2, SubL1)), (13, (SubS2, SubL2)), (14, (SubS2, SubS2)) ]

-- | The first row that matches, and its operands.
decodeIn :: [(Op, Row)] -> Word64 -> Maybe Integer -> Word32 -> Maybe Insn
decodeIn rs pc ext w = case [ e | e@(_, r) <- rs, w .&. rMask r == rValue r ] of
  (op, r) : _ -> do
    vs <- operands r pc ext w
    let e = maybe False exAlways (rExt r) || (isJust ext && isJust (rExt r))
    pure (Insn op vs e)
  [] -> Nothing

field :: Word32 -> [(Int, Int, Int)] -> Integer
field w runs = sum [ toInteger ((w `shiftR` ib) .&. (bit' len - 1)) `shiftL` vb | (ib, len, vb) <- runs ]
  where bit' n = 1 `shiftL` n

operands :: Row -> Word64 -> Maybe Integer -> Word32 -> Maybe [Val]
operands r pc ext w = go 0 [] (rSpecs r)
  where
    go :: Int -> [Val] -> [Spec] -> Maybe [Val]
    go _ acc [] = Just (reverse acc)
    go k acc (s : more) = do
      v <- one k (reverse acc) s
      go (k + 1) (v : acc) more
    one k before (Spec _ kind runs) = let raw = field w runs in case kind of
      KReg c -> do
        regs <- M.lookup c regClasses
        let n = fromInteger (if c `elem` ["DoubleRegs", "SysRegs64"] then raw `shiftR` 1 else raw)
        if n < 0 || n > snd (bounds regs) || null (regs ! n) then Nothing else Just (VReg (regs ! n))
      KSigned n -> Just (VImm (sext 32 (full k (sext n raw))))
      KSignedExt -> Just (VImm (sext 32 (full k (sext 32 (sext extBits raw)))))
      KUnsigned -> Just (VImm (full k raw))
      KBranch -> let n = if extBits == 0 then 15 else extBits
                 in Just (VTarget (fromInteger ((full k (sext n raw) + toInteger pc) .&. 0xFFFFFFFF)))
      KMinus1 -> Just (VImm (-1))
      KSgp -> Just (VReg "s1:0")
      KTied i -> if i < length before then Just (before !! i) else Nothing
    extBits = maybe 0 exBits (rExt r)
    -- an extended operand: the extender's 26 bits, and 6 of its own
    full k v = case (ext, rExt r) of
      (Just upper, Just e) | exIdx e == k -> upper .|. ((v `shiftR` exAlign e) .&. 0x3F)
      _ -> v

sext :: Int -> Integer -> Integer
sext n x = let y = x .&. (2 ^ n - 1) in if n > 0 && testBit y (n - 1) then y - 2 ^ n else y

-- | The register a new-value operand names: the one the instruction it
-- counts back to makes (extenders do not count).
newValue :: [Slot] -> Word32 -> Insn -> Maybe Insn
newValue prev w i
  | k < 0 = Just i
  | otherwise = do
      let raw = field w (spRuns (rSpecs r !! k))
      if raw .&. 6 == 0 || raw .&. 1 /= 0 then Nothing else Just ()
      Insn pop pvs _ <- back (fromInteger ((raw .&. 6) `shiftR` 1)) 1 prev
      let np = rNewProd (rowOf pop)
      if np < 0 then Nothing else Just ()
      pure i { iVals = [ if j == k then pvs !! np else v | (j, v) <- zip [0 ..] (iVals i) ] }
  where
    r = rowOf (iOp i)
    k = rNewOp r
    back :: Int -> Int -> [Slot] -> Maybe Insn
    back _ _ [] = Nothing
    back look off (s : more) =
      let look' = if isExt s then look + 1 else look
      in if off == look' then single s else back look' (off + 1) more
    isExt (Single (Insn A4_ext _ _)) = True
    isExt _ = False
    single (Single x) = Just x
    single _ = Nothing

------------------------------------------------------------------------------
-- Text

-- | The instruction as LLVM prints it.
render :: Insn -> String
render (Insn op vs extended) = subst (rAsm r)
  where
    r = rowOf op
    named = M.fromList (zip (map spName (rSpecs r)) (zip3 [0 :: Int ..] (rSpecs r) vs))
    subst ('$' : more) =
      let (n, rest) = span (\c -> isAlphaNum c || c == '_') more
      in operand n ++ subst rest
    subst (c : more) = c : subst more
    subst [] = []
    operand n = case M.lookup n named of
      Nothing -> '$' : n
      Just (k, _, v) -> case v of
        VReg s -> s
        VTarget t -> "0x" ++ showHex t ""
        VImm x -> (if extended && fmap exIdx (rExt r) == Just k then "#" else "") ++ hexS x
    hexS x | x < 0 = "-0x" ++ showHex (negate x) ""
           | otherwise = "0x" ++ showHex x ""
