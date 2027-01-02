-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What the listing tells of an instruction, its lifting uses.
--
-- The lifter takes what it needs out of the decoded instruction, and
-- nothing says what it left: x86's @fs:@ and @gs:@ were read, printed and
-- not lifted, so @mov rax, fs:0x28@ was a read of address 0x28. So: of two
-- encodings one bit apart, of the same length, whose listings differ, the
-- lifted statements must differ too. Each pair that is rightly the same is
-- 'excused' by name below; a new one is a bug, or a line there.
--
-- It cannot see what the decoder itself leaves out (no listing tells it:
-- the comparison with another disassembler does), nor a value used wrongly
-- (the tests against the CPUs do). For every ISA in "Disasm.Registry" with
-- decompiler support.
module Told
  ( toldTests
  ) where

import           Data.Bits (complementBit)
import           Data.Char (isDigit, isSpace)
import           Data.List (isInfixOf, isPrefixOf, nub, stripPrefix)
import           Data.Maybe (mapMaybe)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image(Image, imgRead, imgSpans)
  , Isa(isaFormat, isaName, isaSem, isaUnit)
  , Semantics
  , insnUnits
  , isUnknown
  , semLift
  , unitAt
  )
import qualified Disasm.IR.Typed as T
import           Disasm.Registry (registry)
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , choose
  , classify
  , counterexample
  , elements
  , forAll
  , frequency
  , testProperty
  , vectorOf
  )

toldTests :: TestTree
toldTests = testGroup "what the listing tells is lifted"
  [ adjustOption (max (QuickCheckTests 4000)) $ testProperty (isaName isa) (propTold isa sem)
  | isa <- registry, Just sem <- [isaSem isa] ]

propTold :: Isa -> Semantics -> Property
propTold isa sem = forAll (genUnits isa) $ \us -> case look us of
  Nothing -> classify True "not lifted" (counterexample "" True)
  Just (n, text, ss) ->
    let same = [ (text, text') | i <- [0 .. n * unitBits isa - 1]
               , Just (n', text', ss') <- [look (flipped i us)], n' == n, text' /= text, ss' == ss
               , not (excused (isaName isa) (idle ss) text text') ]
    in counterexample (unlines [ a ++ "   and   " ++ b | (a, b) <- same ] ++ "both: " ++ ss) (null same)
  where
    base = 0x1000 :: Word64
    flipped i us = [ if j == i `div` unitBits isa then complementBit u (i `mod` unitBits isa) else u | (j, u) <- zip [0 ..] us ]
    -- (what is not lifted says so, and is printed as its bytes)
    look us = case unitAt isa (image us) base of
      Right insn | not (isUnknown insn), let ss = semLift sem insn, null [ () | T.Todo _ _ <- ss ] ->
        Just (insnUnits insn, isaFormat isa insn, show ss)
      _ -> Nothing
    image us = Image { imgSpans = [(base, fromIntegral (length us))]
                     , imgRead = \a -> if a >= base && a < base + fromIntegral (length us)
                                         then Just (us !! fromIntegral (a - base)) else Nothing }

unitBits :: Isa -> Int
unitBits isa = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }

-- | Any units; on x86 often a prefix first, which few of them begin with.
genUnits :: Isa -> Gen [Word16]
genUnits isa = do
  us <- vectorOf 12 (choose (0, 2 ^ unitBits isa - 1))
  pre <- if isaName isa == "X86_64" then frequency [(1, pure []), (1, (: []) <$> elements [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0xF2, 0xF3])] else pure []
  pure (pre ++ us)

-- | No effect, or none of its operands': no statement, a register first given
-- to itself, or registers cleared (@xorps@ and @andnps@ of one with itself).
idle :: String -> Bool
idle ss = case map words (statements (drop 1 ss)) of
  [[]]                   -> True
  [r, ":=", v] : _ | r == v -> True
  sts                    -> all (\st -> length st == 3 && "0x0:" `isPrefixOf` last st) sts
  where
    statements t = case break (`elem` ",]") t of
      (s, ',' : r) -> s : statements r
      (s, _)       -> [s]

-- | Two listings whose instructions do the same (or nothing, both).
excused :: String -> Bool -> String -> String -> Bool
excused isa nothing a b = case isa of
  "X86_64" ->
       nothing
       -- segments whose base is 0
    || on flat
       -- lea gives the offset, whatever the segment
    || on (flat . (\t -> if "lea " `isPrefixOf` t then based t else t))
       -- a count is taken modulo the width, or 32 at least (so by 32 no bit
       -- moves, whichever way, and by half the width both ways round are one); sal is shl
    || all shift [a, b] && (nothing || all by32 [a, b] && on (dropLast ',' . operands) || on (flat . dropLast ',' . shl) || on (replace "rol" "ror"))
       -- hints, and the no-operation with a 16-bit operand
    || on (flat . without ["notrack ", "repz ", "repnz ", "rep "])
    || all (`elem` ["nop", "pause", "xchg ax,ax"]) [a, b]
       -- one comparison of floats; which NaNs raise an exception is not modelled
    || on (replace "ucomis" "comis")
       -- all bits moved or combined, whatever numbers they are
    || on (\t -> if any (`isPrefixOf` t) ["movap", "movup", "andp", "andnp", "orp", "xorp"] then replace "pd " "ps " t else t)
  "Thumb2" ->
       -- the instructions after it have its conditions; hints
       all (\t -> "it" `isPrefixOf` t || mnemonic t `elem` hints) [a, b]
       -- constants at two places that are equal
    || on (dropLast '[')
       -- the a of cps: M has no such mask
    || "cps" `isPrefixOf` a && on (filter (/= 'a') . operands)
       -- an offset of 0 up or down
    || on (without [", #0x0", ", #-0x0", "#-0x0", "#0x0"])
  "ARMv7A" ->
       -- an access with the rights of a program: the same in a program
    on unprivileged
       -- hints
    || any (`isPrefixOf` a) ["pld", "pli"]
       -- 0, rotated, up or down
    || "#0" `isInfixOf` a && on (takeWhile (/= '#'))
    || on (replace ", #-0x0]" "]" . replace ", #-0]" "]" . atEnd ", #-0" ", #0")
       -- one register at the address, which stays: up or down from it
    || all single [a, b] && on (replace "stmda" "stm" . replace "ldmda" "ldm")
       -- a register less itself, whichever is taken from which
    || all itself [a, b] && on (replace "rsc" "sbc" . replace "rsb" "sub")
  "C28x" ->
    nothing ||
       -- the instruction after it is repeated (read with it, 'repeated'); the
       -- block after it is ('until')
       any (`isPrefixOf` a) ["RPT ", "RPTB "]
       -- an access of nothing: only its effect on the registers
    || "NOP " `isPrefixOf` a
       -- the two overflow flags are one unknown, and a bit has no flag
    || "MOVST0 " `isPrefixOf` a
       -- *BR0++ and *BR0--: the address after it is not modelled, and says so
    || on (replace "L=0xaf" "L=0xae")
       -- a 16-bit register where 32 bits are asked for, which no assembler
       -- writes: an instruction for 16 bits reads the same
    || any (`isInfixOf` a) ["L=0xa8 ", "L=0xaa ", "L=0xad "]
       -- program and data memory are one: a word copied to itself
    || all ((`elem` ["PREAD", "PWRITE"]) . mnemonic) [a, b]
       -- a flag set to a condition, of which two are always true
    || "TESTTF " `isPrefixOf` a && on (replace "CNDF=0xf" "CNDF=0xe")
       -- a far and a near branch to one target
    || all ((`elem` ["BF", "XB"]) . mnemonic) [a, b]
  -- an extender is part of the next instruction, and last in a packet it is
  -- of none; a packet that writes a register twice is none; which way a jump
  -- goes is a hint
  "Hexagon" -> all (isPrefixOf "immext(" . dropWhile isSpace . last . pieces) [a, b] || any twice [a, b] || on (replace "jump:nt" "jump:t") || on (map joined . pieces)
  _ -> False
  where
    on f = f a == f b
    flat = without ["cs:", "ds:", "es:", "ss:"]
    based = without ["fs:", "gs:"]
    by32 t = drop (length t - 3) t `elem` ["x20", "x40", "x60", "x80", "xa0", "xc0", "xe0"]
    shift t = any (`isPrefixOf` t) ["rol", "ror", "rcl", "rcr", "shl", "sal", "shr", "sar"]
    shl t = maybe t ("shl" ++) (stripPrefix "sal" t)
    hints = ["nop", "yield", "wfe", "wfi", "sev"]
    -- ldrt is ldr, strbthi is strbhi
    unprivileged t = let (m, r) = break isSpace t in (if any (`isPrefixOf` m) ["ldr", "str"] then filter (/= 't') m else m) ++ r
    twice t = let ws = mapMaybe written (pieces t) ++ concatMap moved (pieces t)
              in length (nub ws) < length ws || any (`elem` ws) (mapMaybe onlyIf (pieces t))
    onlyIf p = case words p of { "if" : _ : r : "=" : _ -> Just r; _ -> Nothing }
    -- "r8 = or(r8,x)" is "r8 |= x"
    joined p = case words p of
      [r, "=", e] | Just x <- stripPrefix ("or(" ++ r ++ ",") e -> unwords [r, "|=", take (length x - 1) x]
      ws          -> unwords ws
    -- (the address register of an access that moves it: memh(r18++#2))
    moved p = [ r | (r, '+' : '+' : _) <- map (break (== '+')) (words (map (\c -> if c == '(' then ' ' else c) p)), 'r' : _ : _ <- [r] ]
    single t = '!' `notElem` t && case break (== '{') t of { (_, '{' : l) -> all (`notElem` l) ",-"; _ -> False }
    -- rn and rm one register, not shifted: "rsc lr, r0, r0"
    itself t = case words (filter (/= ',') t) of { [_, _, n, m] -> n == m; _ -> False }
    written p = case words p of { r : o : _ | 'r' : ds <- r, all isDigit ds, o `elem` ["=", "|=", "&=", "^=", "+=", "-="] -> Just r; _ -> Nothing }
    pieces t = case break (== ';') (filter (`notElem` "{}") t) of
      (p, _ : r) -> p : pieces r
      (p, [])    -> [p]

mnemonic, operands :: String -> String
mnemonic = takeWhile (not . isSpace)
operands = dropWhile (not . isSpace)

-- | Without what is from the last such character on.
dropLast :: Char -> String -> String
dropLast c t = case break (== c) (reverse t) of
  (_, _ : r) -> reverse r
  _          -> t

atEnd :: String -> String -> String -> String
atEnd w v t = maybe t (\r -> reverse r ++ v) (stripPrefix (reverse w) (reverse t))

without :: [String] -> String -> String
without ws t = foldr (`replace` "") t ws

replace :: String -> String -> String -> String
replace w v t = case stripPrefix w t of
  Just r  -> v ++ replace w v r
  Nothing -> case t of { c : r -> c : replace w v r; [] -> [] }

