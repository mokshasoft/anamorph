-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Each architecture's register file ('Disasm.IR.rmRegs'), the one place
-- the core takes a register's width from by name:
--
--  * closed: every register the register model names (arguments,
--    results, caller-save registers, stack pointer, link register, mode
--    registers, and the parts and splits of every register) is in it;
--  * true: a register the lifter writes or reads has the file's width;
--  * named as C names a variable: the printed C declares registers by
--    their names (a Hexagon pair was once @r1:0@); but for the virtual
--    ones, which are never printed.
--
-- For every ISA in "Disasm.Registry" with decompiler support.
module Regs
  ( regTests
  ) where

import           Data.Char (isAlpha, isAlphaNum)
import qualified Data.Map.Strict as M
import           Data.Maybe (catMaybes)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image(Image, imgRead, imgSpans)
  , Instruction(insnMnemonic)
  , Isa(isaName, isaSem, isaUnit)
  , Semantics
  , semLift
  , semRegs
  , unitAt
  )
import           Disasm.Decompile.Flow (clobFlatDiff, keptOkOf, rowsOkOf, spPartOk)
import           Disasm.IR
  ( RegModel
        ( rmArgRegs, rmCallerSave, rmLinkReg, rmModes, rmRegs, rmRetRegs, rmSP, rmViews, rmVirtual )
  , Views(viewRows)
  , callClobbers
  , rmOverlaps
  , rmParts
  , rmSplit
  )
import qualified Disasm.IR.Typed as T
import           Disasm.IR.Typed.Access (isAccessReg)
import qualified Disasm.ISA.Thumb2 as Thumb2
import           Disasm.Registry (registry)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( Property
  , (===)
  , choose
  , counterexample
  , forAll
  , once
  , testProperty
  , vectorOf
  )

regTests :: TestTree
regTests = testGroup "register files"
  (testProperty "Thumb2 every system register an mrs or msr can name is in the file, or not lifted" (once systemRegisters)
   : concat [ [ testProperty (isaName isa ++ " register file closed") (once (propClosed rm))
            , testProperty (isaName isa ++ " lifter registers have the file's widths") (propWidths isa sem)
            , testProperty (isaName isa ++ " a register parts do not make up has one part, its low bits") (once (propLow rm))
            , testProperty (isaName isa ++ " register model rows well formed (the proved register file's)")
                (once (rowsOkOf rm (viewRows (rmViews rm))))
            , testProperty (isaName isa ++ " rows with a name twice are not well formed")
                (once (all (\r -> not (rowsOkOf rm (r : viewRows (rmViews rm)))) (take 1 (viewRows (rmViews rm)))))
            , testProperty (isaName isa ++ " a stack pointer that is a part, of a whole its parts make (the proved spCanon's)")
                (once (spPartOk rm))
            , testProperty (isaName isa ++ " no caller-save register meets the stack pointer or sp0 (the proved spKept's keptOk)")
                (once (keptOkOf rm))
            , testProperty (isaName isa ++ " a call's clobbers the same with the rows and without (clobOF)")
                (once (clobFlatDiff rm === []))
            , testProperty (isaName isa ++ " no call of its own convention changes the stack pointer")
                (once (all (\n -> n `notElem` callClobbers rm (T.Own [])) (catMaybes [rmSP rm] ++ concatMap (rmOverlaps rm) (catMaybes [rmSP rm]))))
            , testProperty (isaName isa ++ " register names are C identifiers")
                (once (filter (\n -> not (identifier n || rmVirtual rm n)) (M.keys (rmRegs rm)) === []))
            ]
          | isa <- registry, Just sem <- [isaSem isa], let rm = semRegs sem ])

identifier :: String -> Bool
identifier n = case n of
  c : cs -> (isAlpha c || c == '_') && all (\x -> isAlphaNum x || x == '_') cs
  [] -> False

propClosed :: RegModel -> Property
propClosed rm =
  let file = rmRegs rm
      named = rmArgRegs rm ++ rmRetRegs rm ++ rmCallerSave rm ++ rmModes rm ++ catMaybes [rmSP rm, rmLinkReg rm]
              ++ concat [ rmSplit rm n ++ rmParts rm n ++ rmOverlaps rm n | n <- M.keys file ]
  in filter (`M.notMember` file) named === []

-- | Propagation's premise low-read (formal/TRUSTED.md): a register whose
-- parts do not exactly make it up ('rmSplit' is []) has at most one part,
-- narrower than it, and so its low bits (C28x XARn: ARn). Propagation
-- gives every such part the low bits of the whole's constant.
propLow :: RegModel -> Property
propLow rm =
  let width n = maybe 0 T.someBits (M.lookup n (rmRegs rm))
      bad = [ (n, ps) | n <- M.keys (rmRegs rm), null (rmSplit rm n), let ps = drop 1 (rmParts rm n)
                      , length ps > 1 || any (\p -> width p >= width n) ps ]
  in counterexample (show bad) (null bad)

-- | All 256 numbers and 4 masks of MRS and MSR, which random units seldom
-- meet: the decoder has a name for each, and a name the file has not was
-- once a variable that nothing sets (@mrs r0, ipsr@ gave 0).
systemRegisters :: Property
systemRegisters =
  [ (T.someName r, insnMnemonic insn)
  | sysm <- [0 .. 255], mask <- [0 .. 3]
  , ws <- [ [0xF380, 0x8000 + mask * 0x400 + sysm], [0xF3EF, 0x8000 + sysm] ]
  , Right insn <- [unitAt Thumb2.isa (image (concat [ [w `mod` 256, w `div` 256] | w <- ws ])) 0x1000]
  , Just sem <- [isaSem Thumb2.isa], s <- semLift sem insn, r <- T.stmtRegs s
  , M.notMember (T.someName r) (rmRegs (semRegs sem)) ] === []
  where
    image :: [Word16] -> Image
    image us = Image { imgSpans = [(0x1000, 4)]
                     , imgRead = \a -> if a >= 0x1000 && a < 0x1004 then Just (us !! fromIntegral (a - 0x1000)) else Nothing }

-- | Random units at a fixed address, decoded and lifted: every register
-- the statements name is in the file, at the file's width. (But for the
-- temporaries 'mkSemantics' makes, so that memory is read once.) One left
-- out of the file would be a register no pass knows: no view of another, not
-- kept or changed by a call, and no law here would look at it.
propWidths :: Isa -> Semantics -> Property
propWidths isa sem = forAll (vectorOf 8 (choose (0, unitMax))) $ \us ->
  case unitAt isa (image us) base of
    Left _ -> counterexample "no instruction" True
    Right insn ->
      let ss = semLift sem insn
          bad = [ (T.someName r, T.someBits r, T.someBits f)
                | s <- ss, r <- T.stmtRegs s, Just f <- [M.lookup (T.someName r) (rmRegs (semRegs sem))]
                , T.someBits r /= T.someBits f ]
          names = [ n | s <- ss, r <- T.stmtRegs s, let n = T.someName r, not (identifier n || rmVirtual (semRegs sem) n) ]
          absent = [ n | s <- ss, r <- T.stmtRegs s, let n = T.someName r, M.notMember n (rmRegs (semRegs sem))
                       , not (isAccessReg n) ]
      in counterexample (show insn ++ "\n  " ++ show ss ++ "\n  (name, lifted, file): " ++ show bad ++ "\n  not in the file: " ++ show absent
                         ++ "\n  not C identifiers: " ++ show names) (null bad && null names && null absent)
  where
    base = 0x1000 :: Word64
    unitMax :: Word16
    unitMax = case isaUnit isa of { ByteAddressed -> 0xff; WordAddressed n -> 2 ^ n - 1 }
    image :: [Word16] -> Image
    image us = Image { imgSpans = [(base, fromIntegral (length us))]
                     , imgRead = \a -> if a >= base && a < base + fromIntegral (length us)
                                         then Just (us !! fromIntegral (a - base)) else Nothing }
