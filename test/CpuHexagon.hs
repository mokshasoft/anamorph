-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | P4 for Hexagon: the lifter against qemu-hexagon, a packet at a time.
--
-- As "CpuArm" does for Thumb-2: packets of random instructions (one to
-- four words; extenders, duplexes, new values, compares and jumps among
-- them) run under qemu-hexagon (test/cpu/oracle_hexagon.c) and through the
-- lifted IR from the same registers, predicates and memory. Registers,
-- predicates, the loop registers, memory and the way the packet left (after
-- it, or to one of two targets) must agree. The cases the plan names come
-- first, as packets llvm-mc made: a conditional jump before another, both
-- arms of one predicate, new values, extenders, register pairs, the ends of
-- hardware loops.
--
-- A random packet is kept when it decodes, the lifter knows all of it, and
-- it uses none of r28-r31 and no control register; the registers of its
-- memory operands are set to point into the data area, its jumps to the
-- two targets. A packet qemu refuses, or that faults, is not compared.
--
-- Needs hexagon-clang (the dev shell's: clang with a Hexagon musl
-- sysroot) and qemu-hexagon. Without them the property is not run, and its
-- name says so.
module CpuHexagon
  ( cpuHexagonTests
  ) where

import           Data.Bits ((.&.), (.|.), complement, shiftL, shiftR)
import           Data.List (intercalate, isInfixOf, isPrefixOf, nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (isNothing)
import qualified Data.Set as S
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Instruction(insnOps, insnUnits)
  , Operand(Field)
  , semLift
  )
import qualified Disasm.IR as L
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , St(stMem, stRegs, stUndef)
  , evalE
  , execStmt
  , initSt
  )
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.ISA.Hexagon (packetAt)
import           Disasm.ISA.Hexagon.Decode
  ( Insn(iExtended, iOp, iVals)
  , Kind(KBranch, KReg)
  , Packet(pkWords)
  , Row(rAsm, rExt, rMask, rSpace, rSpecs, rValue)
  , Slot(Single)
  , Space(Normal)
  , Spec(spKind, spName, spRuns)
  , Val(VImm, VReg)
  , decodePacket
  , rowOf
  , slotInsns
  )
import           Disasm.ISA.Hexagon.Op (Op(A4_ext))
import           Disasm.ISA.Hexagon.Sem (semantics)
import           Numeric (readHex, showHex)
import           System.Directory (findExecutable, getTemporaryDirectory, removeFile)
import           System.Exit (ExitCode(ExitSuccess))
import           System.IO (hClose, openTempFile)
import           System.Process (callProcess, readProcessWithExitCode)
import           Test.Tasty (TestTree, adjustOption, testGroup, withResource)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , choose
  , conjoin
  , counterexample
  , elements
  , forAllShow
  , frequency
  , ioProperty
  , once
  , suchThatMap
  , tabulate
  , testProperty
  , vectorOf
  )

cpuHexagonTests :: IO TestTree
cpuHexagonTests = do
  tools <- mapM findExecutable ["hexagon-clang", "qemu-hexagon"]
  pure $ if any isNothing tools
    then testProperty "Hexagon lifter: NOT RUN (no hexagon-clang or qemu-hexagon on PATH)" (once True)
    else withResource buildOracle removeFile $ \getExe -> testGroup "Hexagon lifter"
      [ testProperty "Hexagon lifter: the named cases match the CPU" (once (ioProperty (named getExe)))
      -- a case is a batch of 300 packets: a thirtieth of the count asked
      , adjustOption (\(QuickCheckTests n) -> QuickCheckTests (max 2 (n `div` 30))) $
          testProperty "Hexagon lifter matches the CPU" (propCpu getExe) ]

buildOracle :: IO FilePath
buildOracle = do
  tmp <- getTemporaryDirectory
  (exe, h) <- openTempFile tmp "hexagon-oracle"
  hClose h
  callProcess "hexagon-clang" ["-static", "-O1", "-o", exe, "test/cpu/oracle_hexagon.c"]
  pure exe

codeBase, dataBase, exitA, exitB :: Word64
codeBase = 0x30000000
dataBase = 0x20000000
exitA = codeBase + 0x80
exitB = codeBase + 0xc0

dataLen :: Integer
dataLen = 0x10000

-- ---------------------------------------------------------------------------
-- Cases

data Case = Case
  { cWords :: [Word32]
  , cRegs  :: [Integer]          -- ^ r0-r27
  , cPreds :: Integer            -- ^ p3:0
  , cLoops :: [Integer]          -- ^ sa0, lc0, sa1, lc1
  , cSeed  :: Integer
  , cName  :: String
  }

instance Show Case where
  show c = cName c ++ ": " ++ unwords (map hex (cWords c)) ++ "  " ++ intercalate "; " (texts c)
           ++ "\n  regs " ++ unwords [ 'r' : show i ++ "=" ++ hex v | (i, v) <- zip [0 :: Int ..] (cRegs c) ]
           ++ "\n  p3:0 " ++ hex (cPreds c) ++ "  sa0 lc0 sa1 lc1 " ++ unwords (map hex (cLoops c)) ++ "  seed " ++ hex (cSeed c)

hex :: (Integral a, Show a) => a -> String
hex v = showHex v ""

texts :: Case -> [String]
texts c = maybe ["?"] (\p -> [ rAsm (rowOf (iOp x)) | (_, s) <- pkWords p, x <- slotInsns s ]) (packetOf (cWords c))

image :: [Word32] -> Image
image ws = Image
  { imgSpans = [(codeBase, 4 * fromIntegral (length ws))]
  , imgRead = \a -> let k = (a - codeBase) `div` 4; b = (a - codeBase) `mod` 4 in
      if a >= codeBase && k < fromIntegral (length ws)
        then Just (fromIntegral ((ws !! fromIntegral k) `shiftR` (8 * fromIntegral b) .&. 0xFF)) else Nothing }

packetOf :: [Word32] -> Maybe Packet
packetOf ws = either (const Nothing) Just (decodePacket at codeBase)
  where at a = let k = (a - codeBase) `div` 4 in
          if a >= codeBase && k < fromIntegral (length ws) then Just (ws !! fromIntegral k) else Nothing

-- | The packet as the decompiler lifts it; its loop ends go to sa0 and sa1
-- (where the CFG would say the loops start).
lifted :: Case -> [L.Stmt]
lifted c = concatMap snd (packets c)

-- | The packets of the words, one after the other: where each starts, and
-- its statements.
packets :: Case -> [(Word64, [L.Stmt])]
packets c = go codeBase
  where
    end = codeBase + 4 * fromIntegral (length (cWords c))
    go a | a >= end = []
         | otherwise = case packetAt (image (cWords c)) a of
             Right i -> (a, map lowerStmt (semLift semantics i { insnOps = insnOps i ++ again })) : go (a + fromIntegral (insnUnits i))
             Left e -> [(a, [L.Todo (show e) L.ReadsAny])]
    again = [ Field ("again:" ++ n) v | (n, v) <- zip ["lc0", "lc1"] [head (cLoops c), cLoops c !! 2] ]

-- ---------------------------------------------------------------------------
-- The named cases

named :: IO FilePath -> IO Property
named getExe = do
  exe <- getExe
  let base = [ 0, 5, 7, 0xdeadbeef ] ++ [ 0x100 * i + 3 | i <- [4 .. 27] ]
      at k v = [ if i == k then v else x | (i, x) <- zip [0 :: Int ..] base ]
      mk name ws regs preds loops = Case ws regs preds loops 7 name
      inData = toInteger dataBase + 0x800
      cases =
        [ mk "a conditional jump before another, taken" [0x10004040, 0x5800c060] (at 0 0) 0 [0, 0, 0, 0]
        , mk "a conditional jump before another, not taken" [0x10004040, 0x5800c060] (at 0 1) 0 [0, 0, 0, 0]
        , mk "two jumps on both arms of p0 (true)" [0x5c004040, 0x5c20c060] base 0xff [0, 0, 0, 0]
        , mk "two jumps on both arms of p0 (false)" [0x5c004040, 0x5c20c060] base 0xfe [0, 0, 0, 0]
        , mk "a register on both arms of p0 (true)" [0x74014021, 0x7482c041] base 0x01 [0, 0, 0, 0]
        , mk "a register on both arms of p0 (false)" [0x74014021, 0x7482c041] base 0x00 [0, 0, 0, 0]
        , mk "a new value stored" [0xb0034022, 0xa1a4d200] (at 4 inData) 0 [0, 0, 0, 0]
        , mk "a new value compared and jumped on" [0xb0014021, 0x2402e040] (at 1 0xffffffff) 0 [0, 0, 0, 0]
        , mk "a new value compared, not jumped on" [0xb0014021, 0x2402e040] base 0 [0, 0, 0, 0]
        , mk "an extended constant" [0x01235159, 0x7800c700] base 0 [0, 0, 0, 0]
        , mk "an extended offset" [0x00004040, 0xa181c200] (at 1 (inData - 0x1000)) 0 [0, 0, 0, 0]
        , mk "pairs read before the packet" [0xf5014004, 0xf505c406] base 0 [0, 0, 0, 0]
        , mk "a 64-bit add" [0xd302c4e0] (at 2 0xffffffff) 0 [0, 0, 0, 0]
        , mk "a load with post-increment, its register stored" [0x9b814023, 0xa182c102] (at 1 inData `zipAt` (2, inData + 0x100)) 0 [0, 0, 0, 0]
        , mk "a compare and both arms of its new value" [0xf2404101, 0xfb026322, 0xfb23e2a2] base 0 [0, 0, 0, 0]
        , mk "two compares of one predicate, ANDed" [0xf2004100, 0xf242c300] (at 0 5 `zipAt` (1, 5)) 0 [0, 0, 0, 0]
        , mk "the end of loop 0, again" [0x7f008000, 0x31003111] base 0 [toInteger exitB, 3, 0, 0]
        , mk "the end of loop 0, done" [0x7f008000, 0x31003111] base 0 [toInteger exitB, 1, 0, 0]
        , mk "the end of loop 1, again" [0x7f004000, 0x7f008000, 0x31003111] base 0 [0, 0, toInteger exitA, 2]
        , mk "the end of both loops, the inner again" [0x7f008000, 0x7f008000, 0x31003111] base 0 [toInteger exitB, 2, toInteger exitA, 5]
        , mk "the end of both loops, the outer again" [0x7f008000, 0x7f008000, 0x31003111] base 0 [toInteger exitB, 1, toInteger exitA, 5]
        , mk "the end of both loops, both done" [0x7f008000, 0x7f008000, 0x31003111] base 0 [toInteger exitB, 0, toInteger exitA, 1]
        , mk "a loop set up" [0x6900cc21] base 0 [0, 0, 0, 0]
        , mk "a conditional store beside a jump (true)" [0x58004040, 0x4081c200] (at 1 inData) 0xff [0, 0, 0, 0]
        , mk "a conditional store beside a jump (false)" [0x58004040, 0x4081c200] (at 1 inData) 0 [0, 0, 0, 0]
        , mk "a store and a jump on both arms of a new predicate (store)" [0x10404040, 0x4281c208] (at 0 0 `zipAt` (1, inData)) 0 [0, 0, 0, 0]
        , mk "a store and a jump on both arms of a new predicate (jump)" [0x10404040, 0x4281c208] (at 1 inData) 0 [0, 0, 0, 0]
        , mk "a field inserted" [0x8f04c563] (at 3 0xffffffff `zipAt` (4, 0x12345675)) 0 [0, 0, 0, 0]
        , mk "a bit set in memory" [0x3f01c063] (at 1 inData) 0 [0, 0, 0, 0]
          -- { memb(r1+#0) = #-128; r0 = memh(r3+#0) }: slot 1 before slot 0
        , mk "a store and a load of it in one packet: the load sees the store" [0x3c016000, 0x9143c000]
            (at 1 (inData + 1) `zipAt` (3, inData)) 0 [0, 0, 0, 0]
          -- { if (!p1) memw(r13++#12) = r10; r0 = memub(r13+r26<<#2) }: the
          -- conditional store too comes before the load (found by the random test)
        , mk "a conditional store and a load of it in one packet (stored)" [0xab8d6a1d, 0x3a2dfa00]
            (at 13 inData `zipAt` (26, 0) `zipAt` (10, 0xffffffff)) 0 [0, 0, 0, 0]
        , mk "a conditional store and a load of it in one packet (not stored)" [0xab8d6a1d, 0x3a2dfa00]
            (at 13 inData `zipAt` (26, 0) `zipAt` (10, 0xffffffff)) 0x100 [0, 0, 0, 0]
        ] ++ floats mk base ++ others mk base
  outs <- runOracle exe cases
  pure $ conjoin (property True : [ counterexample (show c ++ "\n  " ++ why) False
                                  | (c, v) <- zip cases (zipWith judge cases outs), Just why <- [failed v] ])
  where
    zipAt xs (k, v) = [ if i == k then v else x | (i, x) <- zip [0 :: Int ..] xs ]
    failed v = case v of { Same -> Nothing; Differ w -> Just w; Skip w -> Just w }

-- | Floating point: each instruction on operands that reach its edges
-- (zeros of both signs, a denormal, the largest, infinities, a NaN against
-- a number). A NaN the CPU makes has no value in the IR: such a case is
-- not compared.
floats :: (String -> [Word32] -> [Integer] -> Integer -> [Integer] -> Case) -> [Integer] -> [Case]
floats mk base =
  [ mk (name ++ " " ++ unwords (map hex vs)) [w] (with (zip [1 ..] vs)) 0 [0, 0, 0, 0]
  | (name, w) <- singles2, vs <- pairs32 ] ++
  [ mk (name ++ " " ++ unwords (map hex vs)) [w] (with (zip [0 ..] vs)) 0 [0, 0, 0, 0]
  | (name, w) <- fused, vs <- triples32 ] ++
  [ mk (name ++ " " ++ hex a ++ " " ++ hex b) [w] (with (halves 2 a ++ halves 4 b)) 0 [0, 0, 0, 0]
  | (name, w) <- doubles2, (a, b) <- pairs64 ] ++
  [ mk (name ++ " " ++ hex v) [w] (with [(1, v `mod` 2 ^ (32 :: Int)), (2, v `mod` 2 ^ (32 :: Int))]) 0 [0, 0, 0, 0]
  | (name, w) <- from32, v <- ones32 ] ++
  [ mk (name ++ " " ++ hex v) [w] (with (halves 2 v)) 0 [0, 0, 0, 0]
  | (name, w) <- from64, v <- ones64 ] ++
  [ mk ("a product of doubles " ++ hex a ++ " " ++ hex b) dfmpy (with (halves 0 a ++ halves 2 b)) 0 [0, 0, 0, 0]
  | (a, b) <- pairs64 ++ products ] ++
  -- the first approximations: their tables whole, and the edges
  [ mk ("sfrecipa " ++ unwords (map hex vs)) [0xebe1c280] (with (zip [1 ..] vs)) 0 [0, 0, 0, 0]
  | vs <- pairs32 ++ [ [0x3f800000, 0x3f800000 + k * 0x10000] | k <- [0 .. 127] ]
                  ++ scaledPairs ] ++
  [ mk (name ++ " " ++ unwords (map hex vs)) [w] (with (zip [1 ..] vs)) 0 [0, 0, 0, 0]
  | (name, w) <- [("sffixupn", 0xebc1c200), ("sffixupd", 0xebc1c220)], vs <- pairs32 ++ scaledPairs ] ++
  [ mk ("sffixupr " ++ hex v) [0x8ba1c000] (with [(1, v)]) 0 [0, 0, 0, 0]
  | v <- ones32 ++ [0x00400000, 0x0c800000, 0x0c000000, 0x80400000] ] ++
  [ mk ("sfinvsqrta " ++ hex v) [0x8be1c000] (with [(1, v)]) 0 [0, 0, 0, 0]
  | v <- ones32 ++ [ e + k * 0x20000 | e <- [0x3f800000, 0x40000000], k <- [0 .. 63] ] ++ [0x00400000, 0x0c800000, 0x0c000000] ] ++
  -- { p0 = r3 } { r0 += sfmpy(r1,r2,p0):scale }
  [ mk ("r0 += sfmpy:scale " ++ hex sc ++ " " ++ unwords (map hex vs)) [0x8543c000, 0xef61c280] (with ((3, sc) : zip [0 ..] vs)) 0 [0, 0, 0, 0]
  | sc <- [0, 5, 0xfffffffb, 0x80, 0x7f, 0x17f], vs <- triples32 ]
  where
    with kvs = [ maybe x id (lookup i kvs) | (i, x) <- zip [0 :: Int ..] base ]
    halves k v = [(k, v `mod` 2 ^ (32 :: Int)), (k + 1, v `div` 2 ^ (32 :: Int))]
    -- (each way sfrecipa scales: the quotient under- and overflowing, a
    -- small numerator, a denominator small and large)
    scaledPairs = [ [0x7e000000, 0x00400000], [0x00400000, 0x7e000000], [0x00000003, 0x7f000000], [0x0c000000, 0x7e800000]
                  , [0x3f800000, 0x00400000], [0x3f800000, 0x7f000000], [0x00800000, 0x3f800000], [0xc0000000, 0x00000001] ]
    singles2 = [ ("sfadd", 0xeb01c200), ("sfsub", 0xeb01c220), ("sfmpy", 0xeb41c200), ("sfmin", 0xeb81c220)
               , ("sfmax", 0xeb81c200), ("sfcmp.eq", 0xc7e1c260), ("sfcmp.gt", 0xc7e1c280), ("sfcmp.ge", 0xc7e1c200)
               , ("sfcmp.uo", 0xc7e1c220) ]
    fused = [ ("r0 += sfmpy", 0xef01c280), ("r0 -= sfmpy", 0xef01c2a0), ("r0 += sfmpy:lib", 0xef01c2c0), ("r0 -= sfmpy:lib", 0xef01c2e0) ]
    doubles2 = [ ("dfadd", 0xe802c460), ("dfsub", 0xe882c460), ("dfmin", 0xe8c2c460), ("dfmax", 0xe822c460)
               , ("dfcmp.eq", 0xd2e2c400), ("dfcmp.gt", 0xd2e2c420), ("dfcmp.ge", 0xd2e2c440), ("dfcmp.uo", 0xd2e2c460) ]
    from32 = [ ("convert_w2sf", 0x8b41c000), ("convert_uw2sf", 0x8b21c000), ("convert_w2df", 0x8482c040)
             , ("convert_uw2df", 0x8482c020), ("convert_sf2df", 0x8482c000), ("convert_sf2w:chop", 0x8b81c020)
             , ("convert_sf2uw:chop", 0x8b61c020), ("convert_sf2d:chop", 0x8482c0c0), ("convert_sf2ud:chop", 0x8482c0a0) ]
    from64 = [ ("convert_df2sf", 0x8802c020), ("convert_d2df", 0x80e2c060), ("convert_ud2df", 0x80e2c040)
             , ("convert_d2sf", 0x8842c020), ("convert_ud2sf", 0x8822c020), ("convert_df2w:chop", 0x88e2c020)
             , ("convert_df2uw:chop", 0x88a2c020), ("convert_df2d:chop", 0x80e2c0c0), ("convert_df2ud:chop", 0x80e2c0e0) ]
    -- { r5:4 = dfmpyfix(r1:0,r3:2); r7:6 = dfmpyfix(r3:2,r1:0) } { r9:8 = dfmpyll(r5:4,r7:6) }
    -- { r9:8 += dfmpylh(r5:4,r7:6) } { r9:8 += dfmpylh(r7:6,r5:4) } { r9:8 += dfmpyhh(r5:4,r7:6) }
    dfmpy = [0xe8404264, 0xe842c066, 0xe8a4c668, 0xea04c668, 0xea06c468, 0xea84c668]
    specials32 = [0, 0x80000000, 1, 0x80000001, 0x7f7fffff, 0x7f800000, 0xff800000, 0x3f800000, 0xbfc00000, 0x7fc00000]
    pairs32 = [ [a, b] | a <- specials32, b <- specials32 ] ++
              [[0x3fc00000, 0x40100000], [0x4b000001, 0x4afffffe], [0x00800000, 0x3f000000], [0x5f000000, 0x5f000001]]
    -- (the last: a product and a sum that a double rounds to a tie, and so
    -- to the wrong single; a fused multiply-add rounds once)
    triples32 = [ [c, a, b] | (a, b, c) <- [ (0x3fc00000, 0x40100000, 0x3f800000), (0x4b000001, 0x4afffffe, 0x62800001)
                                          , (0x4b000001, 0x4afffffe, 0xe2800001), (0x7f7fffff, 0x40000000, 0xff7fffff)
                                          , (0x00000001, 0x3f000000, 0x00000001), (0x80000000, 0x3f800000, 0)
                                          , (0, 0x3f800000, 0x80000000), (0x7f800000, 0, 0x3f800000), (0x3eaaaaab, 0x40400000, 0xbf800000)
                                          , (0x7f800000, 0x3f800000, 0xff800000), (0x7f800000, 0xbf800000, 0xff800000)
                                          , (0x7f000000, 0x40000000, 0x7f000000), (0x80000000, 0x7f800000, 0x3f800000)
                                          , (0x7f7fffff, 0x7f7fffff, 0), (0x00000000, 0x80000000, 0x80000000)
                                          , (0x80000000, 0x0000000f, 0xffffff68), (0, 0x3f800000, 0x7fc00000)
                                          , (0x80000000, 0x244a3dde, 0x956f7198), (0, 0x3f800000, 0x3fc00000) ] ]
    specials64 = [0, 0x8000000000000000, 1, 0x800fffffffffffff, 0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000
                 , 0x3ff0000000000000, 0xbff8000000000000, 0x7ff8000000000000, 0x0010000000000000]
    pairs64 = [ (a, b) | a <- specials64, b <- specials64 ]
    products = [ (0x3ff199999999999a, 0x400921fb54442d18), (0x0000000000000003, 0x4330000000000001), (0x2000000000000001, 0x1ff0000000000003)
               , (0x3fefffffffffffff, 0x3ff0000000000001), (0x000fffffffffffff, 0x3ff0000000000001), (0x5fefffffffffffff, 0x5ff0000000000001)
               , (0xc3d5555555555555, 0x0012345678abcdef), (0x8000000000000005, 0x7fe0000000000000) ]
    ones32 = [0, 0x80000000, 1, 0xffffffff, 0x7fffffff, 0x7f7fffff, 0x7f800000, 0xff800000, 0x3f800000, 0xbfc00000, 0x7fc00000
             , 0x4f000000, 0xcf000000, 0x4f800000, 0x5f000000, 0xdf000000, 0x5f800000, 0x00000001, 0x3f000000, 0xbf7fffff, 0x01000001]
    ones64 = [0, 0x8000000000000000, 1, 0xffffffffffffffff, 0x7fffffffffffffff, 0x7fefffffffffffff, 0x7ff0000000000000
             , 0x3ff0000000000000, 0xbff8000000000000, 0x41dfffffffc00000, 0x41e0000000000000, 0xc1e0000000000000, 0x41f0000000000000
             , 0x43e0000000000000, 0xc3e0000000000000, 0x43f0000000000000, 0x43efffffffffffff, 0xbfefffffffffffff
             , 0x0020000000000001, 0x8000000000000001, 0x00000000ffffffff, 0x0000010000000003, 0xfffffeffffffffff ]

-- | Integer instructions the corpus needs beside the rest.
others :: (String -> [Word32] -> [Integer] -> Integer -> [Integer] -> Case) -> [Integer] -> [Case]
others mk base =
  [ mk (name ++ " " ++ unwords (map hex vs)) ws (with (zip [1 ..] vs)) 0 [0, 0, 0, 0]
  | (name, ws) <- [ (n, [w]) | (n, w) <- ops ] ++ packets, vs <- operands ]
  where
    with kvs = [ maybe x id (lookup i kvs) | (i, x) <- zip [0 :: Int ..] base ]
    ops = [ ("pmpyw", 0xe542c3e0), ("add:raw:lo", 0xd362c4c0), ("add:raw:hi", 0xd362c4e0), ("add:<<16", 0xd542c100)
          , ("sub:<<16", 0xd562c120), ("bitsplit", 0x88c2c580), ("swiz", 0x8c81c0e0), ("popcount", 0x8862c060)
          , ("rol", 0x8c01c760), ("rol of a pair", 0x8002c560), ("rol of a pair, subtracted", 0x8202e560)
          , ("mask", 0x8d00e560), ("togglebit", 0xc681c280), ("tstbit", 0xc701c200)
          , ("setbit", 0xc681c200), ("clrbit", 0xc681c240), ("vlsrw", 0x8042c520), ("vlslw", 0xc302c4c0)
          , ("vasrw", 0xc302c400), ("vaslw", 0x8042c340)
          , ("vasrw into one register", 0x88c2c540), ("vasrw by a register into one", 0xc502c440)
          , ("cl0 of a pair", 0x8842c040), ("cl1 of a pair", 0x8842c080), ("ct0 of a pair", 0x88e2c040)
          , ("clb", 0x8c02c080), ("clb of a pair", 0x8842c000), ("add(clb(pair),#-5)", 0x8862fb40)
          , ("add(clb,#7)", 0x8c22c700), ("normamt of a pair", 0x8862c000), ("normamt", 0x8c02c0e0)
          , ("insert into a pair", 0x83a2cd20), ("extractu of a pair", 0x81a2cd20)
          , ("extractu by a pair", 0xc902c400), ("extractu of a pair by a pair", 0xc102c400)
          , ("dfclass, all", 0xdc82c3f0), ("dfclass, normal or subnormal", 0xdc82c0d0), ("sfclass", 0x85e2d900) ]
    -- { p0 = r4 }, { r1:0 = vmux(p0,r3:2,r5:4) }
    packets = [ ("vmux", [0x8544c000, 0xd102c400]) ]
    operands = [ [a, b, c, d, e] | (a, b, c, d, e) <- [ (0x12345678, 0x9abcdef0, 0xdeadbeef, 0x80000001, 0xffffffff), (0xffffffff, 31, 32, 0x7fffffff, 1)
                                                     , (0x8000, 0x7f, 0xffffffc0, 3, 0x40), (0xedb88320, 0x04c11db7, 0, 0xfffffff0, 0x3f)
                                                     , (0, 0, 0, 0xffffffc1, 0x20) ] ]

-- ---------------------------------------------------------------------------
-- Random packets

-- | The rows a random packet is made of: in the normal space, and lifted
-- (as one instruction with all fields 0; a row the lifter knows only with
-- some fields is not made).
candidates :: [Op]
candidates =
  [ op | op <- [minBound .. maxBound], op /= A4_ext, let r = rowOf op, rSpace r == Normal
       , not (any (`isInfixOf` rAsm r) forbidden)
       , Just p <- [packetOf [rValue r .|. 0xC000]], [_] <- [pkWords p]
       , all known (lifted (Case [rValue r .|. 0xC000] (replicate 28 0) 0 [0, 0, 0, 0] 0 "")) ]
  where
    known s = case s of { L.Todo {} -> False; _ -> True }

-- | What the harness cannot set or see: the stack, the return address,
-- calls, loops, the global pointer, absolute addresses, control registers;
-- and @dfmpyhh@, which has a value only after the partial products it
-- rounds ("Disasm.ISA.Hexagon.Float"; a named case runs them in order).
forbidden :: [String]
forbidden = ["call", "jumpr", "loop", "frame", "dealloc", "return", "r29", "r30", "r31", "gp", "memw(#", "memd(#"
            , "memb(#", "memh(#", "memub(#", "memuh(#", "=#$II)", "+#$II)", "$Cd", "$Cs", "$Css", "$Cdd", "pc", "trap", "usr"
            , "$Mu2", ":circ", ":brev", "dfmpyhh"]

genCase :: Gen Case
genCase = do
  (ws, p) <- genPacket `suchThatMap` usable
  rs <- vectorOf 28 genReg
  preds <- choose (0, 0xffffffff)
  seed <- choose (0, 0xffff)
  targets <- vectorOf 4 ((\k -> toInteger dataBase + 8 * k) <$> choose (0x200, 0x1e00))
  smalls <- vectorOf 4 (choose (0, 7))
  let insns = [ x | (_, s) <- pkWords p, x <- slotInsns s ]
      fixes = concat (zipWith3 (baseFix) insns (cycle targets) (cycle smalls))
      set acc (r, v) = [ if i == r then v else x | (i, x) <- zip [0 ..] acc ]
      rs' = foldl set rs fixes
  pure (Case ws rs' preds [0, 0, 0, 0] seed "random")
  where
    usable (ws, p) =
      let insns = [ x | (_, s) <- pkWords p, x <- slotInsns s ]
          c = Case ws (replicate 28 0) 0 [0, 0, 0, 0] 0 ""
          ss = lifted c
          -- a register two instructions write (or a pair and its half):
          -- the assembler refuses such a packet, unless the two are the arms
          -- of one predicate (a named case)
          written = concat [ nub (concatMap halves (writes x)) | x <- insns ]
          writes x = [ n | (sp, VReg n) <- zip (rSpecs (rowOf (iOp x))) (iVals x), take 1 (drop 1 (spName sp)) `elem` ["d", "x", "e", "y"] ]
          halves r = case break (== ':') r of
            ('r' : hi, ':' : lo) -> ['r' : hi, 'r' : lo]
            ("p3", ":0") -> ["p0", "p1", "p2", "p3"]
            _ -> [r]
          twice = length written /= length (nub written)
      in if all ok insns && not (any isTodo ss) && not twice then Just (ws, p) else Nothing
    -- (a jump whose target is extended is not aimed: left out)
    ok x = iOp x == A4_ext || and [ okReg v | v <- iVals x ] && not (any (`isInfixOf` rAsm (rowOf (iOp x))) (["jumpr", "call", "r29", "r30", "r31"] ++ forbidden))
             && not (iExtended x && any ((== KBranch) . spKind) (rSpecs (rowOf (iOp x))))
    okReg v = case v of
      VReg n -> n `notElem` ["r28", "r29", "r30", "r31", "r29:28", "r31:30"] && take 1 n `elem` ["r", "p"]
      _ -> True
    isTodo s = case s of { L.Todo {} -> True; _ -> False }

-- | One to four words: instructions of the candidate rows with random
-- fields, an extender before some, a duplex as the last word of some; the
-- jumps sent to the two targets.
genPacket :: Gen ([Word32], Packet)
genPacket = do
  n <- frequency [(3, pure 1), (4, pure 2), (2, pure 3)]
  insns <- frequency [(5, vectorOf n genInsn), (1, samePlace)]
  dup <- frequency [(4, pure Nothing), (1, Just <$> genDuplex)]
  let ws0 = take 4 (concat insns ++ maybe [] pure dup)
      ws = [ parse k w | (k, w) <- zip [0 ..] ws0 ]
      parse k w | k == length ws0 - 1 = if isDuplexAt k then w .&. complement 0xC000 else w .|. 0xC000
                | otherwise = (w .&. complement 0xC000) .|. 0x4000
      isDuplexAt k = dup /= Nothing && k == length ws0 - 1 && length ws0 == length (concat insns) + 1
  ws' <- aimJumps ws
  pure ws'
  `suchThatMap` (\ws -> do { p <- packetOf ws; if all evenPairs (zip ws (pkWords p)) then Just (ws, p) else Nothing })
  where
    -- a register pair is named by its low register; an odd number is no
    -- pair (LLVM reads it as the pair below, qemu as the one above)
    evenPairs (w, (_, Single x)) =
      and [ even (fieldOf w (spRuns sp)) | sp <- rSpecs (rowOf (iOp x)), spKind sp `elem` [KReg "DoubleRegs", KReg "CtrRegs64"] ]
    evenPairs _ = True
    fieldOf w runs = sum [ toInteger ((w `shiftR` ib) .&. (1 `shiftL` len - 1)) `shiftL` vb | (ib, len, vb) <- runs ]
    genInsn = genOf candidates
    -- two accesses at or beside one address, a store among them: which
    -- comes first is seen only so
    samePlace = do
      a <- genOf storesAt
      b <- genOf accessesAt
      swapped <- choose (False, True)
      base <- choose (0, 27 :: Integer)
      offs <- vectorOf 2 (frequency [(3, pure 0), (1, pure 1)])
      pure (zipWith (at base) offs (if swapped then [b, a] else [a, b]))
    accessesAt = [ op | op <- candidates, "($Rs32+#$Ii" `isInfixOf` rAsm (rowOf op), "mem" `isInfixOf` rAsm (rowOf op) ]
    storesAt = [ op | op <- accessesAt, "mem" `isPrefixOf` dropIf (rAsm (rowOf op)) ]
    dropIf t = if "if" `isPrefixOf` t then drop 2 (dropWhile (/= ')') t) else t
    at base off ws = case packetOf [ w .|. 0xC000 | w <- take 1 (reverse ws) ] of
      Just p | (_, Single x) : _ <- pkWords p ->
        [ foldl (\acc sp -> field (spRuns sp) (if take 2 (spName sp) == "Rs" then base else off) acc) w
            [ sp | sp <- rSpecs (rowOf (iOp x)), take 2 (spName sp) `elem` ["Rs", "Ii"] ]
        | w <- take 1 (reverse ws) ]
      _ -> ws
    genOf ops = do
      op <- elements ops
      let r = rowOf op
      bits <- choose (0, 0xffffffff :: Integer)
      let w = rValue r .|. (fromInteger bits .&. complement (rMask r))
      ext <- frequency [(3, pure False), (1, pure (rExt r /= Nothing))]
      e <- choose (0, 0x0fffffff :: Integer)
      pure ([ fromInteger e .&. 0x0fff3fff | ext ] ++ [w])
    genDuplex = do
      cls <- choose (0, 14 :: Word32)
      hi <- choose (0, 0x1fff)
      lo <- choose (0, 0x1fff)
      pure (((cls `shiftR` 1) `shiftL` 29) .|. ((cls .&. 1) `shiftL` 13) .|. (hi `shiftL` 16) .|. lo)

-- | Each jump of the packet to exit A or B: its field written again.
aimJumps :: [Word32] -> Gen [Word32]
aimJumps ws = case packetOf ws of
  Nothing -> pure ws
  Just p -> go p (zip [0 :: Int ..] ws)
  where
    go p = mapM $ \(k, w) -> case snd (pkWords p !! min k (length (pkWords p) - 1)) of
      Single x | k < length (pkWords p), Just sp <- branchSpec (iOp x), not (iExtended x) -> do
        t <- elements [exitA, exitB]
        pure (field (spRuns sp) (toInteger t - toInteger codeBase) w)
      _ -> pure w
    branchSpec op = case [ s | s <- rSpecs (rowOf op), spKind s == KBranch ] of
      s : _ -> Just s
      [] -> Nothing

-- | A field of a word, set.
field :: [(Int, Int, Int)] -> Integer -> Word32 -> Word32
field runs v w = foldl (\acc (ib, len, vb) ->
                     let m = (1 `shiftL` len - 1) `shiftL` ib :: Word32
                     in (acc .&. complement m) .|. ((fromInteger (v `shiftR` vb) `shiftL` ib) .&. m)) w runs

-- | The registers of a memory operand, set so that it points into the data
-- area (to the target), its index small.
baseFix :: Insn -> Integer -> Integer -> [(Int, Integer)]
baseFix x target small =
  let r = rowOf (iOp x)
      vals = M.fromList (zip (map spName (rSpecs r)) (iVals x))
      regNo n = case M.lookup n vals of
        Just (VReg ('r' : d)) | all (`elem` ['0' .. '9']) d -> Just (read d :: Int)
        _ -> Nothing
      imm n = case M.lookup n vals of { Just (VImm k) -> k; _ -> 0 }
      asm = rAsm r
      -- the operands of "mem?(...)" in the text
      inside = takeWhile (/= ')') (drop 1 (dropWhile (/= '(') (snd (breakOn "mem" asm))))
      ops = words (map (\ch -> if ch `elem` "+<#=$" then ' ' else ch) inside)
  in if not ("mem" `isInfixOf` asm) then [] else case ops of
       [b, i] | Just rb <- regNo b, not ("++" `isInfixOf` inside), regNo i == Nothing ->
         [(rb, (target - imm i) `mod` 2 ^ (32 :: Int))]
       [b, _] | Just rb <- regNo b, "++" `isInfixOf` inside -> [(rb, target)]
       [b, i, s] | Just rb <- regNo b, Just ri <- regNo i ->
         [(ri, small), (rb, (target - small * 2 ^ min 3 (imm s)) `mod` 2 ^ (32 :: Int))]
       [b] | Just rb <- regNo b -> [(rb, target)]
       _ -> []
  where
    breakOn pat s = case s of
      [] -> (s, [])
      _ | take (length pat) s == pat -> ([], s)
      ch : more -> let (a, b) = breakOn pat more in (ch : a, b)

genReg :: Gen Integer
genReg = frequency
  [ (3, choose (0, 40))
  , (3, choose (0, 2 ^ (32 :: Int) - 1))
  , (3, elements [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 31, 32, 33])
  , (1, (\x -> 2 ^ (32 :: Int) - x) <$> choose (1, 300)) ]

-- ---------------------------------------------------------------------------
-- Running and comparing

line :: Case -> String
line c = unwords ([intercalate "," (map (\w -> showHex w "") (cWords c))]
                  ++ map hex (cRegs c) ++ [hex (cPreds c)] ++ map hex (cLoops c) ++ [hex (cSeed c)])

runOracle :: FilePath -> [Case] -> IO [String]
runOracle exe cs = do
  (code, out, err) <- readProcessWithExitCode "qemu-hexagon" [exe] (unlines (map line cs))
  let ended = if code == ExitSuccess then "nothing" else "nothing (" ++ show code ++ ": " ++ take 200 err ++ ")"
  pure (lines out ++ repeat ended)

-- | The data area's bytes (as oracle_hexagon.c's fill).
fill :: Integer -> Integer -> Integer
fill seed i = ((i * 2654435761 + seed * 40503) `mod` 2 ^ (32 :: Int)) `shiftR` 11 .&. 0xFF

data Verdict = Same | Differ String | Skip String

tag :: Verdict -> String
tag v = case v of { Same -> "same"; Skip w -> takeWhile (/= ':') w; Differ w -> "DIFFER" ++ take 0 w }

judge :: Case -> String -> Verdict
judge c out = case words out of
  ["FAULT", s] -> Skip ("fault " ++ s)
  ("OK" : ex : rest) | length rest == 34 ->
    let vals = map hexI (take 33 rest)
        diffs = M.fromList [ (hexI a, hexI (drop 1 v)) | d <- splitOn ',' (rest !! 33), d /= "-", let (a, v) = break (== '=') d ]
        ss = lifted c
        st0 = initSt (regInit c) (\a -> if a >= toInteger dataBase && a < toInteger dataBase + dataLen then fill (cSeed c) (a - toInteger dataBase) else 0)
        next = codeBase + 4 * fromIntegral (length (cWords c))
    in case [ t | L.Todo t _ <- ss ] of
         t : _ -> Differ ("not lifted: " ++ t)
         [] -> case runAll st0 codeBase (64 :: Int) of
           Left why -> Skip ("lifter: " ++ why)
           Right (st, t) ->
             let to = Just t
                 exitIR = case to of
                   Nothing -> Just (0 :: Integer)
                   Just t' | t' == next -> Just 0
                           | t' == exitA -> Just 1
                           | t' == exitB -> Just 2
                           | otherwise -> Nothing
                 names = [ 'r' : show i | i <- [0 .. 27 :: Int] ] ++ ["p3:0", "sa0", "lc0", "sa1", "lc1"]
                 got r = if r == "p3:0" then Just (sum [ maybe 0 id (evalE st (L.RegE ('p' : show i))) * 256 ^ i | i <- [0 .. 3 :: Integer] ])
                         else evalE st (L.RegE r)
                 -- (no value in the IR: a NaN, as the CPU's must be)
                 regDiffs = [ r ++ ": cpu " ++ hex v ++ ", ir " ++ maybe "?" hex g | (r, v) <- zip names vals, let g = got r, g /= Just v
                            , not (g == Nothing && nan32 v) ]
                 byteIR a = evalE st (L.MemE (L.Const (toInteger dataBase + a)) 8)
                 written = [ a - toInteger dataBase | a <- M.keys (stMem st), a >= toInteger dataBase, a < toInteger dataBase + dataLen ]
                 memDiffs = [ "byte " ++ hex a ++ ": cpu " ++ hex v ++ ", ir " ++ maybe "?" hex (byteIR a)
                            | a <- M.keys diffs ++ written
                            , let v = M.findWithDefault (fill (cSeed c) a) a diffs, byteIR a /= Just v ]
                 exitDiff = [ "exit: cpu " ++ ex ++ ", ir " ++ maybe ("0x" ++ maybe "?" hex to) show exitIR | fmap show exitIR /= Just ex ]
             in if null (exitDiff ++ regDiffs ++ memDiffs) then Same
                else Differ (intercalate "; " (exitDiff ++ regDiffs ++ take 4 memDiffs) ++ "\n  ir: " ++ show ss)
  _ -> Skip ("the oracle said: " ++ take 200 out)
  where
    hexI s = case readHex s of { [(v, "")] -> v; _ -> -1 }
    splitOn ch s = case break (== ch) s of
      (a, []) -> [a]
      (a, _ : more) -> a : splitOn ch more
    -- the packets from one address on: a packet that falls through goes on
    -- to the next, a jump to one of them goes there; anywhere else ends it
    pkts = packets c
    runAll st a fuel = case lookup a pkts of
      Just ps | fuel > 0 -> run st (map wrapAddr ps) >>= \(st', to) ->
        runAll st' (maybe (head ([ b | (b, _) <- pkts, b > a ] ++ [codeBase + 4 * fromIntegral (length (cWords c))])) id to) (fuel - 1)
      Just _ -> Left "too many packets"
      Nothing -> Right (st, a)
    run :: St -> [L.Stmt] -> Either String (St, Maybe Word64)
    run st [] = Right (st, Nothing)
    run st (s : more) = case s of
      L.IfGoto e t -> case evalE st e of
        Just 0 -> run st more
        Just _ -> Right (st, Just t)
        Nothing -> Left "condition"
      L.Goto t -> Right (st, Just t)
      L.Ret -> Left "return"
      L.Call {} -> Left "call"
      -- a value the IR does not give (a NaN): the register has none
      L.Set r e | Nothing <- evalE st e -> run (sync s st { stUndef = S.insert r (stUndef st) }) more
      _ -> execStmt cfg0 st s >>= \(st', _) -> run (sync s st') more
    cfg0 = Cfg { cfgBits = bits, cfgResults = [], cfgClobber = const [] }

-- | Addresses are 32 bits: the evaluator's sums are not (a base and an
-- extended offset may carry past bit 31).
wrapAddr :: L.Stmt -> L.Stmt
wrapAddr s = case s of
  L.Set r e -> L.Set r (ex e)
  L.Store a n e -> L.Store (addr a) n (ex e)
  L.IfGoto e t -> L.IfGoto (ex e) t
  _ -> s
  where
    addr a = L.Bin L.And (ex a) (L.Const 0xFFFFFFFF)
    ex e = case e of
      L.MemE a n -> L.MemE (addr a) n
      L.Bin o a b -> L.Bin o (ex a) (ex b)
      L.Un o a -> L.Un o (ex a)
      L.Sel c a b -> L.Sel (ex c) (ex a) (ex b)
      _ -> e

-- | Register widths, as the register model has them.
bits :: String -> Int
bits r
  | ('r' : _, '_' : 'r' : _) <- break (== '_') r = 64
  | r `elem` ["p0", "p1", "p2", "p3"] = 8
  | take 4 r == "tmp1" && take 5 r == "tmp1_" = 1
  | take 5 r == "tmp8_" = 8
  | take 6 r == "tmp64_" = 64
  -- (the one access of an instruction, "Disasm.IR.Typed.Access")
  | take 6 r `elem` ["loaded", "stored"], [(n, _)] <- reads (drop 6 r) = n
  | otherwise = 32

-- | A single NaN's bits (the CPU's NaN of a double has them in both halves).
nan32 :: Integer -> Bool
nan32 v = (v `shiftR` 23) .&. 0xFF == 0xFF && v .&. 0x7FFFFF /= 0

-- | The views kept in step: a pair and its halves, p3:0 and the predicates.
-- A register with no value makes its views have none.
sync :: L.Stmt -> St -> St
sync s st | L.Set r _ <- s, r `S.member` stUndef st = st { stUndef = S.union (stUndef st) (S.fromList (viewsOf r)) }
  where
    viewsOf r = case break (== '_') r of
      ('r' : hi, '_' : 'r' : lo) -> ['r' : hi, 'r' : lo]
      _ | 'r' : d <- r, all (`elem` ['0' .. '9']) d, not (null d) ->
            let n = read d :: Int; l = n - n `mod` 2 in ['r' : show (l + 1) ++ "_r" ++ show l]
        | otherwise -> []
sync s st = case s of
  L.Set r _
    | r == "p3_p0" -> let v = val r in foldl (\acc i -> put ('p' : show i) ((v `shiftR` (8 * i)) .&. 0xFF) acc) st [0 .. 3 :: Int]
    | r `elem` ["p0", "p1", "p2", "p3"] -> put "p3_p0" (sum [ val ('p' : show i) `shiftL` (8 * i) | i <- [0 .. 3 :: Int] ]) st
    | (hi, '_' : 'r' : lo) <- break (== '_') r, take 1 hi == "r" ->
        let v = val r in put ('r' : lo) (v .&. 0xFFFFFFFF) (put hi (v `shiftR` 32) st)
    | 'r' : d <- r, all (`elem` ['0' .. '9']) d, not (null d) ->
        let n = read d :: Int; l = n - n `mod` 2
            pr = 'r' : show (l + 1) ++ "_r" ++ show l
        in put pr (val ('r' : show (l + 1)) `shiftL` 32 .|. val ('r' : show l)) st
  _ -> st
  where
    val r = maybe 0 id (evalE st (L.RegE r))
    put r v acc = acc { stRegs = M.insert r v (stRegs acc) }

regInit :: Case -> String -> Integer
regInit c r = M.findWithDefault 0 r m
  where
    rs = M.fromList (zip [ 'r' : show i | i <- [0 .. 27 :: Int] ] (cRegs c))
    m = M.unions
      [ rs
      , M.fromList [ ('p' : show i, (cPreds c `shiftR` (8 * i)) .&. 0xFF) | i <- [0 .. 3 :: Int] ]
      , M.fromList [("p3_p0", cPreds c)]
      , M.fromList (zip ["sa0", "lc0", "sa1", "lc1"] (cLoops c))
      , M.fromList [ ('r' : show (l + 1) ++ "_r" ++ show l, M.findWithDefault 0 ('r' : show (l + 1)) rs `shiftL` 32 .|. M.findWithDefault 0 ('r' : show l) rs)
                   | l <- [0, 2 .. 26 :: Int] ] ]

propCpu :: IO FilePath -> Property
propCpu getExe = forAllShow (vectorOf 300 genCase) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  outs <- runOracle exe cs
  let verdicts = zip cs (zipWith judge cs outs)
      bad = [ (c, why) | (c, Differ why) <- verdicts ]
  pure $ tabulate "outcome" [ tag v | (_, v) <- verdicts ]
       $ counterexample (show (length bad) ++ " of " ++ show (length cs) ++ " differ:\n"
                         ++ unlines [ show c ++ "\n  " ++ why | (c, why) <- take 6 bad ]) (null bad)
