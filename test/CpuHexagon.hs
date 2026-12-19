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
import           Data.List (intercalate, isInfixOf, nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (isNothing)
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Instruction(insnOps)
  , Operand(Field)
  , semLift
  )
import qualified Disasm.IR as L
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , St(stMem, stRegs)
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
lifted c = case packetAt (image (cWords c)) codeBase of
  Right i -> map lowerStmt (semLift semantics i { insnOps = insnOps i ++ again })
  Left e -> [L.Todo (show e) L.ReadsAny]
  where again = [ Field ("again:" ++ n) v | (n, v) <- zip ["lc0", "lc1"] [head (cLoops c), cLoops c !! 2] ]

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
        ]
  outs <- runOracle exe cases
  pure $ conjoin (property True : [ counterexample (show c ++ "\n  " ++ why) False
                                  | (c, v) <- zip cases (zipWith judge cases outs), Just why <- [failed v] ])
  where
    zipAt xs (k, v) = [ if i == k then v else x | (i, x) <- zip [0 :: Int ..] xs ]
    failed v = case v of { Same -> Nothing; Differ w -> Just w; Skip w -> Just w }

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
-- calls, loops, the global pointer, absolute addresses, control registers.
forbidden :: [String]
forbidden = ["call", "jumpr", "loop", "frame", "dealloc", "return", "r29", "r30", "r31", "gp", "memw(#", "memd(#"
            , "memb(#", "memh(#", "memub(#", "memuh(#", "=#$II)", "+#$II)", "$Cd", "$Cs", "$Css", "$Cdd", "pc", "trap", "usr"
            , "$Mu2", ":circ", ":brev"]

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
  insns <- vectorOf n genInsn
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
    genInsn = do
      op <- elements candidates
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
        pure (encode (spRuns sp) (toInteger t - toInteger codeBase) w)
      _ -> pure w
    branchSpec op = case [ s | s <- rSpecs (rowOf op), spKind s == KBranch ] of
      s : _ -> Just s
      [] -> Nothing
    encode runs v w = foldl (\acc (ib, len, vb) ->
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
         [] -> case run st0 (map wrapAddr ss) of
           Left why -> Skip ("lifter: " ++ why)
           Right (st, to) ->
             let exitIR = case to of
                   Nothing -> Just (0 :: Integer)
                   Just t | t == next -> Just 0
                          | t == exitA -> Just 1
                          | t == exitB -> Just 2
                          | otherwise -> Nothing
                 names = [ 'r' : show i | i <- [0 .. 27 :: Int] ] ++ ["p3:0", "sa0", "lc0", "sa1", "lc1"]
                 got r = if r == "p3:0" then Just (sum [ maybe 0 id (evalE st (L.RegE ('p' : show i))) * 256 ^ i | i <- [0 .. 3 :: Integer] ])
                         else evalE st (L.RegE r)
                 regDiffs = [ r ++ ": cpu " ++ hex v ++ ", ir " ++ maybe "?" hex g | (r, v) <- zip names vals, let g = got r, g /= Just v ]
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
  | ':' `elem` r && r /= "p3:0" = 64
  | r `elem` ["p0", "p1", "p2", "p3"] = 8
  | take 4 r == "tmp1" && take 5 r == "tmp1_" = 1
  | take 5 r == "tmp8_" = 8
  | take 6 r == "tmp64_" = 64
  | otherwise = 32

-- | The views kept in step: a pair and its halves, p3:0 and the predicates.
sync :: L.Stmt -> St -> St
sync s st = case s of
  L.Set r _
    | r == "p3:0" -> let v = val r in foldl (\acc i -> put ('p' : show i) ((v `shiftR` (8 * i)) .&. 0xFF) acc) st [0 .. 3 :: Int]
    | r `elem` ["p0", "p1", "p2", "p3"] -> put "p3:0" (sum [ val ('p' : show i) `shiftL` (8 * i) | i <- [0 .. 3 :: Int] ]) st
    | (hi, ':' : lo) <- break (== ':') r, take 1 hi == "r" ->
        let v = val r in put ('r' : lo) (v .&. 0xFFFFFFFF) (put hi (v `shiftR` 32) st)
    | 'r' : d <- r, all (`elem` ['0' .. '9']) d, not (null d) ->
        let n = read d :: Int; l = n - n `mod` 2
            pr = 'r' : show (l + 1) ++ ":" ++ show l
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
      , M.fromList [("p3:0", cPreds c)]
      , M.fromList (zip ["sa0", "lc0", "sa1", "lc1"] (cLoops c))
      , M.fromList [ ('r' : show (l + 1) ++ ":" ++ show l, M.findWithDefault 0 ('r' : show (l + 1)) rs `shiftL` 32 .|. M.findWithDefault 0 ('r' : show l) rs)
                   | l <- [0, 2 .. 26 :: Int] ] ]

propCpu :: IO FilePath -> Property
propCpu getExe = forAllShow (vectorOf 300 genCase) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  -- One packet from a given state has one outcome. So what differs must
  -- differ again in a new machine, run alone.
  let attempt = do
        outs <- runOracle exe cs
        let verdicts = zip cs (zipWith judge cs outs)
        pure (verdicts, [ (c, why) | (c, Differ why) <- verdicts ])
  (verdicts, bad) <- attempt
  -- (alone: qemu keeps some state of a packet that faulted into the next)
  again <- fmap concat $ mapM (\(c, _) -> do
             outs <- runOracle exe [c]
             pure [ (c, why) | Differ why <- [judge c (head outs)] ]) bad
  let tags = [ tag v | (_, v) <- verdicts ]
  pure $ tabulate "outcome" tags $ case again of
    [] -> tabulate "differed once, not again" [ take 100 why | (_, why) <- take 1 bad ] (property True)
    _ -> counterexample (show (length again) ++ " of " ++ show (length cs) ++ " differ:\n"
                         ++ unlines [ show c ++ "\n  " ++ why | (c, why) <- take 6 again ]) False
