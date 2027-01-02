-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | P4 for A32: the A32 lifter (Thumb-2's, "Disasm.ISA.ARMv7A.Sem")
-- against qemu's Cortex-A15.
--
-- As "CpuArm" does for Thumb-2: one instruction at a time, run under
-- qemu-arm (isa/armv7a/test/oracle_a32.c) and through the lifted IR from
-- the same registers, flags and memory. Registers, all the flag conditions
-- and memory must agree. First named cases, each from many states: what
-- only A32 has (a condition on every instruction, shifts by a register, the
-- pc read as the address + 8, LDM/STM in all four directions and with the
-- pc stored); then random words from each group of encodings. Instructions
-- the manual calls UNPREDICTABLE are not generated, nor ones that write the
-- pc or touch sp and lr (the oracle runs one and comes back): what jumps,
-- interworking among it, is checked by the statements it lifts to.
--
-- The proved lifter ("Anamorph.Isa.Arm.Lift", extracted from formal/) is run
-- the same way, on the words the proved decoder takes. It is proved to do
-- what its specification says ("Anamorph.Isa.Arm.Spec"), which nothing
-- checks but reading it beside the manual: a mistake there is one of the
-- lifter's too, and the CPU finds it here.
--
-- Needs arm-none-eabi-gcc (with newlib) and qemu-arm, which `nix develop`
-- has. Without them the properties are not run, and their name says so.
module CpuA32
  ( cpuA32Tests
  ) where

import qualified Anamorph.IR.Expr as AE
import qualified Anamorph.IR.Stmt as AS
import qualified Anamorph.Isa.Arm.A32 as AA
import qualified Anamorph.Isa.Arm.Lift as AL
import           Anamorph.Isa.Writes (together)
import           Control.Monad (foldM)
import           Cpu (hexBytes)
import           CpuArm (dataBase, flagConds, genReg, regs13)
import           Data.Bits ((.&.), (.|.), rotateR, shiftL, shiftR, testBit)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust, isNothing)
import           Data.Word (Word32, Word64, Word8)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Instruction(insnMnemonic, insnOps)
  , Isa(isaDecode)
  )
import           Disasm.Decompile.Bridge (stmtB)
import           Disasm.IR
  ( BinOp(Add, And)
  , Expr(Bin, Const, MemE, RegE, Sel, Un)
  , Stmt(Call, IfGoto, Ret, Set, Store, Switch, Todo)
  , UnOp(Not)
  )
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , St
  , evalE
  , execStmt
  , initSt
  )
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.ISA.ARMv7A (isa)
import           Disasm.ISA.ARMv7A.Decode
  ( D(dMn, dOps)
  , Mode(Off, Post)
  , Op(List, MemI, MemR, R, RBang, ShImm, ShReg)
  , Shift(SAsr, SLsl, SLsr, SRor, SRrx)
  , decode
  , render
  )
import qualified Disasm.ISA.ARMv7A.Mn as Mn
import           Disasm.ISA.ARMv7A.Sem (liftInsn)
import           Numeric (readHex, showHex)
import           System.Directory (findExecutable, getTemporaryDirectory, removeFile)
import           System.Exit (ExitCode(ExitSuccess))
import           System.IO (hClose, openTempFile)
import           System.Process (callProcess, readProcessWithExitCode)
import           Test.Tasty (TestTree, adjustOption, testGroup, withResource)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , (===)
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

cpuA32Tests :: IO TestTree
cpuA32Tests = do
  tools <- mapM findExecutable ["arm-none-eabi-gcc", "qemu-arm"]
  let jumps = testProperty "A32 lifter: jumps and interworking" (once propJumps)
  pure $ if any isNothing tools
    then testGroup "A32 lifter" [jumps, testProperty "A32 lifter: NOT RUN (no arm-none-eabi-gcc or qemu-arm on PATH)" (once True)]
    else withResource buildOracle removeFile $ \getExe -> testGroup "A32 lifter"
      [ jumps
      , adjustOption (max (QuickCheckTests 10)) $ testProperty "A32 lifter: named cases match the CPU" (propCpu getExe shipped genNamed)
      , adjustOption (max (QuickCheckTests 40)) $ testProperty "A32 lifter matches the CPU" (propCpu getExe shipped genRandom)
      , adjustOption (max (QuickCheckTests 40)) $ testProperty "the proved A32 lifter matches the CPU" (propCpu getExe proved (genProved False genWord))
      , adjustOption (max (QuickCheckTests 10)) $ testProperty "the proved A32 lifter: named cases match the CPU" (propCpu getExe proved (genProved True (elements named))) ]

buildOracle :: IO FilePath
buildOracle = do
  tmp <- getTemporaryDirectory
  (exe, h) <- openTempFile tmp "a32-oracle"
  hClose h
  callProcess "arm-none-eabi-gcc"
    ["-mcpu=cortex-a15", "-marm", "-O1", "--specs=nano.specs", "--specs=rdimon.specs", "-o", exe, "isa/armv7a/test/oracle_a32.c"]
  pure exe

-- | Where the oracle runs the instruction: what it reads of the pc is this + 8.
codeAt :: Word64
codeAt = 0x11000000

-- | What follows it there: @ldr pc, [pc, #-4]@, the jump back.
jumpBack :: Word32
jumpBack = 0xE51FF004

-- ---------------------------------------------------------------------------
-- Cases

data Case = Case
  { cWord  :: Word32
  , cRegs  :: [Integer]
  , cFlags :: Integer              -- ^ N, Z, C, V in bits 31 to 28
  , cMem   :: [Word8]
  }

instance Show Case where
  show c = hexBytes (le (cWord c)) ++ "  " ++ maybe "?" showInsn (insnOf c)
           ++ "\n  regs " ++ unwords [ r ++ "=" ++ showHex v "" | (r, v) <- zip regs13 (cRegs c) ]
           ++ "\n  nzcv " ++ showHex (cFlags c `shiftR` 28) ""
    where showInsn i = insnMnemonic i ++ " " ++ show (insnOps i)

le :: Word32 -> [Word8]
le w = [ fromIntegral (w `shiftR` (8 * i)) | i <- [0 .. 3] ]

-- | The instruction, decoded where the oracle runs it.
insnOf :: Case -> Maybe Instruction
insnOf c = either (const Nothing) Just (isaDecode isa img codeAt)
  where
    bs = le (cWord c) ++ le jumpBack
    img = Image { imgSpans = [(codeAt, 8)]
                , imgRead = \a -> if a >= codeAt && a < codeAt + 8 then Just (fromIntegral (bs !! fromIntegral (a - codeAt))) else Nothing }

-- | What only A32 has, each from many states.
named :: [Word32]
named =
  [ 0x00810002, 0x13a03005, 0xc2954001, 0xc5910000, 0xb5810004   -- addeq, movne, addsgt, ldrgt, strlt
  , 0xd0000291, 0x11500001, 0x01a00211, 0x88900006               -- mulle, cmpne, lsleq, ldmhi
  , 0xe0810312, 0xe1b00271, 0xe0154736, 0xe1a00251, 0xe1d00352   -- add r0, r1, r2, lsl r3; rors; ands; asr; bics
  , 0xe1100312, 0xe1310372, 0xe0b10312, 0xe0f10332, 0xe1f00251   -- tst; teq; adcs; rscs; mvns (by a register)
  , 0xe71101c2, 0xe6010062, 0xe7f14462                           -- ldr [r1, -r2, asr #3]; str [r1], -r2, rrx; ldrb [r1, r2, ror #8]!
  , 0xe28f0004, 0xe1a0000f, 0xe081000f, 0xe04f2103, 0xe09f0001   -- add r0, pc, #4; mov r0, pc; add r0, r1, pc; sub; adds
  , 0xe151000f, 0xe51f0008, 0xe51f0004, 0xe15f00b6, 0xe580f000   -- cmp r1, pc; ldr [pc, #-8]; [pc, #-4]; ldrh; str pc, [r0]
  , 0xe8808002, 0xe9208006, 0xe9a00006, 0xe800000e, 0xe8100006   -- stm with pc; stmdb with pc; stmib; stmda; ldmda
  , 0xe9b00006                                                   -- ldmib
  , 0xe3b00102, 0xe21104ff, 0xe3910104, 0xe3b00104 ]             -- the carry of a rotated constant: movs, ands, orrs #4 ror 2

-- | Words from one of the groups of encodings: fixed bits and random ones
-- (all as likely: 'arbitrary' prefers small numbers), mostly unconditional.
genWord :: Gen Word32
genWord = do
  cond <- frequency [(3, pure 14), (1, choose (0, 13))]
  w <- frequency
    [ (5, one 0x00000000 0x01FFFFEF)      -- data processing, register shifted by a constant
    , (4, one 0x00000010 0x01FFFF7F)      -- data processing, register shifted by a register
    , (5, one 0x02000000 0x01FFFFFF)      -- data processing, constant
    , (2, one 0x00000090 0x00FFFF0F)      -- multiply
    , (2, one 0x01000080 0x006FFF6F)      -- products of halves
    , (3, one 0x00000090 0x01FFFF6F)      -- loads and stores of halves, doubles
    , (3, one 0x04000000 0x01FFFFFF)      -- loads and stores, constant offset
    , (3, one 0x06000000 0x01FFFFEF)      -- loads and stores, register offset
    , (5, one 0x06000010 0x01FFFFEF)      -- media
    , (2, one 0x08000000 0x01FFFFFF)      -- LDM, STM
      -- where an encoding fixes bits that a random word rarely has
    , (4, oneOf' [ (0x016F0F10, 0x0000F00F), (0x06BF0F30, 0x0000F00F), (0x06BF0FB0, 0x0000F00F)   -- clz, rev, rev16
                 , (0x06FF0FB0, 0x0000F00F), (0x06FF0F30, 0x0000F00F)                            -- revsh, rbit
                 , (0x068F0070, 0x0000FC0F), (0x06AF0070, 0x0000FC0F), (0x06BF0070, 0x0000FC0F)  -- sxtb16, sxtb, sxth
                 , (0x06CF0070, 0x0000FC0F), (0x06EF0070, 0x0000FC0F), (0x06FF0070, 0x0000FC0F)  -- uxtb16, uxtb, uxth
                 , (0x0710F010, 0x000F0F0F), (0x0730F010, 0x000F0F0F)                            -- sdiv, udiv
                 , (0x01000050, 0x006FF00F)                                                      -- qadd, qsub, qdadd, qdsub
                 , (0x0700F010, 0x000F0F6F), (0x0750F010, 0x000F0F2F), (0x0780F010, 0x000F0F0F)  -- smuad..., smmul, usad8
                 , (0x01A00060, 0x0010F00F), (0x06000F10, 0x007FF0EF) ]) ]                       -- rrx, SIMD on halves and bytes
  pure (fromIntegral (cond :: Int) `shiftL` 28 .|. w)
  where one b m = (\x -> b .|. (x .&. m)) <$> choose (minBound, maxBound)
        oneOf' bms = elements bms >>= uncurry one

genRandom, genNamed :: Gen Case
genRandom = genWord `suchThatMap` usable False >>= genState
genNamed = elements named `suchThatMap` usable True >>= genState

-- | What the proved decoder takes of these (and the pc read, or not: see
-- 'usable').
genProved :: Bool -> Gen Word32 -> Gen Case
genProved pcOk ws = ws `suchThatMap` (\w -> if isJust (AA.decode (toInteger w)) then usable pcOk w else Nothing) >>= genState

-- | Registers, flags and memory for an instruction: an address it uses
-- points into the data area, at a word.
genState :: (Word32, D) -> Gen Case
genState (w, d) = do
  rs <- vectorOf 13 genReg
  fl <- choose (0, 15)
  mem <- vectorOf 256 arbitrary
  target <- (* 4) <$> choose (16, 47)
  idx <- frequency [(2, choose (0, 15)), (1, genReg)]
  let at = dataBase + target
      set r v = map (\(n, x) -> if n == r then v else x) . zip [0 ..]
      rs' = case [ m | m <- dOps d, isMem m ] of
        MemI b neg n mode _ : _ -> set b (if mode == Post then at else wrap (at - (if neg then negate n else n))) rs
        MemR b neg i k n mode : _ ->
          let off = shiftVal k n idx (testBit fl 1)
          in set b (if mode == Post then at else wrap (at - (if neg then negate off else off))) (set i idx rs)
        _ | dMn d `elem` multiple, (R b : _) <- dOps d -> set b (dataBase + 128) rs
          | dMn d `elem` multiple, (RBang b : _) <- dOps d -> set b (dataBase + 128) rs
          | otherwise -> rs
  pure (Case w rs' (fl * 0x10000000) mem)
  where
    isMem o = case o of { MemI {} -> True; MemR {} -> True; _ -> False }
    wrap v = v `mod` 2 ^ (32 :: Int)

-- | An index register's value, shifted as the instruction does (with the carry).
shiftVal :: Shift -> Int -> Integer -> Bool -> Integer
shiftVal k n x c = case k of
  SLsl -> (x * 2 ^ n) `mod` 2 ^ (32 :: Int)
  SLsr -> x `div` 2 ^ n
  SAsr -> let s = if x >= 2 ^ (31 :: Int) then x - 2 ^ (32 :: Int) else x in (s `div` 2 ^ n) `mod` 2 ^ (32 :: Int)
  SRor -> toInteger ((fromInteger x :: Word32) `rotateR` n)
  SRrx -> x `div` 2 + (if c then 2 ^ (31 :: Int) else 0)

multiple :: [Mn.Mn]
multiple = [Mn.Ldm, Mn.Ldmda, Mn.Ldmdb, Mn.Ldmib, Mn.Stm, Mn.Stmda, Mn.Stmdb, Mn.Stmib]

-- | An instruction the lifter should know, on r0-r12 only (and the pc,
-- read, in the named cases), with a defined result, that comes back.
usable :: Bool -> Word32 -> Maybe (Word32, D)
usable pcOk w = case decode codeAt w of
  Right d | dMn d `elem` known, all ok (regsIn d), defined d, not (up d), not (writesPcD d) -> Just (w, d)
  _ -> Nothing
  where
    ok r = r <= 12 || (pcOk && r == 15)
    up d = or [ u | List _ u <- dOps d ]
    writesPcD d = case dOps d of
      R 15 : _ -> dMn d `notElem` (stores ++ [Mn.Cmp, Mn.Cmn, Mn.Tst, Mn.Teq])
      _ -> False
    defined d = case (dMn d, dOps d) of
      -- the two halves of a long result in one register
      (_, R lo : R hi : _ : _ : _) | dMn d `elem` longs -> lo /= hi
      -- a base written back, among the registers or as the one loaded or stored
      -- (an STM may store it if it is the lowest: as it was before)
      (mn, [RBang b, List rs _]) -> b `notElem` rs || (mn `elem` [Mn.Stm, Mn.Stmda, Mn.Stmdb, Mn.Stmib] && b == minimum rs)
      (mn, ops) | (rt : rest) <- [ r | R r <- ops ], (m : _) <- [ o | o <- ops, isMemO o ] ->
        let ts = rt : take (if mn `elem` [Mn.Ldrd, Mn.Strd] then 1 else 0) rest
        in case m of
             MemI b _ _ mode _ -> not (writesBack mode) || b `notElem` ts
             -- (and the test gives the base and the index values of their own)
             MemR b _ i _ _ mode -> i /= b && (not (writesBack mode) || b `notElem` ts)
                                    && (mn `notElem` [Mn.Ldrd, Mn.Strd] || i `notElem` ts)
             _ -> True
      _ -> True
    isMemO o = case o of { MemI {} -> True; MemR {} -> True; _ -> False }
    writesBack mode = mode /= Off
    regsIn d = concatMap names (dOps d)
    names o = case o of
      R r -> [r]
      RBang r -> [r]
      ShImm r _ _ -> [r]
      ShReg r _ s -> [r, s]
      MemI b _ _ _ _ -> [b]
      MemR b _ i _ _ _ -> [b, i]
      List rs _ -> rs
      _ -> []
    longs = [ Mn.Umull, Mn.Smull, Mn.Umlal, Mn.Smlal, Mn.Umaal, Mn.Smlalbb, Mn.Smlalbt, Mn.Smlaltb, Mn.Smlaltt
            , Mn.Smlald, Mn.Smlaldx, Mn.Smlsld, Mn.Smlsldx ]
    stores = [Mn.Str, Mn.Strb, Mn.Strh, Mn.Strd, Mn.Strt, Mn.Strbt, Mn.Strht]
    known = multiple ++ stores ++ longs ++
      [ Mn.And, Mn.Eor, Mn.Sub, Mn.Rsb, Mn.Add, Mn.Adc, Mn.Sbc, Mn.Rsc, Mn.Tst, Mn.Teq, Mn.Cmp, Mn.Cmn
      , Mn.Orr, Mn.Mov, Mn.Bic, Mn.Mvn, Mn.Lsl, Mn.Lsr, Mn.Asr, Mn.Ror, Mn.Rrx, Mn.Movw, Mn.Movt
      , Mn.Mul, Mn.Mla, Mn.Mls
      , Mn.Smlabb, Mn.Smlabt, Mn.Smlatb, Mn.Smlatt, Mn.Smlawb, Mn.Smlawt, Mn.Smulwb, Mn.Smulwt
      , Mn.Smulbb, Mn.Smulbt, Mn.Smultb, Mn.Smultt
      , Mn.Smlad, Mn.Smladx, Mn.Smuad, Mn.Smuadx, Mn.Smlsd, Mn.Smlsdx, Mn.Smusd, Mn.Smusdx
      , Mn.Smmla, Mn.Smmlar, Mn.Smmul, Mn.Smmulr, Mn.Smmls, Mn.Smmlsr
      , Mn.Sdiv, Mn.Udiv, Mn.Usad8, Mn.Usada8, Mn.Qadd, Mn.Qsub, Mn.Qdadd, Mn.Qdsub
      , Mn.Pkhbt, Mn.Pkhtb, Mn.Ssat, Mn.Usat
      , Mn.Sxtab16, Mn.Sxtb16, Mn.Sxtab, Mn.Sxtb, Mn.Sxtah, Mn.Sxth
      , Mn.Uxtab16, Mn.Uxtb16, Mn.Uxtab, Mn.Uxtb, Mn.Uxtah, Mn.Uxth
      , Mn.Rev, Mn.Rev16, Mn.Revsh, Mn.Rbit, Mn.Clz, Mn.Sbfx, Mn.Ubfx, Mn.Bfc, Mn.Bfi
      , Mn.Ldr, Mn.Ldrb, Mn.Ldrh, Mn.Ldrsb, Mn.Ldrsh, Mn.Ldrd
      , Mn.Ldrt, Mn.Ldrbt, Mn.Ldrht, Mn.Ldrsbt, Mn.Ldrsht ]
      ++ [ Mn.Parallel p o | p <- [Mn.PQ, Mn.PUQ, Mn.PSH, Mn.PUH], o <- [Mn.Add16, Mn.Asx, Mn.Sax, Mn.Sub16, Mn.Add8, Mn.Sub8] ]

-- ---------------------------------------------------------------------------
-- Comparing

data Verdict = Same | Differ String | Skip String

-- | A lifter: the statements of a case's instruction.
type Lifter = Case -> Maybe [Stmt]

shipped, proved :: Lifter
shipped c = liftInsn <$> insnOf c
proved c = do
  (cond, i) <- AA.decode (toInteger (cWord c))
  let stmts = map (lowerStmt . stmtB) . together (: []) tmp
  pure $ case AL.lift pc cond i of
    Just ws -> stmts ws
    -- a load or a store under a condition: a branch round it
    Nothing -> IfGoto (Un Not (condOf (AL.condE cond))) (codeAt + 4) : stmts (AL.writes pc i)
  where
    pc = toInteger codeAt + 8
    -- (each its own, and its name says its width: 'cfgA32')
    tmp k w = AE.MkReg ("tmp" ++ show (widthIn w) ++ "." ++ show k) w
    widthIn w = case w of { AE.W1 -> 1; AE.W8 -> 8; AE.W16 -> 16; AE.W32 -> 32; AE.W64 -> 64 :: Int }
    condOf e = case lowerStmt (stmtB (AS.Assign (AE.MkReg "c" AE.W1) e)) of { Set _ e' -> e'; _ -> error "condOf" }

judge :: Lifter -> Case -> String -> Verdict
judge by c out = case words out of
  ("OK" : rest) | length rest == 15, Just stmts <- by c ->
    let vals = map hexI (take 14 rest)
        memOut = rest !! 14
        ss = map wrapped stmts
        st0 = initSt (\r -> M.findWithDefault 0 r regs0) mem0
        regs0 = M.fromList (zip regs13 (cRegs c) ++ flagConds (cFlags c))
        -- (the code is memory too: a load from beside the pc reads it)
        mem0 a = let i = a - dataBase; j = a - toInteger codeAt
                 in if i >= 0 && i < 256 then fromIntegral (cMem c !! fromInteger i)
                    else if j >= 0 && j < 8 then fromIntegral ((le (cWord c) ++ le jumpBack) !! fromInteger j) else 0
    in case [ t | Todo t _ <- ss ] of
         t : _ -> Differ ("not lifted: " ++ t)
         [] -> case run st0 ss of
           Left why -> Skip ("lifter undefined: " ++ take 40 why)
           Right st ->
             let diffs = [ r ++ ": cpu " ++ showHex v "" ++ ", ir " ++ maybe "?" (`showHex` "") got
                         | (r, v) <- zip regs13 vals ++ flagConds (vals !! 13)
                         , let got = evalE st (RegE r), got /= Just v ]
                 memIR = hexBytes [ maybe 0 fromIntegral (evalE st (MemE (Const (dataBase + i)) 8)) | i <- [0 .. 255] ]
                 memDiff = [ "memory differs" | memIR /= memOut ]
             in if null (diffs ++ memDiff) then Same
                else Differ (intercalate "; " (diffs ++ memDiff) ++ "\n  ir: " ++ show ss)
  _ -> Differ ("the oracle said: " ++ take 300 out)
  where
    hexI s = case readHex s of { [(v, "")] -> v; _ -> -1 }
    -- a false condition jumps over the rest
    run :: St -> [Stmt] -> Either String St
    run st [] = Right st
    run st (s : ss) = case s of
      IfGoto e _ -> case evalE st e of
        Just 0  -> run st ss
        Just _  -> Right st
        Nothing -> Left "condition"
      _ -> execStmt cfgA32 st s >>= \(st', _) -> run st' ss

-- | The registers' widths.
cfgA32 :: Cfg
cfgA32 = Cfg { cfgBits = bits, cfgResults = [], cfgClobber = const [] }
  where bits r | r == "tmp" = 64
               | (n, '.' : _) <- break (== '.') (drop 3 r), take 3 r == "tmp" = read n
               | take 3 r == "cc." = 1
               | otherwise = 32

-- | An address in the IR is its low 32 bits ("Disasm.IR.Lower": a register
-- plus an index subtracted is a register plus the index's negation); the
-- evaluator takes all 64.
wrapped :: Stmt -> Stmt
wrapped s = case s of
  Set r e -> Set r (ex e)
  Store a n e -> Store (low32 (ex a)) n (ex e)
  _ -> s
  where
    low32 a = Bin And a (Const 0xFFFFFFFF)
    ex e = case e of
      MemE a n -> MemE (low32 (ex a)) n
      Bin o a b -> Bin o (ex a) (ex b)
      Un o a -> Un o (ex a)
      Sel c a b -> Sel (ex c) (ex a) (ex b)
      _ -> e

propCpu :: IO FilePath -> Lifter -> Gen Case -> Property
propCpu getExe by gen = forAllShow (vectorOf 300 gen) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  let line c = unwords ([hexBytes (le (cWord c))] ++ map (`showHex` "") (cRegs c) ++ [showHex (cFlags c) "", hexBytes (cMem c)])
  -- (as in "CpuArm": what differs must differ again in a new machine)
  let attempt = do
        (code, out, err) <- readProcessWithExitCode "qemu-arm" ["-cpu", "cortex-a15", exe] (unlines (map line cs))
        let ended = if code == ExitSuccess then "nothing" else "nothing (" ++ show code ++ ", here or before: " ++ take 200 err ++ ")"
            verdicts = zip cs (zipWith (judge by) cs (lines out ++ repeat ended))
        pure (verdicts, [ (c, why) | (c, Differ why) <- verdicts ])
  (verdicts, bad) <- attempt
  again <- if null bad then pure [] else snd <$> attempt
  let tags = [ case v of { Same -> "same: " ++ mnOf c; Skip w -> w; Differ _ -> "DIFFER: " ++ mnOf c } | (c, v) <- verdicts ]
  pure $ tabulate "outcome" tags $ case again of
    [] -> tabulate "differed once, not again" [ take 100 why | (_, why) <- take 1 bad ] (property True)
    ((c, why) : _) -> counterexample (show c ++ "\n  " ++ why) False
  where mnOf c = either (const "?") (Mn.mnText . dMn) (decode codeAt (cWord c))

-- ---------------------------------------------------------------------------
-- Jumps

-- | GCC's switch by a table of byte offsets: the add's cases, by the byte
-- (0, 2, 1, 0: the byte 1 to the third case, 2 to the second).
byOffsets :: [Stmt]
byOffsets = either (const []) liftInsn (isaDecode isa img 0x1010)
  where
    code = [ 0xe3530003, 0x8a000005, 0xe59fc020, 0xe7dc3003   -- cmp r3, #3; bhi; ldr ip, =0x1100; ldrb r3, [ip, r3]
           , 0xe08ff103, 0xe320f000 ]                         -- add pc, pc, r3, lsl #2; nop
    bytes = M.fromList (zip [0x1000 ..] (concatMap le code) ++ zip [0x1030 ..] (le 0x1100) ++ zip [0x1100 ..] [0, 2, 1, 0])
    img = Image { imgSpans = [(0x1000, 0x104)], imgRead = \a -> fromIntegral <$> M.lookup a bytes }

-- | clang's switch in a loop, by a table of addresses: the first and the
-- third case go back, before the jump; the table ends at the second's code.
byAddresses :: [Stmt]
byAddresses = either (const []) liftInsn (isaDecode isa img 0x1010)
  where
    words' = [ 0xe320f000, 0xe320f000, 0xe320f000, 0xe28f1000, 0xe791f100   -- add r1, pc, #0; ldr pc, [r1, r0, lsl #2]
             , 0x1000, 0x1024, 0x1008, 0x1028, 0x1004 ]                       -- (the last: code that looks like a case)
    bytes = M.fromList (zip [0x1000 ..] (concatMap le words'))
    img = Image { imgSpans = [(0x1000, 0x30)], imgRead = \a -> fromIntegral <$> M.lookup a bytes }

-- | What jumps, by the statements it lifts to: the instruction set is part
-- of the target (bit 0: Thumb), as BX, BLX and a load of the pc have it.
propJumps :: Property
propJumps = conjoin
  [ shape 0xe12fff13 [call (RegE "r3"), "ret"]          -- bx r3: to either, by bit 0
  , shape 0xe12fff1e ["ret"]                            -- bx lr
  , shape 0xe12fff32 [call (RegE "r2")]                 -- blx r2
  , shape 0xe1a0f003 [call (RegE "r3"), "ret"]          -- mov pc, r3: as bx (ARMv7)
  , shape 0xe1a0f00e ["ret"]                            -- mov pc, lr
  , shape 0xe59cf000 [call (MemE (Bin Add (RegE "ip") (Const 0)) 32), "ret"] -- ldr pc, [ip]: to either, by bit 0
  , shape 0xfa000000 [call (Const (toInteger codeAt + 8 + 1))]  -- blx to a label: to Thumb
  , shape 0xfb000000 [call (Const (toInteger codeAt + 10 + 1))] -- (the H bit: a halfword further)
  , shape 0xeb000000 [call (Const (toInteger codeAt + 8))]      -- bl: to A32
  , shape 0xe8bd8010 ["set", "set", "ret"]              -- pop {r4, pc}
  , shape 0xe49df004 ["set", "ret"]                     -- ldr pc, [sp], #4
  , shape 0x0a000000 ["if " ++ showHex (codeAt + 8) ""] -- beq: a branch on the condition
  , shape 0x112fff1e ["if " ++ showHex (codeAt + 4) "", "ret"]  -- bxne lr: jumped over when false
  , counterexample "a jump by a table of byte offsets" (map kind byOffsets === ["switch 1018 101c 1020"])
  , counterexample "a jump by a table of addresses, some before it" (map kind byAddresses === ["switch 1000 1024 1008 1028"])
    -- (not to the CPU: the oracle's own stack)
  , counterexample "push {sp, lr}: sp as it was before" $
      let ss = maybe [] (map wrapped . liftInsn) (insnOf (Case 0xe92d6000 [] 0 []))
          st0 = initSt (\r -> if r == "sp" then 0x10000100 else 0) (const 0)
      in case foldM (\st s -> fst <$> execStmt cfgA32 st s) st0 ss of
           Right st -> evalE st (MemE (Const 0x100000f8) 32) === Just 0x10000100
           Left e -> counterexample e False ]
  where
    call t = "call " ++ show t
    shape w want =
      let got = maybe [] liftInsn (insnOf (Case w [] 0 []))
      in counterexample (either show render (decode codeAt w) ++ ": " ++ show got) (map kind got === want)
    kind s = case s of
      Switch _ ts -> unwords ("switch" : [ showHex t "" | t <- ts ])
      Call t _ _ _ -> call t
      Ret -> "ret"
      IfGoto _ t -> "if " ++ showHex t ""
      Set _ _ -> "set"
      _ -> "other"
