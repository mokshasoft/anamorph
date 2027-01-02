-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The A64 lifter against qemu's Cortex-A57 (ARMv8.0-A), one instruction
-- at a time.
--
-- An instruction runs under qemu-aarch64 (isa/aarch64/test/oracle_a64.c)
-- and through the lifted IR from the same registers, flags and memory; the
-- registers (sp and x30 too), every flag condition, the memory and where the
-- program goes on must agree. The instructions are of "A64Words", a table
-- made from the manual: this uses the plugin only through its 'Isa' value
-- ('isaDecode', 'isaSem'), so a mistake of the decoder's table does not hide
-- here. What is checked:
--
--  * the oracle itself, on instructions whose result the manual gives
--    ('known');
--  * that the comparison sees what it is for: a small lifter of a few
--    instructions, right, and with each of a list of errors put in
--    ('planted');
--  * each row of the table: every register number in every slot, constants
--    and operands at their edges ('sweep');
--  * random words of the rows ('propRandom');
--  * a word the CPU refuses, the decoder does not know ('propRefused');
--  * an instruction that is not lifted names all it reads ('propTodo').
--
-- Nothing is skipped in silence. A row of the integer instructions that is
-- not decoded or not lifted fails, unless it is in 'notLifted', with the
-- reason; the floating point ones are counted, once any of them is lifted.
-- The outcome says how many were compared.
--
-- Needs aarch64-gcc and qemu-aarch64 (the dev shell's), and a plugin with a
-- lifter. Without one of them its part is not run, and its name says so.
module CpuA64
  ( cpuA64Tests
  ) where

import           A64Planted (Plant(plIsa, plName, plWord), holes, plants, reference, referenceWords)
import           A64Words
  ( Aim(Base, Free, Near, Through)
  , Kind(Crc, Exclusive, Float, Int, System, Vector)
  , Row(rAim, rKind, rName, rOk)
  , field
  , fieldsOf
  , fixedOf
  , isReg
  , isVec
  , rows
  , setField
  )
import           Control.Monad (foldM, forM)
import           Data.Bits ((.&.), (.|.), complement, shiftL, shiftR, testBit, xor)
import           Data.Char (isDigit)
import           Data.List (intercalate, isPrefixOf, nub, sort)
import qualified Data.Map.Strict as M
import           Data.Maybe (isNothing, listToMaybe, mapMaybe)
import qualified Data.Set as S
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Instruction(insnUnits)
  , Isa(isaDecode, isaFormat, isaSem)
  , Semantics
  , isUnknown
  , semLift
  , semRegs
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
import qualified Disasm.IR.Typed as T
import           Disasm.IR.Typed.Access (isAccessReg)
import           Disasm.Registry (lookupIsa)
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
  , choose
  , conjoin
  , counterexample
  , elements
  , forAllShow
  , frequency
  , ioProperty
  , label
  , once
  , suchThat
  , testProperty
  , vectorOf
  )

cpuA64Tests :: IO TestTree
cpuA64Tests = do
  tools <- mapM findExecutable ["aarch64-gcc", "qemu-aarch64"]
  pure $ if any isNothing tools
    then testProperty "A64 lifter: NOT RUN (no aarch64-gcc or qemu-aarch64 on PATH)" (once True)
    else withResource buildOracle removeFile $ \getExe -> testGroup "A64 lifter" $
      [ testProperty "A64 lifter: the oracle gives what the manual says" (once (ioProperty (propKnown getExe)))
      , testProperty "A64 lifter: the comparison finds errors put in" (once (propPlanted getExe))
      , testProperty "A64 lifter: each instruction the test makes comes back from the CPU" (once (propBack getExe))
      , testProperty "A64 lifter: the table has the integer instructions" (once (length (filter ((== Int) . rKind) rows) >= 242)) ]
      ++ maybe [] (lifterTests getExe) (lookupIsa "AArch64" >>= plugOf)
      ++ [ testProperty "A64 lifter: NOT RUN (the plugin AArch64 has no lifter)" (once True) | isNothing (lookupIsa "AArch64" >>= plugOf) ]

lifterTests :: IO FilePath -> Plug -> [TestTree]
lifterTests getExe plug =
  [ testProperty "A64 lifter: the registers of the model are known here" (once (propNames plug))
  , testProperty "A64 lifter: each integer instruction matches the CPU" (once (propRows getExe plug (not . isFloating)))
  , batches $ testProperty "A64 lifter matches the CPU" (propRandom getExe plug [Int])
  , batches $ testProperty "A64 decoder: what the CPU refuses is no instruction" (propRefused getExe plug)
  , testProperty "A64 lifter: what is not lifted names all it reads" (once (propTodo getExe plug)) ]
  ++ (if any (lifts plug) (filter ((== Float) . rKind) rows)
        then [ testProperty "A64 lifter: each floating point instruction matches the CPU" (once (propRows getExe plug ((== Float) . rKind)))
             , batches $ testProperty "A64 lifter matches the CPU: floating point" (propRandom getExe plug [Float]) ]
        else [ testProperty "A64 lifter: floating point NOT RUN (none of it is lifted)" (once True) ])
  ++ (if any (lifts plug) (filter ((== Vector) . rKind) rows)
        then [ batches $ testProperty "A64 lifter matches the CPU: vectors" (propRandom getExe plug [Vector]) ]
        else [ testProperty "A64 lifter: vectors NOT RUN (none of them is lifted)" (once True) ])
  where
    -- a case is a batch of 300 instructions: a thirtieth of the count asked
    batches = adjustOption (\(QuickCheckTests n) -> QuickCheckTests (max 4 (n `div` 30)))

-- | Rows that need not be lifted, and why. Each has to be a Todo then, and
-- 'propTodo' sees to what it reads.
notLifted :: Row -> Maybe String
notLifted r = case rKind r of
  Exclusive -> Just "atomic, or ordered: as a plain load or store it would be wrong in silence"
  Crc       -> Just "optional in ARMv8.0"
  System    -> Just "registers of the system"
  Float     -> Just "counted"
  Vector    -> Just "counted"
  Int       -> Nothing

isFloating :: Row -> Bool
isFloating r = rKind r `elem` [Float, Vector]

buildOracle :: IO FilePath
buildOracle = do
  tmp <- getTemporaryDirectory
  (exe, h) <- openTempFile tmp "a64-oracle"
  hClose h
  callProcess "aarch64-gcc" ["-static", "-O1", "-o", exe, "isa/aarch64/test/oracle_a64.c"]
  pure exe

-- ---------------------------------------------------------------------------
-- The state, as oracle_a64.c has it

codeBase, insnAt, poolBase, dataBase, pageLen :: Integer
codeBase = 0x30000000
insnAt = codeBase + 0x800
poolBase = codeBase + 0x1000
dataBase = 0x20000000
pageLen = 0x1000

-- | The stack pointer and the flags among the registers; the half of a
-- vector register.
spIx, flagsIx :: Int
spIx = 31
flagsIx = 32

vecIx :: Integer -> Int -> Int
vecIx n half = 33 + 2 * fromInteger n + half

mix :: Word64 -> Int -> Integer
mix seed i =
  let z0 = seed * 0x9E3779B97F4A7C15 + fromIntegral i * 0xD1342543DE82EF95 + 0x632BE59BD9B4E019
      z1 = (z0 `xor` (z0 `shiftR` 30)) * 0xBF58476D1CE4E5B9
      z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94D049BB133111EB
  in toInteger (z2 `xor` (z2 `shiftR` 31))

data Case = Case
  { cRow  :: Row
  , cWord :: Word32
  , cSeed :: Word64
  , cSets :: M.Map Int Integer      -- ^ registers that are not made from the seed
  }

instance Show Case where
  show c = hex (cWord c) ++ " (" ++ rName (cRow c) ++ ")  seed " ++ hex (cSeed c) ++ "  " ++ sets (cSets c)

hex :: Integral a => a -> String
hex v = showHex (toInteger v) ""

sets :: M.Map Int Integer -> String
sets m = unwords [ regText i ++ "=" ++ hex v | (i, v) <- M.toList m ]

regText :: Int -> String
regText i
  | i < spIx = 'x' : show i
  | i == spIx = "sp"
  | i == flagsIx = "nzcv"
  | otherwise = "v" ++ show ((i - 33) `div` 2) ++ (if odd i then ".low" else ".high")

-- | A register before the instruction.
before :: Case -> Int -> Integer
before c i = case M.lookup i (cSets c) of
  Just v -> v
  Nothing | i == spIx -> v0 - v0 `mod` 16
          | i == flagsIx -> v0 .&. 0xF0000000
          | otherwise -> v0
  where v0 = mix (cSeed c) i

-- | A byte of memory before it: the data, the constants, the code.
byteAt :: Case -> Integer -> Maybe Integer
byteAt c a
  | within dataBase = Just (byte (mix (cSeed c) (1000 + fromInteger ((a - dataBase) `div` 8))) ((a - dataBase) `mod` 8))
  | within poolBase = Just (byte (mix 0x706f6f6c (fromInteger ((a - poolBase) `div` 8))) ((a - poolBase) `mod` 8))
  | within codeBase = Just (byte (if a - a `mod` 4 == insnAt then toInteger (cWord c) else 0xD4200000) (a `mod` 4))
  | otherwise = Nothing
  where within b = a >= b && a < b + pageLen

byte :: Integer -> Integer -> Integer
byte v k = (v `shiftR` (8 * fromInteger k)) .&. 0xFF

imageOf :: Case -> Image
imageOf c = Image { imgSpans = [(fromInteger codeBase, fromInteger pageLen)], imgRead = fmap fromInteger . byteAt c . toInteger }

-- ---------------------------------------------------------------------------
-- The plugin: what its registers' names mean

data Plug = Plug
  { pIsa    :: Isa
  , pSem    :: Semantics
  , pBits   :: M.Map String Int                  -- ^ each register of the model
  , pPlaces :: M.Map String Place                -- ^ those whose place in the state is known
  , pRows   :: M.Map String (String, [String])   -- ^ of a register with parts, or a part: the whole, its parts
  }

-- | Bits of a register of the state, or a condition of the flags.
data Place = Bits Int Int Int | Cond (Integer -> Bool)

plugOf :: Isa -> Maybe Plug
plugOf isa = do
  sem <- isaSem isa
  let rm = semRegs sem
      bits = M.map T.someBits (L.rmRegs rm)
      width n = M.findWithDefault 0 n bits
      own = M.fromList [ (n, p) | n <- M.keys bits, Just p <- [place (width n) n] ]
      rs = L.viewRows (L.rmViews rm)
      parts = M.fromList (concat
        [ zip ps [ Bits i (lo + o) (width p) | (p, o) <- zip ps (scanl (+) 0 (map width ps)) ] | (w, ps) <- rs, Just (Bits i lo _) <- [M.lookup w own] ])
  pure Plug { pIsa = isa, pSem = sem, pBits = bits, pPlaces = M.union parts own
            , pRows = M.fromList (concat [ [ (n, (w, ps)) | n <- w : ps ] | (w, ps) <- rs ]) }

-- | By the name alone. (The parts of a vector register take their place
-- from the model's rows.)
place :: Int -> String -> Maybe Place
place n name = case name of
  "sp" -> Just (Bits spIx 0 n)
  'c' : 'c' : '.' : c -> Cond <$> lookup c conditions
  'x' : k | Just i <- number k, i < 31 -> Just (Bits (fromInteger i) 0 n)
  'd' : k -> vector k
  's' : k -> vector k
  'v' : k -> vector k
  _ -> Nothing
  where
    vector k = case span isDigit k of
      (ds, how) | Just i <- number ds, i < 32 -> case how of
        _ | how `elem` ["", "d", "l", "s", "lo", "_lo", "_d0"], n <= 64 -> Just (Bits (vecIx i 0) 0 n)
          | how `elem` ["h", "hi", "_hi", "_d1"], n <= 64 -> Just (Bits (vecIx i 1) 0 n)
        _ -> Nothing
      _ -> Nothing
    number k = case reads k of { [(i, "")] | all isDigit k -> Just (i :: Integer); _ -> Nothing }

-- | ConditionHolds, of the flags N Z C V in bits 31 to 28; and the flags.
conditions :: [(String, Integer -> Bool)]
conditions =
  [ ("eq", z), ("ne", not . z), ("cs", c), ("cc", not . c), ("mi", n), ("pl", not . n), ("vs", v), ("vc", not . v)
  , ("hi", \f -> c f && not (z f)), ("ls", \f -> not (c f) || z f), ("ge", \f -> n f == v f), ("lt", \f -> n f /= v f)
  , ("gt", \f -> not (z f) && n f == v f), ("le", \f -> z f || n f /= v f), ("n", n), ("z", z), ("c", c), ("v", v) ]
  where
    n f = testBit f 31
    z f = testBit f 30
    c f = testBit f 29
    v f = testBit f 28

valueAt :: (Int -> Integer) -> Place -> Integer
valueAt st p = case p of
  Bits i lo n -> (st i `shiftR` lo) .&. (2 ^ n - 1)
  Cond f -> if f (st flagsIx) then 1 else 0

-- | Every general register, the stack pointer and enough of the flags are in
-- the model, and no flag of it is unknown here (it would not be compared).
propNames :: Plug -> Property
propNames plug = conjoin
  [ counterexample ("not in the model: " ++ unwords missing) (null missing)
  , counterexample ("flags this test does not know: " ++ unwords odd') (null odd')
  , counterexample "the flags of the model do not tell N, Z, C and V apart" (length (nub [ [ valueAt (const f) p | p <- conds ] | k <- [0 .. 15 :: Integer], let f = k * 2 ^ (28 :: Int) ]) >= 12) ]
  where
    missing = [ n | n <- "sp" : [ 'x' : show i | i <- [0 .. 30 :: Int] ], n `M.notMember` pPlaces plug || M.lookup n (pBits plug) /= Just 64 ]
    odd' = [ n | n <- M.keys (pBits plug), "cc." `isPrefixOf` n, n `M.notMember` pPlaces plug ]
    conds = [ p | p@(Cond _) <- M.elems (pPlaces plug) ]

-- ---------------------------------------------------------------------------
-- Comparing

data Verdict
  = Same
  | NaN                 -- ^ the same, but for a NaN, which has no value in the IR
  | Refused             -- ^ the CPU has no such instruction, nor the decoder
  | NotLifted String
  | Wrong String

-- | How the program goes on.
data Exit = Falls | To Integer | Returns | Calls Integer Bool   -- ^ and returns after that?

-- | What the oracle said: where it went on, the registers that changed, the
-- doublewords of the data that did.
type After = (Integer, M.Map Int Integer, M.Map Integer Integer)

after :: String -> Either String After
after out = case words out of
  "OK" : pc : rest -> Right ( hexI pc, M.fromList [ (read i, hexI (drop 1 v)) | t <- rest, take 1 t /= "m", let (i, v) = break (== '=') t ]
                            , M.fromList [ (read i, hexI (drop 1 v)) | 'm' : t <- rest, let (i, v) = break (== '=') t ] )
  _ -> Left out

hexI :: String -> Integer
hexI s = case readHex s of { [(v, "")] -> v; _ -> error ("the oracle said: " ++ s) }

data Lifted = Unread | Unlifted String | As [L.Stmt]

lifted :: Plug -> Case -> Lifted
lifted plug c = case isaDecode (pIsa plug) (imageOf c) (fromInteger insnAt) of
  Left _ -> Unread
  Right i
    | isUnknown i -> Unread
    | otherwise ->
        let ss = map lowerStmt (semLift (pSem plug) i)
        in case [ t | L.Todo t _ <- ss ] of { t : _ -> Unlifted t; [] -> As ss }

-- | Is some word of the row lifted?
lifts :: Plug -> Row -> Bool
lifts plug r = or [ True | k <- [0 .. 40], let w = spread k, rOk r w, As _ <- [lifted plug (Case r w 1 M.empty)] ]
  where
    (m, v) = fixedOf r
    spread k = v .|. (fromInteger (mix 7 k `mod` 2 ^ (32 :: Int)) .&. complement m)

judge :: Plug -> Case -> String -> Verdict
judge plug c out = case (after out, lifted plug c) of
  (Left "FAULT 4", Unread) | rKind (cRow c) == Vector -> Refused
  (Left "FAULT 4", _) | rKind (cRow c) == Vector -> Wrong "decoded, and the CPU refuses it"
  (Left e, _) -> Wrong ("this test's own error, the CPU said: " ++ take 200 e)
  (_, Unread) -> NotLifted "not decoded"
  (_, Unlifted _) -> NotLifted "not lifted"
  (_, As _) | fmap insnUnits insn /= Right 4 -> Wrong "its length is not 4"
  (Right cpu, As ss) -> case run st0 ss of
    Left why -> Wrong (why ++ "\n  ir: " ++ show ss)
    Right (st, ex) -> case differences cpu st ex of
      ([], nan) -> if nan then NaN else Same
      (ds, _) -> Wrong (intercalate "; " (take 8 ds) ++ "\n  text: " ++ text ++ "\n  ir: " ++ show ss)
  where
    insn = isaDecode (pIsa plug) (imageOf c) (fromInteger insnAt)
    text = either (const "?") (isaFormat (pIsa plug)) insn
    -- (a register whose place is not known has no value until it is given one)
    st0 = (initSt (\r -> maybe 0 (valueAt (before c)) (M.lookup r (pPlaces plug))) (maybe 0 id . byteAt c))
            { stUndef = S.fromList [ r | r <- M.keys (pBits plug), r `M.notMember` pPlaces plug ] }
    run st [] = Right (st, Falls)
    run st (s : more) = case s of
      L.IfGoto e t -> case evalE st e of
        Just 0 -> run st more
        Just _ -> Right (st, To (toInteger t))
        Nothing -> Left "a condition has no value"
      L.Goto t -> Right (st, To (toInteger t))
      L.Ret -> Right (st, Returns)
      L.Call t _ _ _ -> case (evalE st t, more) of
        (Just a, []) -> Right (st, Calls a False)
        (Just a, [L.Ret]) -> Right (st, Calls a True)
        (Nothing, _) -> Left "a call's target has no value"
        _ -> Left "statements after a call"
      L.Switch {} -> Left "a jump table, of one instruction"
      L.Set r e
        | r `M.notMember` pBits plug, not (isAccessReg r) -> Left ("the register " ++ r ++ " is not in the model")
        | Nothing <- evalE st e -> run (synced plug r st { stUndef = S.insert r (stUndef st) }) more
        | otherwise -> execStmt cfg st s >>= \(st', _) -> run (synced plug r st') more
      _ -> execStmt cfg st s >>= \(st', _) -> run st' more
    cfg = Cfg { cfgBits = \r -> maybe (accessBits r) id (M.lookup r (pBits plug)), cfgResults = [], cfgClobber = const [] }

    differences (pc, regs, mem) st ex = (exits ++ concatMap fst named ++ unseen ++ stores ++ strays, any snd named)
      where
        next = insnAt + 4
        now i = M.findWithDefault (before c i) i regs
        link = case ex of { Calls _ _ -> True; _ -> False }
        exits = case ex of
          Falls -> [ "goes on at " ++ hex pc ++ ", ir falls through" | pc /= next ]
          To a -> [ "goes on at " ++ hex pc ++ ", ir jumps to " ++ hex a | pc /= a ]
          Returns -> [ "goes on at " ++ hex pc ++ ", ir returns (to " ++ hex (before c 30) ++ ")" | pc /= before c 30 ]
          Calls a back -> [ "goes on at " ++ hex pc ++ ", ir calls " ++ hex a | pc /= a ]
                          ++ [ "a call (x30 is " ++ hex (now 30) ++ "), and ir returns after it" | back, now 30 /= before c 30 ]
                          ++ [ "a jump (x30 is as it was), and ir goes on after it" | not back, now 30 /= next ]
        named = [ (r, p) `against` evalE st (L.RegE r) | (r, p) <- M.toList (pPlaces plug), not (link && r == "x30") ]
        (r, p) `against` got
          | got == Just v = ([], False)
          | Nothing <- got, Bits i _ _ <- p, i > flagsIx, nan (now i) = ([], True)
          | otherwise = ([r ++ ": cpu " ++ hex v ++ ", ir " ++ maybe "no value" hex got], False)
          where v = valueAt now p
        -- what changed and no register of the model holds
        unseen = [ regText i ++ " changed to " ++ hex v ++ ", and the model has no name for it" | (i, v) <- M.toList regs, not (link && i == 30), not (held i) ]
        held i | i == flagsIx = or [ True | Cond _ <- M.elems (pPlaces plug) ]
               | otherwise = (before c i `xor` now i) .&. complement (M.findWithDefault 0 i holds) == 0
        stores = [ "byte " ++ hex a ++ ": cpu " ++ hex v ++ ", ir " ++ maybe "no value" hex got
                 | a <- nub ([ dataBase + 8 * k + j | k <- M.keys mem, j <- [0 .. 7] ] ++ [ a | a <- M.keys (stMem st), a >= dataBase, a < dataBase + pageLen ])
                 , let (k, j) = (a - dataBase) `divMod` 8
                       v = maybe (maybe 0 id (byteAt c a)) (`byte` j) (M.lookup k mem)
                       got = evalE st (L.MemE (L.Const a) 8)
                 , got /= Just v ]
        strays = take 1 [ "ir stores at " ++ hex a | a <- M.keys (stMem st), a < dataBase || a >= dataBase + pageLen ]
    holds = M.fromListWith (.|.) [ (i, (2 ^ n - 1) `shiftL` lo) | Bits i lo n <- M.elems (pPlaces plug) ]

-- | The width of a register 'Disasm.IR.Typed.Access' makes (@loaded32_1@).
accessBits :: String -> Int
accessBits r = case reads (dropWhile (not . isDigit) r) of { [(n, _)] -> n; _ -> 64 }

-- | A half of a vector register that is a NaN, or has one in it.
nan :: Integer -> Bool
nan v = (v `shiftR` 52) .&. 0x7FF == 0x7FF && v .&. 0xFFFFFFFFFFFFF /= 0 || single (v .&. 0xFFFFFFFF) || single (v `shiftR` 32)
  where single s = (s `shiftR` 23) .&. 0xFF == 0xFF && s .&. 0x7FFFFF /= 0

-- | A register written: its whole, or its parts, have the same bits. One
-- with no value leaves those without.
synced :: Plug -> String -> St -> St
synced plug r st = case M.lookup r (pRows plug) of
  Nothing -> st
  Just (w, ps)
    | r == w -> foldl (\acc (p, lo) -> give p ((\v -> (v `shiftR` lo) .&. (2 ^ width p - 1)) <$> value w) acc) st (places ps)
    | otherwise -> give w (sum <$> mapM (\(p, lo) -> (`shiftL` lo) <$> value p) (places ps)) st
  where
    width p = M.findWithDefault 0 p (pBits plug)
    places ps = zip ps (scanl (+) 0 (map width ps))
    value n = evalE st (L.RegE n)
    give n v acc = case v of
      Just x -> acc { stRegs = M.insert n x (stRegs acc), stUndef = S.delete n (stUndef acc) }
      Nothing -> acc { stUndef = S.insert n (stUndef acc) }

-- ---------------------------------------------------------------------------
-- Running

runOracle :: FilePath -> [Case] -> IO [String]
runOracle exe cs = oracle exe [ unwords (hex (cWord c) : hex (cSeed c) : [ show i ++ "=" ++ hex v | (i, v) <- M.toList (cSets c) ]) | c <- cs ]

-- | An oracle that ends early is an error, not cases to skip.
oracle :: FilePath -> [String] -> IO [String]
oracle exe ls = do
  (code, out, err) <- readProcessWithExitCode "qemu-aarch64" ["-cpu", "cortex-a57", exe] (unlines ls)
  let got = lines out
  if code == ExitSuccess && length got == length ls then pure got
    else ioError (userError ("the oracle ended after " ++ show (length got) ++ " of " ++ show (length ls) ++ ": " ++ show code ++ " " ++ take 300 err
                             ++ "\n  at " ++ concat (take 1 (drop (length got) ls))))

-- | How each row fared.
data Tally = Tally { tSame, tNaN, tRefused :: !Int, tNot :: !(M.Map String Int), tWrong :: [String] }

judged :: FilePath -> Plug -> [Case] -> IO (M.Map String (Row, Tally))
judged exe plug cs = foldM chunk M.empty (chunksOf 1000 cs)
  where
    chunk acc some = do
      outs <- runOracle exe some
      let acc' = foldl (\m (c, out) -> M.insertWith join' (rName (cRow c)) (cRow c, tally c (judge plug c out)) m) acc (zip some outs)
      -- (evaluated here, or all the output is kept)
      sum [ tSame t + length (concat (take 2 (tWrong t))) | (_, t) <- M.elems acc' ] `seq` pure acc'
    join' (r, new) (_, old) = (r, Tally (tSame old + tSame new) (tNaN old + tNaN new) (tRefused old + tRefused new)
                                        (M.unionWith (+) (tNot old) (tNot new)) (tWrong old ++ tWrong new))
    none = Tally 0 0 0 M.empty []
    tally c v = case v of
      Same -> none { tSame = 1 }
      NaN -> none { tNaN = 1 }
      Refused -> none { tRefused = 1 }
      NotLifted why -> none { tNot = M.singleton why 1 }
      Wrong why -> none { tWrong = [show c ++ "\n  " ++ why] }

chunksOf :: Int -> [a] -> [[a]]
chunksOf n xs = case splitAt n xs of { ([], _) -> []; (a, b) -> a : chunksOf n b }

compared :: Tally -> Int
compared t = tSame t + tNaN t

-- | No error; no row left out that is not excused; and enough compared:
-- of each row that is lifted at least @each@, of all together @total@.
verdict :: Int -> Int -> M.Map String (Row, Tally) -> Property
verdict each total m = label summary (counterexample (summary ++ "\n" ++ unlines (take 40 bad)) (null bad))
  where (summary, bad) = report each total m

report :: Int -> Int -> M.Map String (Row, Tally) -> (String, [String])
report each total m = (summary, wrong ++ left ++ few ++ [ "too few were compared" | sumOf compared < total ])
  where
    ts = M.toList m
    sumOf f = sum [ f t | (_, (_, t)) <- ts ]
    notIn t = sum (M.elems (tNot t))
    summary = show (sumOf compared) ++ " compared of " ++ show (length [ () | (_, (_, t)) <- ts, compared t > 0 ]) ++ " instructions (at least " ++ show total ++ " asked), "
              ++ show (sumOf tNaN) ++ " of them with a NaN; " ++ show (sumOf notIn) ++ " not decoded or lifted of "
              ++ show (length [ () | (_, (_, t)) <- ts, notIn t > 0 ]) ++ ", " ++ show (sumOf tRefused) ++ " refused by the CPU too, "
              ++ show (sumOf (length . tWrong)) ++ " wrong"
    wrong = [ n ++ ": " ++ show (length (tWrong t)) ++ " wrong of " ++ show (length (tWrong t) + compared t) ++ "\n  " ++ w | (n, (_, t)) <- ts, w <- take 1 (tWrong t) ]
    left = [ n ++ ": " ++ intercalate ", " [ show k ++ " " ++ why | (why, k) <- M.toList (tNot t) ] | (n, (r, t)) <- ts, notIn t > 0, isNothing (notLifted r) ]
    few = [ n ++ ": only " ++ show (compared t) ++ " compared" | (n, (r, t)) <- ts, compared t < each, null (tWrong t), isNothing (notLifted r) ]

-- ---------------------------------------------------------------------------
-- Each row

propRows :: IO FilePath -> Plug -> (Row -> Bool) -> Property
propRows getExe plug which = forAllShow (concat <$> mapM sweep some) (const "each row, swept") $ \cs -> ioProperty $ do
  exe <- getExe
  m <- judged exe plug cs
  let missing = [ rName r | r <- some, rName r `M.notMember` m ]
  pure (conjoin [ counterexample ("no case made of: " ++ unwords missing) (null missing)
                , verdict 30 (30 * length (filter (lifts plug) some)) m ])
  where some = filter which rows

-- | What the test makes is an instruction of the CPU, its address is in the
-- data and its jump leads where the oracle sees it. Without that, a case is
-- an error above, never one skipped; here all rows, lifted or not.
propBack :: IO FilePath -> Property
propBack getExe = forAllShow (concat <$> mapM some rows) (const "each row") $ \cs -> ioProperty $ do
  exe <- getExe
  m <- maybe (pure M.empty) (\plug -> judged exe plug cs) (plugOf holes)
  pure (conjoin ([ counterexample (unlines (take 5 (tWrong t))) (null (tWrong t)) | (r, t) <- M.elems m, rKind r /= Vector ]
                 ++ [ counterexample (rName r ++ ": too few") (maybe 0 (sum . M.elems . tNot . snd) (M.lookup (rName r) m) >= (if rKind r == Vector then 1 else 12)) | r <- rows ]))
  where some r = mapMaybe id <$> vectorOf (if rKind r == Vector then 200 else 12) (wordWith [] r >>= maybe (pure Nothing) (\w -> Just <$> genState r w []))

-- | The cases of a row: each register number in each slot, all slots one
-- register, each constant at its ends, operands at their edges.
sweep :: Row -> Gen [Case]
sweep r = do
  slots <- sequence [ state =<< wordWith [(f, n)] r | f@(c, _, _) <- fieldsOf r, isReg c || isVec c, n <- [0 .. 31] ]
  equal <- sequence [ state =<< wordWith [ (f, n) | f@(c, _, _) <- fieldsOf r, isReg c || isVec c ] r | n <- [0, 7, 30, 31] ]
  ends <- sequence [ state =<< wordWith [(f, v)] r | f@(c, _, len) <- fieldsOf r, not (isReg c || isVec c)
                                                   , v <- if len <= 4 then [0 .. 2 ^ len - 1] else [0, 1, 2 ^ (len - 1) - 1, 2 ^ (len - 1), 2 ^ len - 1] ]
  more <- vectorOf 30 (state =<< wordWith [] r)
  edges <- if null (sources r) then pure [] else forM pairs $ \(a, b) -> do
    mw <- wordWith (zip (sources r) [1, 2, 3]) r
    maybe (pure Nothing) (\w -> Just <$> genState r w (zip [1, 2] [a, b])) mw
  pure (mapMaybe id (slots ++ equal ++ ends ++ more ++ edges))
  where
    state = maybe (pure Nothing) (\w -> Just <$> genState r w [])
    -- (two operands and no address: every edge with every other; else a few)
    pairs = case rAim r of
      Free | length (sources r) >= 2 -> [ (a, b) | a <- edgesOf r, b <- edgesOf r ]
           | otherwise -> [ (a, a) | a <- edgesOf r ]
      _ -> []

-- | The fields of the registers an operation reads.
sources :: Row -> [(Char, Int, Int)]
sources r = [ f | c <- "nNmatGHJ", f@(c', _, _) <- fieldsOf r, c' == c ]

edgesOf :: Row -> [Integer]
edgesOf r
  | not (isFloating r) = take 16 edges
  | otherwise = case reverse (rName r) of
      'd' : ' ' : _ -> take 16 floatEdges
      's' : ' ' : _ -> drop 16 floatEdges
      _ -> floatEdges

edges, floatEdges :: [Integer]
edges =
  [ 0, 1, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF, 0x80000000, 0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF80000000
  , 31, 32, 33, 63, 64, 65, 0x100000000, 0x8000000000000001, 0x80000001, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0xFFFFFFFFFFFFFFC0
  , 0xFFFFFFFFFFFFFFFE, 0x80000000FFFFFFFF ]
-- as doubles, and as singles in the low half
floatEdges =
  [ 0, 0x8000000000000000, 0x3FF0000000000000, 0xBFF8000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 1
  , 0x7FEFFFFFFFFFFFFF, 0x41DFFFFFFFC00000, 0x41E0000000000000, 0xC1E0000000200000, 0x41F0000000000000, 0x43E0000000000000, 0xC3E0000000000000, 0x43F0000000000000
  , 0x80000000, 0x3F800000, 0xBFC00000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F7FFFFF, 0x4F000000, 0xCF000000, 0x4F800000, 0x5F000000, 0x5F800000, 0x3F000000 ]

-- ---------------------------------------------------------------------------
-- Random words and states

-- | A word of the row with these fields given, if there is one.
wordWith :: [((Char, Int, Int), Integer)] -> Row -> Gen (Maybe Word32)
wordWith given r = try (300 :: Int)
  where
    try 0 = pure Nothing
    try n = go >>= \w -> if rOk r w then pure (Just w) else try (n - 1)
    go = do
      w <- foldM (\acc f@(_, lo, _) -> if lo `elem` [ l | ((_, l, _), _) <- given ] then pure acc else (\v -> setField f v acc) <$> value acc f) (snd (fixedOf r)) (fieldsOf r)
      pure (foldl (\acc (f, v) -> setField f v acc) w given)
    value acc (c, _, len)
      | isReg c || isVec c = frequency [(7, choose (0, 30)), (1, pure 31), (2, elements (5 : [ field r c' acc | (c', _, _) <- fieldsOf r, isVec c' == isVec c, isReg c' == isReg c ]))]
      | otherwise = frequency [(5, choose (0, 2 ^ len - 1)), (1, elements [0, 2 ^ len - 1, 2 ^ (len - 1)]), (1, choose (0, min 8 (2 ^ len - 1)))]

-- | A state the instruction comes back from: operands at edges and between,
-- its address in the data area. Some operands may be given, by number.
genState :: Row -> Word32 -> [(Int, Integer)] -> Gen Case
genState r w0 given = do
  seed <- fromInteger <$> choose (1, 2 ^ (32 :: Int))
  let gens = nub [ n | (c, _, _) <- fieldsOf r, isReg c, let n = field r c w0, n /= 31 ]
      vecs = nub [ n | (c, _, _) <- fieldsOf r, isVec c, let n = field r c w0 ]
  xs <- mapM (\n -> (,) (fromInteger n) <$> genValue) gens
  vs <- concat <$> mapM (\n -> do { lo <- genFloat; hi <- genValue; pure [(vecIx n 0, lo), (vecIx n 1, hi)] }) vecs
  let asked = [ (if any (isReg . (\(c, _, _) -> c)) (take 1 (sources r)) then n else vecIx (toInteger n) 0, v) | (n, v) <- given ]
      st = M.union (M.fromList asked) (M.fromList (xs ++ vs))
  -- (a multiple of 16; off it only where that is allowed)
  line <- (\k -> dataBase + 0x100 + 16 * k) <$> choose (0, 0xC0)
  askew <- if rKind r == Exclusive then pure 0 else frequency [(2, pure 0), (1, choose (0, 15))]
  near <- choose (0, 1020)
  to <- (\k -> codeBase + 4 * k) <$> choose (0, 1023) `suchThat` (/= 0x200)
  pure $ case rAim r of
    Free -> Case r w0 seed st
    Near -> case [ f | f@('i', _, _) <- fieldsOf r ] of
      f : _ -> Case r (setField f ((poolBase - insnAt) `div` 4 + near) w0) seed st
      [] -> Case r w0 seed st
    Through -> let n = fromInteger (field r 'n' w0) in Case r w0 seed (if n == 31 then st else M.insert n to st)
    Base off ->
      let n = fromInteger (field r 'N' w0) :: Int
          m = fromInteger (field r 'm' w0) :: Int
          at = line + askew
          less o = let b = (line + askew - o) `mod` 2 ^ (64 :: Int) in if n == spIx then b - b `mod` 16 else b
          base = case off w0 of
            (o, Nothing) -> less o
            (_, Just ext) | m == 31 -> less 0
                          | m == n -> at `div` (1 + ext 1)
                          | otherwise -> less (ext (M.findWithDefault 0 m st))
      in Case r w0 seed (M.insert n base st)

genValue, genFloat :: Gen Integer
genValue = frequency [(4, elements edges), (2, choose (0, 2 ^ (64 :: Int) - 1)), (1, choose (0, 100)), (1, (2 ^ (64 :: Int) -) <$> choose (1, 100)), (1, choose (0, 2 ^ (32 :: Int) - 1))]
genFloat = frequency
  [ (3, elements floatEdges), (1, choose (0, 2 ^ (64 :: Int) - 1))
  -- numbers near 1, whose sums and products round
  , (3, (+ 0x3FE0000000000000) <$> choose (0, 2 ^ (54 :: Int))), (3, (\a b -> a * 2 ^ (32 :: Int) + b) <$> choose (0, 2 ^ (32 :: Int) - 1) <*> ((+ 0x3F000000) <$> choose (0, 2 ^ (25 :: Int)))) ]

propRandom :: IO FilePath -> Plug -> [Kind] -> Property
propRandom getExe plug kinds = forAllShow (vectorOf 300 one) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  m <- judged exe plug cs
  let least = if kinds == [Int] then 300 else 1
  pure (verdict 0 least (M.filter (\(r, _) -> rKind r `elem` kinds) m))
  where
    some = [ r | r <- rows, rKind r `elem` kinds ]
    one = do
      r <- elements some
      mw <- wordWith [] r
      maybe one (\w -> genState r w []) mw

-- ---------------------------------------------------------------------------
-- What is no instruction

-- | Words near the rows with fields no instruction has, and any words: where
-- the CPU says SIGILL, the decoder says it knows none.
propRefused :: IO FilePath -> Plug -> Property
propRefused getExe plug = forAllShow (vectorOf 300 genNear) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  (n, bad) <- refusedAndRead exe plug cs
  pure $ label (if n >= 60 then "60 and more refused in each batch" else "FEW refused") $
    counterexample (show n ++ " refused by the CPU; decoded all the same:\n" ++ unlines (take 20 bad)) (null bad && n >= 60)

-- | How many the CPU refuses, and those of them that are decoded.
refusedAndRead :: FilePath -> Plug -> [Case] -> IO (Int, [String])
refusedAndRead exe plug cs = do
  outs <- runOracle exe cs
  let refused = [ c | (c, "FAULT 4") <- zip cs outs ]
      bad = [ hex (cWord c) ++ " (near " ++ rName (cRow c) ++ "): " ++ either (const "?") (isaFormat (pIsa plug)) (isaDecode (pIsa plug) (imageOf c) (fromInteger insnAt))
              | c <- refused, known c ]
  pure (length refused, bad)
  where known c = case lifted plug c of { Unread -> False; _ -> True }

genNear :: Gen Case
genNear = do
  r <- elements [ r | r <- rows, not (isFloating r) ]
  bits <- fromInteger <$> choose (0, 2 ^ (32 :: Int) - 1)
  anywhere <- choose (False, True)
  k <- choose (0, 31)
  let (m, v) = fixedOf r
      near = v .|. (bits .&. complement m)
      w | anywhere = bits
        | rOk r near = near `xor` (1 `shiftL` k)     -- one bit away from an instruction
        | otherwise = near
  if runs w then pure (Case r w (fromIntegral bits) M.empty) else genNear
  where
    -- not: what calls the system, stops or waits, what is refused only to a
    -- program (the system's own: 0xD5.., ERET, DRPS), UDF, a jump to itself
    runs w = w `shiftR` 24 `notElem` [0xD4, 0xD5] && w .&. 0xFFDFFFFF /= 0xD69F03E0 && w > 0xFFFF && not (toItself w)
    toItself w = or [ and [ field r 'i' w == 0 | ('i', _, _) <- fieldsOf r ] | r <- rows, take 1 (rName r) `elem` ["b", "c", "t"], let (m, v) = fixedOf r, w .&. m == v
                    , any (\(c, _, l) -> c == 'i' && l >= 14) (fieldsOf r) ]

-- ---------------------------------------------------------------------------
-- What a Todo reads

-- | An instruction that is not lifted says which registers it reads, and the
-- passes take every other for dead. So: with all the others changed, it does
-- the same.
propTodo :: IO FilePath -> Plug -> Property
propTodo getExe plug = forAllShow (concat <$> mapM some rows) (const "each row") $ \cs -> ioProperty $ do
  exe <- getExe
  (n, bad) <- unnamed exe plug cs
  pure $ label (show n ++ " not lifted and looked at, of " ++ show (length cs)) $ counterexample (unlines (take 20 bad)) (null bad)
  where some r = mapMaybe id <$> vectorOf 12 (wordWith [] r >>= maybe (pure Nothing) (\w -> Just <$> genState r w []))

-- | Of the cases that are a Todo with names: how many, and those that read
-- something else.
unnamed :: FilePath -> Plug -> [Case] -> IO (Int, [String])
unnamed exe plug cs = do
  let todos = [ (c, rs, other rs c) | c <- cs, Just rs <- [readsOf c] ]
  one <- concat <$> mapM (runOracle exe) (chunksOf 1000 [ c | (c, _, _) <- todos ])
  two <- concat <$> mapM (runOracle exe) (chunksOf 1000 [ c | (_, _, c) <- todos ])
  pure (length todos, [ show c ++ "\n  names " ++ unwords rs ++ "; with other registers changed: " ++ intercalate ", " (take 4 ds)
                      | ((c, rs, c'), a, b) <- zip3 todos one two, let ds = between c c' (after a) (after b), not (null ds) ])
  where
    readsOf c = case isaDecode (pIsa plug) (imageOf c) (fromInteger insnAt) of
      Right i | not (isUnknown i) -> listToMaybe [ rs | T.Todo _ (T.ReadsRegs regs) <- semLift (pSem plug) i, let rs = map T.someName regs ]
      _ -> Nothing
    -- the same case with everything else from another seed (the data too is
    -- made from the seed: it stays, so the registers are given one by one)
    other rs c =
      let keep = S.fromList (concat [ case p of { Bits i _ _ -> [i]; Cond _ -> [flagsIx] } | n <- rs, Just p <- [M.lookup n (pPlaces plug)] ])
          new i | i `S.member` keep = before c i
                | i == spIx = 16 * (mix (cSeed c + 1) i `div` 16)
                | i == flagsIx = before c i `xor` 0xF0000000
                | otherwise = mix (cSeed c + 1) i
      in c { cSets = M.fromList [ (i, new i) | i <- [0 .. 96] ] }
    between c c' (Right (pc, regs, mem)) (Right (pc', regs', mem')) =
      [ "it goes on at " ++ hex pc ++ " and " ++ hex pc' | pc /= pc' ] ++ [ "the data differs" | mem /= mem' ] ++
      [ regText i ++ " is " ++ hex v ++ " and " ++ hex v' | i <- nub (M.keys regs ++ M.keys regs')
                                                          , let v = M.findWithDefault (before c i) i regs; v' = M.findWithDefault (before c' i) i regs', v /= v' ]
    between _ _ (Left a) (Left b) | a == b = []
    between _ _ a b = ["one faults: " ++ either id (const "") a ++ either id (const "") b]

-- ---------------------------------------------------------------------------
-- The comparison itself

-- | The small lifter agrees with the CPU, and with an error put in it does
-- not: each error is seen in the cases of its instruction.
propPlanted :: IO FilePath -> Property
propPlanted getExe = forAllShow (mapM (\w -> (,) w <$> casesOf w) referenceWords) (const "the reference") $ \cases -> forAllShow (vectorOf 300 genNear) (const "words") $ \near -> ioProperty $ do
  exe <- getExe
  outs <- mapM (\(w, cs) -> (,) w . zip cs <$> runOracle exe cs) cases
  let right = [ show c ++ "\n  " ++ why | Just plug <- [plugOf reference], (_, os) <- outs, (c, out) <- os, Wrong why <- [judge plug c out] ]
      same = length [ () | Just plug <- [plugOf reference], (_, os) <- outs, (c, out) <- os, Same <- [judge plug c out] ]
      found p = or [ True | Just plug <- [plugOf (plIsa p)], (w, os) <- outs, w == plWord p, (c, out) <- os, Wrong _ <- [judge plug c out] ]
  let tallied n why = M.fromList [ (rName r, (r, Tally n 0 0 why [])) | r <- take 1 rows ]
      passes each total m = null (snd (report each total m))
      casesFor word = concat [ cs | (w, cs) <- cases, w == word ]
      misses isa = case plugOf isa of { Just plug -> unnamed exe plug (casesFor todoWord); Nothing -> pure (0, []) }
  todos <- mapM (\p -> (,) (plName p) . snd <$> misses (plIsa p)) (filter isTodo plants)
  (asked, fair) <- misses reference
  refused <- maybe (pure (0, [])) (\plug -> refusedAndRead exe plug near) (plugOf holes)
  pure $ conjoin $
    [ maybe (counterexample "the reference has no lifter" False) propNames (plugOf reference)
    , counterexample ("the reference is wrong: " ++ unlines (take 5 right)) (null right)
    , counterexample ("only " ++ show same ++ " compared") (same >= 60 * (length referenceWords - 1))
    , counterexample "a full row does not pass" (passes 30 30 (tallied 30 M.empty))
    , counterexample "a row that was not decoded passes" (not (passes 0 0 (tallied 30 (M.singleton "not decoded" 1))))
    , counterexample "a decoder that knows every word passes" (length (snd refused) >= 60 && length (snd refused) == fst refused)
    , counterexample "a run that compared nothing passes" (not (passes 0 1 M.empty))
    , counterexample "a row compared too seldom passes" (not (passes 30 0 (tallied 29 M.empty)))
    , counterexample ("a Todo that names all it reads does not pass: " ++ unlines (take 2 fair)) (asked >= 60 && null fair) ] ++
    [ counterexample ("not found: " ++ plName p) (found p) | p <- plants, not (isTodo p) ] ++
    [ counterexample ("not found: " ++ n) (not (null bad)) | (n, bad) <- todos ]
  where
    todoWord = 0x9b020c20
    isTodo p = plWord p == todoWord
    casesOf w = case rowOf w of
      Nothing -> pure []
      Just r -> (++) <$> vectorOf 60 (genState r w []) <*> sequence [ genState r w (zip [1, 2] [a, b]) | Free <- [rAim r], a <- take 9 edges, b <- take 9 edges ]
    rowOf w = listToMaybe [ r | r <- rows, let (m, v) = fixedOf r, w .&. m == v, rOk r w ]

-- ---------------------------------------------------------------------------
-- The oracle itself

-- | An instruction whose result the manual gives: what is set before, and
-- all that changes. (@m32@ is the doubleword at 0x20000100.)
data Known = Known String Word32 [(Reg, Integer)] Integer [(Reg, Integer)]

data Reg = X Int | Sp | Nzcv | V Int | Vh Int | M Int

next' :: Integer
next' = insnAt + 4

known' :: [Known]
known' =
  [ Known "add w0, w1, w2: wraps, and clears the upper half" 0x0b020020 [(X 0, ones), (X 1, ones), (X 2, 2)] next' [(X 0, 1)]
  , Known "adds x0, x1, x2: overflow" 0xab020020 [(X 1, max64), (X 2, 1), (Nzcv, 0)] next' [(X 0, min64), (Nzcv, 0x90000000)]
  , Known "adds x0, x1, x2: carry and zero" 0xab020020 [(X 1, ones), (X 2, 1), (Nzcv, 0)] next' [(X 0, 0), (Nzcv, 0x60000000)]
  , Known "subs x0, x1, x2: a borrow is no carry" 0xeb020020 [(X 1, 0), (X 2, 1), (Nzcv, 0)] next' [(X 0, ones), (Nzcv, 0x80000000)]
  , Known "subs w0, w1, w2: overflow of 32 bits" 0x6b020020 [(X 1, 0x180000000), (X 2, 1), (Nzcv, 0)] next' [(X 0, 0x7fffffff), (Nzcv, 0x30000000)]
  , Known "cmp x1, x2: equal" 0xeb02003f [(X 1, 5), (X 2, 5), (Nzcv, 0)] next' [(Nzcv, 0x60000000)]
  , Known "ands w3, w1, #0x80000000: C and V cleared" 0x72010023 [(X 1, 0xffffffff80000001), (Nzcv, 0x30000000)] next' [(X 3, 0x80000000), (Nzcv, 0x80000000)]
  , Known "adcs w0, w1, w2: the carry in makes the carry out" 0x3a020020 [(X 1, 0xffffffff), (X 2, 0), (Nzcv, 0x20000000)] next' [(X 0, 0), (Nzcv, 0x60000000)]
  , Known "sbcs x0, x1, x2: no carry is a borrow" 0xfa020020 [(X 1, 0), (X 2, 0), (Nzcv, 0)] next' [(X 0, ones), (Nzcv, 0x80000000)]
  , Known "add x0, x1, w2, sxtb #2" 0x8b228820 [(X 1, 0x100), (X 2, 0x1234567880)] next' [(X 0, neg 0x100)]
  , Known "add sp, x1, #16" 0x9100403f [(X 1, 0x20000100)] next' [(Sp, 0x20000110)]
  , Known "sub x0, sp, #1, lsl #12" 0xd14007e0 [(Sp, 0x20001000)] next' [(X 0, 0x20000000)]
  , Known "sdiv w0, w1, w2: the least by -1" 0x1ac20c20 [(X 1, 0x80000000), (X 2, 0xffffffff)] next' [(X 0, 0x80000000)]
  , Known "sdiv x0, x1, x2: by 0" 0x9ac20c20 [(X 1, 7), (X 2, 0)] next' [(X 0, 0)]
  , Known "sdiv x0, x1, x2: towards 0" 0x9ac20c20 [(X 1, neg 7), (X 2, 2)] next' [(X 0, neg 3)]
  , Known "udiv x0, x1, x2: by 0" 0x9ac20820 [(X 1, ones), (X 2, 0)] next' [(X 0, 0)]
  , Known "udiv x0, x1, x2" 0x9ac20820 [(X 1, ones), (X 2, 2)] next' [(X 0, max64)]
  , Known "lsl w0, w1, w2: by 33 is by 1" 0x1ac22020 [(X 1, 1), (X 2, 33)] next' [(X 0, 2)]
  , Known "lsl w0, w1, w2: by 32 is by 0" 0x1ac22020 [(X 1, 1), (X 2, 32)] next' [(X 0, 1)]
  , Known "asr x0, x1, x2: by 127 is by 63" 0x9ac22820 [(X 1, min64), (X 2, 127)] next' [(X 0, ones)]
  , Known "ror w0, w1, w2" 0x1ac22c20 [(X 1, 1), (X 2, 1)] next' [(X 0, 0x80000000)]
  , Known "rev16 x0, x1" 0xdac00420 [(X 1, 0x0102030405060708)] next' [(X 0, 0x0201040306050807)]
  , Known "rev32 x0, x1" 0xdac00820 [(X 1, 0x0102030405060708)] next' [(X 0, 0x0403020108070605)]
  , Known "rbit w0, w1" 0x5ac00020 [(X 1, 1)] next' [(X 0, 0x80000000)]
  , Known "clz w0, w1: of 0" 0x5ac01020 [(X 1, 0xf00000000)] next' [(X 0, 32)]
  , Known "cls x0, x1: of 0" 0xdac01420 [(X 1, 0)] next' [(X 0, 63)]
  , Known "ubfx w0, w1, #4, #8" 0x53042c20 [(X 1, 0xabcdef12)] next' [(X 0, 0xf1)]
  , Known "sbfiz x0, x1, #8, #4" 0x93780c20 [(X 1, 0xf8)] next' [(X 0, neg 0x800)]
  , Known "bfxil x0, x1, #4, #8" 0xb3442c20 [(X 0, ones), (X 1, 0x120)] next' [(X 0, 0xffffffffffffff12)]
  , Known "extr w0, w1, w2, #8" 0x13822020 [(X 1, 0x11223344), (X 2, 0x55667788)] next' [(X 0, 0x44556677)]
  , Known "movn w0, #1" 0x12800020 [(X 0, 0)] next' [(X 0, 0xfffffffe)]
  , Known "movk x0, #0x1234, lsl #32" 0xf2c24680 [(X 0, ones)] next' [(X 0, 0xffff1234ffffffff)]
  , Known "eon w0, w1, w2, ror #4" 0x4ae21020 [(X 1, 0), (X 2, 1)] next' [(X 0, 0xefffffff)]
  , Known "csinc w0, w1, w2, eq: not" 0x1a820420 [(X 1, 5), (X 2, 0xffffffff), (Nzcv, 0)] next' [(X 0, 0)]
  , Known "csinc w0, w1, w2, eq" 0x1a820420 [(X 1, 5), (X 2, 0xffffffff), (Nzcv, 0x40000000)] next' [(X 0, 5)]
  , Known "csneg x0, x1, x2, lt: not" 0xda82b420 [(X 1, 5), (X 2, 1), (Nzcv, 0x90000000)] next' [(X 0, ones)]
  , Known "ccmp x1, x2, #5, ne: not" 0xfa421025 [(X 1, 3), (X 2, 3), (Nzcv, 0x40000000)] next' [(Nzcv, 0x50000000)]
  , Known "ccmp x1, x2, #5, ne" 0xfa421025 [(X 1, 3), (X 2, 3), (Nzcv, 0)] next' [(Nzcv, 0x60000000)]
  , Known "ccmn w1, #1, #0, al" 0x3a41e820 [(X 1, 0xffffffff), (Nzcv, 0)] next' [(Nzcv, 0x60000000)]
  , Known "smulh x0, x1, x2" 0x9b427c20 [(X 1, ones), (X 2, 1)] next' [(X 0, ones)]
  , Known "umsubl x0, w1, w2, x3" 0x9ba28c20 [(X 1, 0xffffffff), (X 2, 0xffffffff), (X 3, 0)] next' [(X 0, 0x1ffffffff)]
  , Known "smull x0, w1, w2" 0x9b227c20 [(X 1, 0x80000000), (X 2, 0x80000000)] next' [(X 0, 0x4000000000000000)]
  , Known "ldp x0, x1, [x0]: the base is loaded" 0xa9400400 [(X 0, 0x20000100), (M 32, 0x11), (M 33, 0x22)] next' [(X 0, 0x11), (X 1, 0x22)]
  , Known "ldr x1, [x0], #-8" 0xf85f8401 [(X 0, 0x20000100), (M 32, 0x77)] next' [(X 0, 0x200000f8), (X 1, 0x77)]
  , Known "str w1, [x0, #4]!" 0xb8004c01 [(X 0, 0x20000100), (X 1, 0xaaaaaaaa11223344), (M 32, 0)] next' [(X 0, 0x20000104), (M 32, 0x1122334400000000)]
  , Known "ldrsb w0, [x1]: clears the upper half" 0x39c00020 [(X 1, 0x20000100), (M 32, 0x80)] next' [(X 0, 0xffffff80)]
  , Known "ldrsw x0, [x1]" 0xb9800020 [(X 1, 0x20000100), (M 32, 0x80000000)] next' [(X 0, 0xffffffff80000000)]
  , Known "strb w1, [sp, #1]" 0x390007e1 [(Sp, 0x20000100), (X 1, 0x1ff), (M 32, 0)] next' [(M 32, 0xff00)]
  , Known "ldr x0, [x1, w2, sxtw #3]" 0xf862d820 [(X 1, 0x20000108), (X 2, 0xffffffff), (M 32, 0x99)] next' [(X 0, 0x99)]
  , Known "stp w1, wzr, [x0, #-8]!" 0x29bf7c01 [(X 0, 0x20000108), (X 1, 5), (M 32, ones)] next' [(X 0, 0x20000100), (M 32, 5)]
  , Known "ldpsw x0, x1, [x2], #8" 0x68c10440 [(X 2, 0x20000100), (M 32, 0x1ffffffff)] next' [(X 0, ones), (X 1, 1), (X 2, 0x20000108)]
  , Known "ldr x0, literal" 0x58004000 [] next' [(X 0, mix 0x706f6f6c 0)]
  , Known "adr x0, .+0x401" 0x30002000 [] next' [(X 0, 0x30000c01)]
  , Known "adrp x0, .+0x1000" 0xb0000000 [] next' [(X 0, 0x30001000)]
  , Known "b.ne: not" 0x54000201 [(Nzcv, 0x40000000)] next' []
  , Known "b.ne" 0x54000201 [(Nzcv, 0)] (insnAt + 0x40) []
  , Known "tbnz x0, #63" 0xb7f80200 [(X 0, min64)] (insnAt + 0x40) []
  , Known "cbz w0: the low half" 0x34000200 [(X 0, 0x100000000)] (insnAt + 0x40) []
  , Known "b, far back: where nothing is" 0x16000000 [] (insnAt - 0x8000000) []
  , Known "bl" 0x94000010 [] (insnAt + 0x40) [(X 30, next')]
  , Known "blr x30: to the old one" 0xd63f03c0 [(X 30, 0x30000900)] 0x30000900 [(X 30, next')]
  , Known "br x1" 0xd61f0020 [(X 1, 0x30000900)] 0x30000900 []
  , Known "ret x1" 0xd65f0020 [(X 1, 0x30000900)] 0x30000900 []
  , Known "nop" 0xd503201f [] next' []
  , Known "mrs x0, nzcv" 0xd53b4200 [(Nzcv, 0xa0000000)] next' [(X 0, 0xa0000000)]
  , Known "fadd d0, d1, d2: clears the upper half" 0x1e622820 [(V 1, 0x3ff8000000000000), (V 2, 0x4002000000000000), (Vh 0, 1)] next' [(V 0, 0x400e000000000000), (Vh 0, 0)]
  , Known "fmov s0, w1" 0x1e270020 [(X 1, 0x123456789), (Vh 0, 1)] next' [(V 0, 0x23456789), (Vh 0, 0)]
  , Known "fmov v0.d[1], x1: keeps the lower half" 0x9eaf0020 [(X 1, 7)] next' [(Vh 0, 7)]
  , Known "fcmp d1, d2: less" 0x1e622020 [(V 1, 0x3ff8000000000000), (V 2, 0x4002000000000000), (Nzcv, 0)] next' [(Nzcv, 0x80000000)]
  , Known "fcmp d1, d2: a NaN" 0x1e622020 [(V 1, 0x7ff8000000000000), (V 2, 0), (Nzcv, 0)] next' [(Nzcv, 0x30000000)]
  , Known "fcsel s0, s1, s2, eq" 0x1e220c20 [(V 1, 0xaaaaaaaa3f800000), (Vh 0, 1), (Nzcv, 0x40000000)] next' [(V 0, 0x3f800000), (Vh 0, 0)]
  , Known "fcvtzs w0, d1: too large" 0x1e780020 [(V 1, 0x4202a05f20000000)] next' [(X 0, 0x7fffffff)]
  , Known "fcvtzs w0, d1: a NaN" 0x1e780020 [(V 1, 0x7ff8000000000000)] next' [(X 0, 0)]
  , Known "fcvtzs w0, d1: towards 0" 0x1e780020 [(V 1, 0xbff8000000000000)] next' [(X 0, 0xffffffff)]
  , Known "fmadd d0, d1, d2, d3" 0x1f420c20 [(V 1, 0x3ff8000000000000), (V 2, 0x4002000000000000), (V 3, 0x3ff0000000000000), (Vh 0, 1)] next' [(V 0, 0x4011800000000000), (Vh 0, 0)] ]
  where
    ones = 0xffffffffffffffff
    max64 = 0x7fffffffffffffff
    min64 = 0x8000000000000000
    neg k = 2 ^ (64 :: Int) - k

propKnown :: IO FilePath -> IO Property
propKnown getExe = do
  exe <- getExe
  let line (Known _ w s _ _) = unwords (hex w : "1" : [ at r ++ "=" ++ hex v | (r, v) <- s ])
      wants (Known _ _ _ to ch) = (hex to, sort [ at r ++ "=" ++ hex v | (r, v) <- ch ])
      says out = case words out of { "OK" : pc : rest -> Right (pc, sort rest); _ -> Left out }
  outs <- oracle exe (map line known')
  -- and the two ways it has of saying no
  no <- oracle exe ["f9400020 1 1=10000100", "b8a00041 1 2=20000100", "d4000001 1"]
  pure $ conjoin (counterexample ("faults: " ++ show no) (no == ["FAULT 11", "FAULT 4", "FAULT 31"]) :
    [ counterexample (n ++ ": " ++ out ++ ", the manual: " ++ show (wants k)) (says out == Right (wants k)) | (k@(Known n _ _ _ _), out) <- zip known' outs ])
  where
    at r = case r of
      X i -> show i
      Sp -> show spIx
      Nzcv -> show flagsIx
      V i -> show (vecIx (toInteger i) 0)
      Vh i -> show (vecIx (toInteger i) 1)
      M i -> 'm' : show i
