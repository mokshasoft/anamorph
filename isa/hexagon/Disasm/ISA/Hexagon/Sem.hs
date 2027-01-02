-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs #-}
-- | Hexagon semantics for the decompiler: a packet lifted into the
-- width-typed IR ("Disasm.IR.Typed"), and the register model.
--
-- __What an instruction does__ is read from its assembly text, as LLVM's
-- Hexagon.td has it ('Disasm.ISA.Hexagon.Decode.rAsm'): @$Rd32 =
-- add($Rs32,#$Ii)@, @if ($Pu4.new) $Rd32 = memw($Rs32+#$Ii)@, @memw($Rx32++#$Ii)
-- = $Nt8.new@, @p0 = cmp.eq($Rs16,#$II); if (p0.new) jump:nt $Ii@. The text
-- is parsed ('parse') and run on the operands ('run'), so one meaning of
-- @add@, @memw@, @if@ or @+=@ serves every instruction that uses it; what the
-- text has that is not given a meaning here (a suffix as @:sat@, a function
-- as @vrmaxh@) leaves the instruction a 'Todo'. Checked against qemu-hexagon
-- by packets of random instructions (test/CpuHexagon.hs).
--
-- __A packet__ runs as one: every instruction reads the registers and the
-- memory as they were before it, and a jump in it leaves after all of it.
-- So its instructions are first run into effects, whose values are
-- expressions of the registers before the packet ('Eff'); a @.new@ operand
-- is the value an earlier instruction of the packet writes. Then
-- 'emit' writes them out: values that a write before them would change into
-- temporaries (@tmp32_0@, ... registers of the model, which the passes
-- remove), stores, register writes, and the jumps last, in the packet's
-- order: of two jumps the first that is taken wins, which is what two
-- branches in a row say.
--
-- A conditional register write is @r = c ? v : r@. What cannot be written
-- so (a store, a call, a return) is jumped over when the condition is
-- false: that jump can only go to the next packet, so it comes last, and a
-- packet that would need more is a 'Todo'.
--
-- __Hardware loops__: @loop0(start, n)@ sets @sa0@ and @lc0@; the packet
-- that ends the loop jumps back to the start while @lc0 > 1@, counting it
-- down. Where the loop starts is known only from the @loop0@ the function
-- runs before it ("Disasm.Decompile.CFG", @Field "again:lc0"@); an end
-- without it is a 'Todo'.
--
-- Register pairs (@r1:0@) are views of their halves, as the C28x's ACC is
-- of AH and AL; @p3:0@ of the four predicates. A predicate has 8 bits; a
-- condition reads its bit 0.
module Disasm.ISA.Hexagon.Sem
  ( semantics
  , liftPacket
  , regModel
  , parse
  , lifted
  ) where

import           Data.Bits ((.&.), testBit)
import           Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import           Data.List (nub, stripPrefix)
import qualified Data.Map.Strict as M
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( Instruction(insnAddr, insnOps, insnRaw, insnUnits)
  , Semantics
  , mkSemantics
  )
import qualified Disasm.Core as C
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmUnlifted, rmViews, rmVirtual )
  , rmOverlaps
  , views
  )
import           Disasm.IR.Float (FpFun(F64ToF32), FpOp(FAdd, FMul, FSub))
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, SMulHi, Sub, UMulHi, Xor)
  , Expr(Const, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, ZExt)
  , Reads(ReadsAny, ReadsRegs)
  , Reg
  , RelOp(Eq, Gt, Lt, Ne, UGt, ULe)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Ret, Set, Store, Switch, Todo)
  , UnOp(FpTo)
  , W(W1, W16, W32, W64, W8)
  , cnst
  , hasMem
  , reg
  , regFile
  , regsOf
  , someName
  , std
  )
import qualified Disasm.IR.Typed as T
import           Disasm.ISA.Hexagon.Decode
  ( Insn(Insn, iOp, iVals)
  , Packet(pkLoop0, pkLoop1, pkWords)
  , Row(rAsm, rSpecs)
  , Spec(spName)
  , Val(VImm, VReg, VTarget)
  , decodePacket
  , rowOf
  , slotInsns
  )
import qualified Disasm.ISA.Hexagon.Float as F
import           Disasm.ISA.Hexagon.Op (Op(A4_ext, L4_loadri_rr))
import           Numeric (showHex)

semantics :: Semantics
semantics = mkSemantics liftPacket regModel

-- ---------------------------------------------------------------------------
-- The register model

type E = Expr 'W32
type B = Expr 'W1

gprs, pairs, preds, controls, temps :: [String]
gprs = [ 'r' : show n | n <- [0 .. 31 :: Int] ]
pairs = [ pairName n | n <- [0, 2 .. 30] ]
preds = ["p0", "p1", "p2", "p3"]
controls = ["sa0", "lc0", "sa1", "lc1", "m0", "m1", "usr", "ugp", "gp", "cs0", "cs1", "index"]
temps = [ "tmp" ++ show w ++ "_" ++ show k | (w, n) <- tempCounts, k <- [0 .. n - 1] ]

tempCounts :: [(Int, Int)]
tempCounts = [(1, 4), (8, 8), (32, 16), (64, 8)]

-- | A pair by its low register: r1:0 is @r1_r0@. Every name of the model
-- is a C identifier, as the printed C names variables by them; the
-- decoder's operands (LLVM's text) are renamed by 'modelName'.
pairName :: Int -> String
pairName n = 'r' : show (n + 1) ++ "_r" ++ show n

-- | A register of the text (@r1:0@, @p3:0@, @r31:30@) by the model's name.
modelName :: String -> String
modelName n = case break (== ':') n of
  (hi@(c : _), ':' : lo) -> hi ++ "_" ++ c : lo
  _ -> n

-- | The Hexagon ABI: arguments in r0-r5, results in r0 and r1 (r1:0),
-- r16-r27 and r29-r31 kept by a callee (r31, the return address, by the
-- calls themselves), the rest not.
regModel :: RegModel
regModel = RegModel
  { rmViews      = views ([ (pairName n, ['r' : show n, 'r' : show (n + 1)]) | n <- [0, 2 .. 30 :: Int] ]
                          ++ [("p3_p0", preds)])
  , rmVirtual    = const False
  , rmUnlifted   = const Nothing
  , rmModes      = []
  , rmModesAtCalls = []
  , rmArgRegs    = ["r0", "r1", "r2", "r3", "r4", "r5"]
  , rmRareArgs   = []
  , rmPair       = Just ("r0", "r1")
  , rmFloatReg   = const False
  , rmCallerSave = [ 'r' : show n | n <- [0 .. 15 :: Int] ] ++ ["r28", "r31"] ++ preds
                   ++ ["sa0", "lc0", "sa1", "lc1", "m0", "m1", "usr", "cs0", "cs1", "index"] ++ temps
  , rmRetRegs    = ["r0", "r1"]
  , rmRareRets   = []
  , rmArgOrder   = [map (: []) ["r0", "r1", "r2", "r3", "r4", "r5"]]
  , rmRegs       = regFile (map (SomeReg . r32) (gprs ++ controls ++ ["p3_p0"])
                            ++ map (SomeReg . r64) pairs ++ map (SomeReg . p8) preds
                            ++ [ tempReg w k | (w, n) <- tempCounts, k <- [0 .. n - 1] ])
  , rmSP         = Just "r29"
  , rmStackDown  = True
  , rmLinkReg    = Just "r31"
  , rmCallPush   = 0
  , rmControl    = const Nothing
  , rmDeclares   = const []
  , rmDevice     = const Nothing
  , rmHandler    = Nothing
  , rmCodeBits   = 0
  , rmCodePtr    = const Nothing
  , rmMemSym     = \_ _ -> Nothing
  , rmPtrSym     = const Nothing
  , rmAddrBits   = 32
  , rmIntBits    = 32
  , rmPointerArgs = []
  }
  where
    tempReg :: Int -> Int -> SomeReg
    tempReg w k = let n = "tmp" ++ show w ++ "_" ++ show k in case w of
      1 -> SomeReg (reg n :: Reg 'W1)
      8 -> SomeReg (p8 n)
      32 -> SomeReg (r32 n)
      _ -> SomeReg (r64 n)

r32 :: String -> Reg 'W32
r32 = reg

r64 :: String -> Reg 'W64
r64 = reg

p8 :: String -> Reg 'W8
p8 = reg

-- | The width of a register of the model, by its name.
widthOfName :: String -> Maybe Int
widthOfName n
  | n `elem` gprs || n `elem` controls || n == "p3_p0" = Just 32
  | n `elem` pairs = Just 64
  | n `elem` preds = Just 8
  | otherwise = Nothing

-- ---------------------------------------------------------------------------
-- The text of an instruction

data X
  = XOpd String              -- ^ an operand: @$Rs32@, @#$Ii@
  | XNew String              -- ^ @$Ns8.new@
  | XHalf String Bool        -- ^ @$Rs32.h@ (True), @$Rs32.l@
  | XLit Integer             -- ^ @#0@
  | XId String               -- ^ a register the text names: @p0@, @r29@, @pc@
  | XIdNew String            -- ^ @p0.new@
  | XCall String [X] [String]  -- ^ @f(args)@ and its suffixes (@:sat@)
  | XPre Char X              -- ^ @!x@, @~x@, @-x@, @+x@
  | XBin String X X          -- ^ @a+b@, @a<<b@ (addresses)
  | XPost String X           -- ^ @$Rx32++inc@
  | XSetTo String X          -- ^ @$Re32=#$II@
  | XSuf X [String]          -- ^ an operand with suffixes (@:brev@)
  deriving (Eq, Show)

data S
  = SAssign X String X       -- ^ destination, @=@ or @+=@ ..., value
  | SIf X S
  | SJump String X           -- ^ @jump@, @jumpr@, @call@, @callr@ (hints dropped)
  | SDo String [X] [String]  -- ^ @loop0(...)@, @allocframe(...)@
  | SWord String             -- ^ @nop@, @deallocframe@, @dealloc_return@
  | SSeq [S]
  deriving (Eq, Show)

data Tok = TOp String | TSuf String | TId String | TNum Integer | TSym String
  deriving (Eq, Show)

lexAsm :: String -> Maybe [Tok]
lexAsm s = case s of
  [] -> Just []
  c : rest
    | isSpace c -> lexAsm rest
    | c == '$' -> let (n, r) = span isWord rest in (TOp n :) <$> suffix r
    | isAlpha c || c == '_' -> let (n, r) = span (\x -> isWord x || x == '.') s in (TId n :) <$> lexAsm r
    | isDigit c -> let (n, r) = span isDigit s in (TNum (read n) :) <$> lexAsm r
    | otherwise -> case [ (t, r) | t <- syms, Just r <- [stripPrefix t s] ] of
        (t, r) : _ -> (TSym t :) <$> lexAsm r
        [] -> Nothing
  where
    isWord x = isAlphaNum x || x == '_'
    syms = ["##", "++", "+=", "-=", "&=", "|=", "^=", "<<", ">>", ">=", "<=", "==", "!=", "#", "(", ")", ",", ";", "=", "!", "~", "+", "-", ":", "&", "|"]
    suffix r = case [ (k, r') | k <- ["new", "h", "l"], Just r' <- [stripPrefix ('.' : k) r], not (startsWord r') ] of
      (k, r') : _ -> (TSuf k :) <$> lexAsm r'
      [] -> lexAsm r
    startsWord (x : _) = isWord x
    startsWord [] = False

-- | An instruction's text, as a statement.
parse :: String -> Maybe S
parse s = do
  ts <- lexAsm s
  (st, rest) <- stmts ts
  if null rest then Just st else Nothing

type P a = [Tok] -> Maybe (a, [Tok])

stmts :: P S
stmts ts = do
  (s, rest) <- stmt ts
  case rest of
    TSym ";" : more -> do
      (s', rest') <- stmts more
      pure (SSeq (s : flat s'), rest')
    _ -> pure (s, rest)
  where flat (SSeq xs) = xs
        flat x = [x]

stmt :: P S
stmt ts = case ts of
  TId "if" : TSym "(" : more -> do
    (c, r) <- expr more
    r' <- sym ")" r
    (s, r'') <- stmt r'
    pure (SIf c s, r'')
  TId j : more | j `elem` ["jump", "jumpr", "call", "callr"] -> do
    let r = case more of { TSym ":" : TId _ : r0 -> r0; _ -> more }
    (x, r') <- expr r
    pure (SJump j x, r')
  _ -> do
    (lhs, r) <- expr ts
    case r of
      -- two results (@$Rd32,$Pe4 = sfrecipa(...)@): a call "," of both
      TSym "," : more -> do
        (lhs2, r1) <- expr more
        r2 <- sym "=" r1
        (rhs, r') <- expr r2
        pure (SAssign (XCall "," [lhs, lhs2] []) "=" rhs, r')
      TSym o : more | o `elem` ["=", "+=", "-=", "&=", "|=", "^="] -> do
        (rhs, r') <- expr more
        pure (SAssign lhs o rhs, r')
      _ -> case lhs of
        XCall f as sf -> pure (SDo f as sf, r)
        -- (a hint: @dealloc_return:t@)
        XId w -> pure (SWord w, case r of { TSym ":" : TId h : r' | h `elem` ["t", "nt"] -> r'; _ -> r })
        _ -> Nothing

sym :: String -> [Tok] -> Maybe [Tok]
sym t (TSym t' : rest) | t == t' = Just rest
sym _ _ = Nothing

expr :: P X
expr ts = do
  (a, r) <- sumE ts
  case r of
    TSym o : more | o `elem` [">=", "<=", "==", "!="] -> do
      (b, r') <- sumE more
      pure (XCall o [a, b] [], r')
    _ -> pure (a, r)

sumE :: P X
sumE ts = do
  (a, r) <- shiftE ts
  more a r
  where
    more a (TSym "+" : r) = do
      (b, r') <- shiftE r
      more (XBin "+" a b) r'
    more a r = Just (a, r)

shiftE :: P X
shiftE ts = do
  (a, r) <- unary ts
  case r of
    TSym "<<" : more -> do
      (b, r') <- unary more
      pure (XBin "<<" a b, r')
    _ -> pure (a, r)

unary :: P X
unary ts = case ts of
  TSym [c] : more | c `elem` "!~-+" -> do
    (x, r) <- unary more
    pure (XPre c x, r)
  _ -> primary ts

primary :: P X
primary ts = case ts of
  TOp n : TSuf "new" : r -> Just (XNew n, r)
  TOp n : TSuf "h" : r -> Just (XHalf n True, r)
  TOp n : TSuf "l" : r -> Just (XHalf n False, r)
  TOp n : r -> Just (XOpd n, r)
  TSym "#" : TSym "-" : TNum k : r -> Just (XLit (negate k), r)
  TSym "#" : TNum k : r -> Just (XLit k, r)
  TSym "#" : r -> primary r
  TSym "##" : r -> primary r
  TNum k : r -> Just (XLit k, r)
  TId f : TSym "(" : r -> do
    (as, r') <- args r
    (sf, r'') <- suffixes r'
    pure (XCall f as sf, r'')
  TId n : r | Just b <- stripSuffix ".new" n -> Just (XIdNew b, r)
            | otherwise -> Just (XId n, r)
  TSym "(" : r -> do
    (x, r') <- expr r
    r'' <- sym ")" r'
    pure (x, r'')
  _ -> Nothing
  where stripSuffix x n = reverse <$> stripPrefix (reverse x) (reverse n)

args :: P [X]
args (TSym ")" : r) = Just ([], r)
args ts = do
  (a, r) <- arg ts
  case r of
    TSym "," : more -> do
      (as, r') <- args more
      pure (a : as, r')
    TSym ")" : more -> pure ([a], more)
    _ -> Nothing

-- | An argument; in a memory operand also @Rx++inc@ and @Re=#imm@, and
-- suffixes (@:brev@).
arg :: P X
arg ts = do
  (a, r) <- case ts of
    TOp n : TSym "++" : more -> do
      (x, r') <- unary more
      pure (XPost n x, r')
    TOp n : TSym "=" : more -> do
      (x, r') <- unary more
      pure (XSetTo n x, r')
    _ -> expr ts
  (sf, r') <- suffixes r
  pure (if null sf then a else XSuf a sf, r')

suffixes :: P [String]
suffixes ts = case ts of
  TSym ":" : TId s : TSym "(" : r -> do
    (_, r') <- args r
    (more, r'') <- suffixes r'
    pure (s : more, r'')
  TSym ":" : TId s : r -> do
    (more, r') <- suffixes r
    pure (s : more, r')
  TSym ":" : TSym "<<" : TNum k : r -> do
    (more, r') <- suffixes r
    pure (("<<" ++ show k) : more, r')
  _ -> Just ([], ts)

-- ---------------------------------------------------------------------------
-- Values

-- | A value of the text: a condition, a half, a predicate, a register or a
-- pair; an immediate takes the width it is used at.
data V = VB B | V8 (Expr 'W8) | V16 (Expr 'W16) | V32 E | V64 (Expr 'W64) | VK Integer

k32 :: Integer -> E
k32 = cnst

to32 :: V -> E
to32 v = case v of
  VB b -> ZExt b
  V8 p -> ZExt p
  V16 h -> ZExt h
  V32 e -> e
  V64 e -> Trunc e
  VK k -> k32 k

-- | A 32-bit value widened by its sign (an immediate as it is).
sx64 :: V -> Expr 'W64
sx64 v = case v of
  V64 e -> e
  VK k -> cnst k
  _ -> SExt (to32 v)

to64 :: V -> Expr 'W64
to64 v = case v of
  V64 e -> e
  VK k -> cnst k
  _ -> ZExt (to32 v)

to8 :: V -> Expr 'W8
to8 v = case v of
  VB b -> Sel b (cnst 0xFF) (cnst 0)
  V8 p -> p
  VK k -> cnst k
  _ -> Trunc (to32 v)

to16 :: V -> Expr 'W16
to16 v = case v of
  V16 h -> h
  VK k -> cnst k
  V64 e -> Trunc e
  _ -> Trunc (to32 v)

-- | As a condition: bit 0 (of a predicate).
cond :: V -> B
cond v = case v of
  VB b -> b
  V8 (Sel b (Const 0xFF) (Const 0)) -> b
  V8 p -> Trunc p
  VK k -> cnst (k .&. 1)
  _ -> Trunc (to32 v)

notB :: B -> B
notB (Not b) = b
notB b = Not b

-- ---------------------------------------------------------------------------
-- Running the text

-- | What an instruction does, in terms of the registers and memory before
-- its packet. A condition on a register write is in its value; on anything
-- else it is the effect's own.
data Eff = Eff { efCond :: Maybe B, efKind :: K }

data K
  = KReg String V
  | KStore Int E V            -- ^ bits, address, value
  | KJump Word64
  | KRet
  | KCall E
  | KTail E                   -- ^ a jump through a register to elsewhere
  | KSwitch [Word64]          -- ^ one by a table: the case "index" holds

data Env = Env
  { enOps  :: M.Map String Val
  , enPc   :: !Word64          -- ^ the packet's address
  , enNew  :: M.Map String V   -- ^ what the packet writes so far
  , enFinal :: M.Map String V  -- ^ what it writes in all: the @.new@ values
  , enCond :: Maybe B          -- ^ inside an @if@
  , enEffs :: [Eff]            -- ^ (the last first)
  , enCases :: [Word64]        -- ^ a jump by a table: its targets
  }

newtype M a = M { runM :: Env -> Either String (a, Env) }

instance Functor M where
  fmap f (M g) = M (\e -> fmap (\(a, e') -> (f a, e')) (g e))

instance Applicative M where
  pure a = M (\e -> Right (a, e))
  M f <*> M g = M (\e -> do { (h, e') <- f e; (a, e'') <- g e'; pure (h a, e'') })

instance Monad M where
  M g >>= f = M (\e -> do { (a, e') <- g e; runM (f a) e' })

failM :: String -> M a
failM m = M (const (Left m))

getE :: M Env
getE = M (\e -> Right (e, e))

modifyE :: (Env -> Env) -> M ()
modifyE f = M (\e -> Right ((), f e))

effect :: K -> M ()
effect k = modifyE (\e -> e { enEffs = Eff (enCond e) k : enEffs e })

-- | A register written: its value is the packet's new one from here on.
-- A predicate that two instructions of the packet write gets both values
-- ANDed (the architecture says so), which is that one write is the last.
writeReg :: String -> V -> M ()
writeReg r v = do
  w <- maybe (failM ("register " ++ r)) pure (widthOfName r)
  e <- getE
  let v' = case enCond e of
        Nothing -> sized w v
        -- (else what an instruction before it in the packet wrote: the
        -- two arms of @if (p0)@ and @if (!p0)@)
        Just c -> select c (sized w v) (M.findWithDefault (readName w r) r (enNew e))
      v'' = case (M.lookup r (enNew e), v') of
        (Just (V8 before), V8 now) | r `elem` preds -> V8 (T.Bin And before now)
        _ -> v'
  modifyE (\en -> en { enNew = M.insert r v'' (enNew en), enEffs = Eff Nothing (KReg r v'') : enEffs en })

sized :: Int -> V -> V
sized w v = case w of
  8 -> V8 (to8 v)
  64 -> V64 (to64 v)
  _ -> V32 (to32 v)

readName :: Int -> String -> V
readName w r = case w of
  8 -> V8 (RegE (p8 r))
  64 -> V64 (RegE (r64 r))
  _ -> V32 (RegE (r32 r))

select :: B -> V -> V -> V
select c a b = case (a, b) of
  (V8 x, V8 y) -> V8 (Sel c x y)
  (V64 x, V64 y) -> V64 (Sel c x y)
  _ -> V32 (Sel c (to32 a) (to32 b))

operand :: String -> M Val
operand n = do
  e <- getE
  maybe (failM ("operand " ++ n)) pure (M.lookup n (enOps e))

regOf :: String -> M String
regOf n = operand n >>= \v -> case v of
  VReg r -> pure (modelName r)
  _ -> failM ("not a register: " ++ n)

readReg :: String -> M V
readReg r = do
  e <- getE
  case r of
    "pc" -> pure (VK (toInteger (enPc e)))
    _ -> maybe (failM ("register " ++ r)) (\w -> pure (readName w r)) (widthOfName r)

newOf :: String -> M V
newOf r = do
  e <- getE
  -- (a predicate two compares write: their AND, also for a jump between them)
  maybe (failM ("no new value of " ++ r)) pure (maybe (M.lookup r (enNew e)) Just (M.lookup r (enFinal e)))

value :: Maybe Int -> X -> M V
value want x = case x of
  XOpd n -> operand n >>= \v -> case v of
    VReg r -> readReg (modelName r)
    VImm k -> pure (VK k)
    VTarget t -> pure (VK (toInteger t))
  XNew n -> regOf n >>= newOf
  XIdNew r -> newOf (modelName r)
  XHalf n h -> do
    v <- regOf n >>= readReg
    pure (V16 (Trunc (if h then Shift Shr (to32 v) (k32 16) else to32 v)))
  XLit k -> pure (VK k)
  XId r -> readReg (modelName r)
  XPre '!' a -> value Nothing a >>= \v -> case v of
    V8 p -> pure (V8 (Un T.Inv p))
    _ -> pure (VB (notB (cond v)))
  XPre '~' a -> value want a >>= \v -> case v of
    V64 e -> pure (V64 (Un T.Inv e))
    V8 e -> pure (V8 (Un T.Inv e))
    _ -> pure (V32 (Un T.Inv (to32 v)))
  XPre '-' a -> value want a >>= \v -> case v of
    VK k -> pure (VK (negate k))
    V64 e -> pure (V64 (Un T.Neg e))
    _ -> pure (V32 (Un T.Neg (to32 v)))
  XPre '+' a -> value want a
  XCall f as sf -> call want f as sf
  XBin "+" a b -> arith Add <$> value Nothing a <*> value Nothing b
  XBin "<<" a b -> do
    v <- value Nothing a
    k <- value Nothing b
    pure (V32 (Shift Shl (to32 v) (to32 k)))
  _ -> failM ("value " ++ show x)

arith :: BinOp -> V -> V -> V
arith o a b = case (a, b) of
  (VK x, VK y) | Just f <- lookup o [(Add, (+)), (Sub, (-)), (Mul, (*))] -> VK (f x y)
  (V64 _, _) -> V64 (T.Bin o (sx64 a) (sx64 b))
  (_, V64 _) -> V64 (T.Bin o (sx64 a) (sx64 b))
  (V8 _, _) | small b -> V8 (T.Bin o (to8 a) (to8 b))
  (_, V8 _) | small a -> V8 (T.Bin o (to8 a) (to8 b))
  _ -> V32 (T.Bin o (to32 a) (to32 b))
  where small v = case v of { V8 _ -> True; VK _ -> True; _ -> False }

-- | Both as wide as the wider.
wide :: V -> V -> Bool
wide a b = case (a, b) of { (V64 _, _) -> True; (_, V64 _) -> True; _ -> False }

rel :: RelOp -> V -> V -> V
rel o a b
  | wide a b = VB (Rel o (to64' a) (to64' b))
  | otherwise = VB (Rel o (to32 a) (to32 b))
  where to64' v = case v of { VK k -> cnst k; _ -> to64 v }

-- | A byte or half of each, compared: signed for @gt@.
relN :: Int -> String -> V -> V -> V
relN n o a (VK k) =
  -- with a constant (it may be extended): the part widened, against all of it
  -- (cmpb.eq: an unsigned byte; cmph.eq: a signed half)
  let signed = o /= "gtu" && not (n == 8 && o == "eq")
      wide8 = (if signed then SExt else ZExt) (part8 a) :: E
      wide16 = (if signed then SExt else ZExt) (part16 a) :: E
      op = case o of { "eq" -> Eq; "gt" -> Gt; _ -> UGt }
      part8 v = Trunc (to32 v) :: Expr 'W8
      part16 v = Trunc (to32 v) :: Expr 'W16
  in VB (Rel op (if n == 8 then wide8 else wide16) (k32 k))
relN n o a b = case n of
  8 -> VB (Rel op (part8 a) (part8 b))
  _ -> VB (Rel op (part16 a) (part16 b))
  where
    op = case o of { "eq" -> Eq; "gt" -> Gt; _ -> UGt }
    part8 v = case v of { VK k -> cnst k; _ -> Trunc (to32 v) } :: Expr 'W8
    part16 v = case v of { VK k -> cnst k; _ -> Trunc (to32 v) } :: Expr 'W16

shiftBy :: ShOp -> V -> V -> V
shiftBy o a k = case a of
  V64 e -> V64 (Shift o e (to32 k))
  _ -> V32 (Shift o (to32 a) (to32 k))

-- | A shift by a register: by its low 7 bits, signed; a negative amount
-- shifts the other way (right: arithmetic for asl and asr, logical for lsl
-- and lsr).
shiftReg :: ShOp -> ShOp -> V -> V -> V
shiftReg pos neg a k =
  let n7 = Shift Sar (Shift Shl (to32 k) (k32 25)) (k32 25) :: E
      negative = Rel Lt n7 (k32 0)
      back = Un T.Neg n7
  in case a of
    V64 e -> V64 (Sel negative (Shift neg e back) (Shift pos e n7))
    _ -> V32 (Sel negative (Shift neg (to32 a) back) (Shift pos (to32 a) n7))

call :: Maybe Int -> String -> [X] -> [String] -> M V
call want f as sf = case (lookup f loads, as) of
    (Just (bits, signed), [a]) | null sf -> address a >>= load bits signed
    _ -> do
      vs <- mapM (value Nothing) as
      case suffixed f sf vs of
        Just v -> pure v
        Nothing | null sf -> values vs
                | otherwise -> failM (f ++ ":" ++ concat sf)
  where
   values vs = case (f, vs) of
    -- of two halves: a half, sign-extended
    ("add", [V16 a, V16 b]) -> pure (V32 (SExt (T.Bin Add a b)))
    ("sub", [V16 a, V16 b]) -> pure (V32 (SExt (T.Bin Sub a b)))
    ("add", [a, b]) -> pure (arith Add a b)
    ("sub", [a, b]) -> pure (arith Sub a b)
    ("and", [a, b]) -> pure (arith And a b)
    ("or", [a, b]) -> pure (arith Or a b)
    ("xor", [a, b]) -> pure (arith Xor a b)
    ("mpyi", [a, b]) -> pure (arith Mul a b)
    ("not", [V8 p]) -> pure (V8 (Un T.Inv p))
    ("not", [V64 e]) -> pure (V64 (Un T.Inv e))
    ("not", [a]) -> pure (V32 (Un T.Inv (to32 a)))
    ("neg", [V64 e]) -> pure (V64 (Un T.Neg e))
    ("neg", [a]) -> pure (V32 (Un T.Neg (to32 a)))
    ("abs", [V64 e]) -> pure (V64 (Sel (Rel Lt e (cnst 0)) (Un T.Neg e) e))
    ("abs", [a]) -> let e = to32 a in pure (V32 (Sel (Rel Lt e (k32 0)) (Un T.Neg e) e))
    ("min", [a, b]) -> pure (pick Lt a b)
    ("max", [a, b]) -> pure (pick Gt a b)
    ("minu", [a, b]) -> pure (pick T.ULt a b)
    ("maxu", [a, b]) -> pure (pick UGt a b)
    ("sxtb", [a]) -> pure (V32 (SExt (Trunc (to32 a) :: Expr 'W8)))
    ("sxth", [a]) -> pure (V32 (SExt (Trunc (to32 a) :: Expr 'W16)))
    ("zxtb", [a]) -> pure (V32 (ZExt (Trunc (to32 a) :: Expr 'W8)))
    ("zxth", [a]) -> pure (V32 (ZExt (Trunc (to32 a) :: Expr 'W16)))
    ("sxtw", [a]) -> pure (V64 (SExt (to32 a)))
    ("aslh", [a]) -> pure (V32 (Shift Shl (to32 a) (k32 16)))
    ("asrh", [a]) -> pure (V32 (Shift Sar (to32 a) (k32 16)))
    ("combine", [V16 h, V16 l]) -> pure (V32 (T.Bin Or (Shift Shl (ZExt h) (k32 16)) (ZExt l)))
    ("combine", [h, l]) | not (wide h l) ->
      pure (V64 (T.Bin Or (Shift Shl (ZExt (to32 h)) (k32 32)) (ZExt (to32 l))))
    ("mux", [p, a, b]) -> pure (V32 (Sel (cond p) (to32 a) (to32 b)))
    ("asl", [a, VK k]) -> pure (shiftBy Shl a (VK k))
    ("asr", [a, VK k]) -> pure (shiftBy Sar a (VK k))
    ("lsr", [a, VK k]) -> pure (shiftBy Shr a (VK k))
    ("asl", [a, k]) -> pure (shiftReg Shl Sar a k)
    ("asr", [a, k]) -> pure (shiftReg Sar Shl a k)
    ("lsr", [a, k]) -> pure (shiftReg Shr Shl a k)
    ("lsl", [a, k]) -> pure (shiftReg Shl Shr a k)
    ("addasl", [a, b, VK k]) -> pure (V32 (T.Bin Add (to32 a) (Shift Shl (to32 b) (k32 k))))
    ("mpy", [V16 a, V16 b])
      | want == Just 64 -> pure (V64 (SExt (T.Bin Mul (SExt a) (SExt b) :: Expr 'W32)))
      | otherwise -> pure (V32 (T.Bin Mul (SExt a) (SExt b)))
    ("mpyu", [V16 a, V16 b])
      | want == Just 64 -> pure (V64 (ZExt (T.Bin Mul (ZExt a) (ZExt b) :: Expr 'W32)))
      | otherwise -> pure (V32 (T.Bin Mul (ZExt a) (ZExt b)))
    ("mpy", [a, b]) | want == Just 64 -> pure (V64 (T.Bin Mul (SExt (to32 a)) (SExt (to32 b))))
                    | otherwise -> pure (V32 (T.Bin SMulHi (to32 a) (to32 b)))
    ("mpyu", [a, b]) | want == Just 64 -> pure (V64 (T.Bin Mul (ZExt (to32 a)) (ZExt (to32 b))))
                     | otherwise -> pure (V32 (T.Bin UMulHi (to32 a) (to32 b)))
    ("extractu", [a, VK w, VK o]) | not (wide a a), w <= 32, o < 32 ->
      pure (V32 (if w == 0 then k32 0 else T.Bin And (Shift Shr (to32 a) (k32 o)) (k32 (2 ^ w - 1))))
    ("extractu", [V64 e, VK w, VK o]) | w <= 64, o < 64 ->
      pure (V64 (if w == 0 then cnst 0 else T.Bin And (Shift Shr e (k32 o)) (cnst (2 ^ w - 1))))
    -- by a pair: its high word the width (6 bits), its low word the offset
    -- (7 bits, signed: below 0 a shift left), of the field as 64 bits
    ("extractu", [a, V64 t]) ->
      let width = T.Bin And (Trunc (Shift Shr t (k32 32))) (k32 0x3F)
          off = Shift Sar (Shift Shl (Trunc t) (k32 25)) (k32 25) :: E
          src = case a of { V64 e -> e; _ -> ZExt (to32 a) }
          moved = Sel (Rel Lt off (k32 0)) (Shift Shl src (Un T.Neg off)) (Shift Shr src off)
          field = Sel (Rel Eq width (k32 0)) (cnst 0) (T.Bin And moved (T.Bin Sub (Shift Shl (cnst 1) width) (cnst 1)))
      in pure (if wide a a then V64 field else V32 (Trunc field))
    ("extract", [a, VK w, VK o]) | not (wide a a), w <= 32, o < 32 ->
      pure (V32 (if w == 0 then k32 0
                 else Shift Sar (Shift Shl (Shift Shr (to32 a) (k32 o)) (k32 (32 - w))) (k32 (32 - w))))
    ("setbit", [a, VK k]) | k < 32 -> pure (V32 (T.Bin Or (to32 a) (k32 (2 ^ k))))
    ("clrbit", [a, VK k]) | k < 32 -> pure (V32 (T.Bin And (to32 a) (k32 (0xFFFFFFFF - 2 ^ k))))
    ("togglebit", [a, VK k]) | k < 32 -> pure (V32 (T.Bin Xor (to32 a) (k32 (2 ^ k))))
    ("tstbit", [a, VK k]) | k < 32 -> pure (VB (Rel Ne (T.Bin And (to32 a) (k32 (2 ^ k))) (k32 0)))
    -- by a register: its low 7 bits, signed (a negative amount or one of
    -- 32 or more is no bit)
    ("setbit", [a, k]) -> pure (V32 (T.Bin Or (to32 a) (bitAt k)))
    ("clrbit", [a, k]) -> pure (V32 (T.Bin And (to32 a) (Un T.Inv (bitAt k))))
    ("togglebit", [a, k]) -> pure (V32 (T.Bin Xor (to32 a) (bitAt k)))
    ("tstbit", [a, k]) -> pure (VB (Rel Ne (T.Bin And (to32 a) (bitAt k)) (k32 0)))
    ("mask", [VK w, VK o]) -> pure (VK ((2 ^ w - 1) * 2 ^ o `mod` 2 ^ (32 :: Int)))
    ("rol", [V64 a, VK k]) | k `mod` 64 == 0 -> pure (V64 a)
                           | otherwise -> pure (V64 (T.Bin Or (Shift Shl a (k32 (k `mod` 64))) (Shift Shr a (k32 (64 - k `mod` 64)))))
    ("rol", [a, VK k]) | k `mod` 32 == 0 -> pure (V32 (to32 a))
                       | otherwise -> pure (V32 (T.Bin Or (Shift Shl (to32 a) (k32 (k `mod` 32))) (Shift Shr (to32 a) (k32 (32 - k `mod` 32)))))
    ("bitsplit", [a, VK k]) | k >= 0, k < 32 ->
      pure (V64 (T.Bin Or (Shift Shl (ZExt (Shift Shr (to32 a) (k32 k))) (cnst 32 :: E)) (ZExt (T.Bin And (to32 a) (k32 (2 ^ k - 1))))))
    ("swiz", [a]) -> let x = to32 a; byte n = T.Bin And (Shift Shr x (k32 (8 * n))) (k32 0xFF)
                     in pure (V32 (foldr1 (T.Bin Or) [ Shift Shl (byte n) (k32 (8 * (3 - n))) | n <- [0 .. 3] ]))
    ("popcount", [V64 e]) -> pure (V32 (Trunc (Un T.Popcnt e)))
    -- each word of a pair shifted as one register would be
    (_, [V64 e, k]) | Just (pos, neg) <- lookup f [("vaslw", (Shl, Sar)), ("vasrw", (Sar, Shl)), ("vlsrw", (Shr, Shl)), ("vlslw", (Shl, Shr))] ->
      let one w = to32 (case k of { VK _ -> shiftBy pos (V32 w) k; _ -> shiftReg pos neg (V32 w) k })
          hi = one (Trunc (Shift Shr e (k32 32)))
          lo = one (Trunc e)
      in pure $ if want == Just 32
        -- into one register (@Rd = vasrw(Rss,#u5)@): the low half of each
        then V32 (T.Bin Or (Shift Shl hi (k32 16)) (T.Bin And lo (k32 0xFFFF)))
        else V64 (T.Bin Or (Shift Shl (ZExt hi) (k32 32)) (ZExt lo))
    -- carry-less: the XOR of a shifted by each bit set in b
    ("pmpyw", [a, b]) | not (wide a b) ->
      pure (V64 (foldr1 (T.Bin Xor) [ Sel (Rel Ne (T.Bin And (to32 b) (k32 (2 ^ i))) (k32 0)) (Shift Shl (ZExt (to32 a)) (k32 i)) (cnst 0)
                                     | i <- [0 .. 31 :: Integer] ]))
    ("bitsclr", [a, b]) -> pure (VB (Rel Eq (T.Bin And (to32 a) (to32 b)) (k32 0)))
    ("bitsset", [a, b]) -> pure (VB (Rel Eq (T.Bin And (to32 a) (to32 b)) (to32 b)))
    (">=", [a, b]) -> pure (rel T.Ge a b)
    ("<=", [a, b]) -> pure (rel T.Le a b)
    ("==", [a, b]) -> pure (rel Eq a b)
    ("!=", [a, b]) -> pure (rel Ne a b)
    ("cmp.eq", [a, b]) -> pure (rel Eq a b)
    ("cmp.gt", [a, b]) -> pure (rel Gt a b)
    ("cmp.gtu", [a, b]) -> pure (rel UGt a b)
    ("any8", [p]) -> pure (VB (Rel Ne (to8 p) (cnst 0)))
    ("all8", [p]) -> pure (VB (Rel Eq (to8 p) (cnst 0xFF)))
    -- of a pair: the count of 64 bits
    ("ct0", [V64 e]) -> pure (V32 (Trunc (Un T.Ctz e)))
    ("cl0", [V64 e]) -> pure (V32 (Trunc (Un T.Clz e)))
    ("ct1", [V64 e]) -> pure (V32 (Trunc (Un T.Ctz (Un T.Inv e))))
    ("cl1", [V64 e]) -> pure (V32 (Trunc (Un T.Clz (Un T.Inv e))))
    -- the leading bits equal to the sign bit; normamt one less (0 of 0)
    ("clb", [V64 e]) -> pure (V32 (Trunc (Sel (Rel Lt e (cnst 0)) (Un T.Clz (Un T.Inv e)) (Un T.Clz e))))
    ("clb", [a]) -> let e = to32 a in pure (V32 (Sel (Rel Lt e (k32 0)) (Un T.Clz (Un T.Inv e)) (Un T.Clz e)))
    ("normamt", [V64 e]) ->
      pure (V32 (Sel (Rel Eq e (cnst 0)) (k32 0) (T.Bin Sub (Trunc (Sel (Rel Lt e (cnst 0)) (Un T.Clz (Un T.Inv e)) (Un T.Clz e))) (k32 1))))
    ("normamt", [a]) -> let e = to32 a in
      pure (V32 (Sel (Rel Eq e (k32 0)) (k32 0) (T.Bin Sub (Sel (Rel Lt e (k32 0)) (Un T.Clz (Un T.Inv e)) (Un T.Clz e)) (k32 1))))
    -- the classes the constant's bits name (zero, normal, subnormal,
    -- infinite, NaN): true if the number is one of them
    ("dfclass", [a, VK k]) -> pure (VB (fclass 52 11 (to64 a) k))
    ("sfclass", [a, VK k]) -> pure (VB (fclass 23 8 (to32 a) k))
    -- each byte from the first or the second by its bit of the predicate
    ("vmux", [p, a, b]) ->
      let byteOf x i = T.Bin And (Shift Shr (to64 x) (k32 (8 * i))) (cnst 0xFF)
      in pure (V64 (foldr1 (T.Bin Or) [ Shift Shl (Sel (Rel Ne (T.Bin And (to8 p) (cnst (2 ^ i))) (cnst 0)) (byteOf a i) (byteOf b i)) (k32 (8 * i))
                                      | i <- [0 .. 7 :: Integer] ]))
    ("ct0", [a]) | not (wide a a) -> pure (V32 (Un T.Ctz (to32 a)))
    ("cl0", [a]) | not (wide a a) -> pure (V32 (Un T.Clz (to32 a)))
    ("ct1", [a]) | not (wide a a) -> pure (V32 (Un T.Ctz (Un T.Inv (to32 a))))
    ("cl1", [a]) | not (wide a a) -> pure (V32 (Un T.Clz (Un T.Inv (to32 a))))
    _ | Just (n, o) <- byteHalf, [a, b] <- vs -> pure (relN n o a b)
    _ -> failM ("function " ++ f)
   bitAt k = case shiftReg Shl Shr (VK 1) k of { V32 e -> e; v -> to32 v }
   fclass :: T.KnownW w => Integer -> Integer -> Expr w -> Integer -> B
   fclass m eb x k =
     let ex = T.Bin And (Shift Shr x (k32 m)) (cnst (2 ^ eb - 1))
         mant = T.Bin And x (cnst (2 ^ m - 1))
         e0 = Rel Eq ex (cnst 0)
         eMax = Rel Eq ex (cnst (2 ^ eb - 1))
         m0 = Rel Eq mant (cnst 0)
         classes = [ (0, T.Logic T.LAnd e0 m0), (1, T.Logic T.LAnd (Not e0) (Not eMax)), (2, T.Logic T.LAnd e0 (Not m0))
                   , (3, T.Logic T.LAnd eMax m0), (4, T.Logic T.LAnd eMax (Not m0)) ]
     in case [ c | (i, c) <- classes, testBit k i ] of
          [] -> cnst 0
          cs -> foldr1 (T.Logic T.LOr) cs
   pick o a b
     | wide a b = V64 (Sel (Rel o (sx64 a) (sx64 b)) (sx64 a) (sx64 b))
     | otherwise = V32 (Sel (Rel o (to32 a) (to32 b)) (to32 a) (to32 b))
   byteHalf = case break (== '.') f of
     ("cmpb", _ : o) -> Just (8, o)
     ("cmph", _ : o) -> Just (16, o)
     _ -> Nothing

-- | Floating point ("Disasm.ISA.Hexagon.Float"), and what has a suffix:
-- @convert_df2w(...):chop@, @add(...):raw:lo@, @add(...):<<16@.
suffixed :: String -> [String] -> [V] -> Maybe V
suffixed f sf vs = case (f, sf, vs) of
  ("sfadd", [], [a, b]) -> Just (V32 (fp32 FAdd a b))
  ("sfsub", [], [a, b]) -> Just (V32 (fp32 FSub a b))
  ("sfmpy", [], [a, b]) -> Just (V32 (fp32 FMul a b))
  ("dfadd", [], [a, b]) -> Just (V64 (fp64 FAdd a b))
  ("dfsub", [], [a, b]) -> Just (V64 (fp64 FSub a b))
  ("sfmin", [], [a, b]) -> Just (V32 (F.minNumber (to32 a) (to32 b)))
  ("sfmax", [], [a, b]) -> Just (V32 (F.maxNumber (to32 a) (to32 b)))
  ("dfmin", [], [a, b]) -> Just (V64 (F.minNumber (to64 a) (to64 b)))
  ("dfmax", [], [a, b]) -> Just (V64 (F.maxNumber (to64 a) (to64 b)))
  ("dfmpyfix", [], [a, b]) -> Just (V64 (F.dfmpyfix (to64 a) (to64 b)))
  ("dfmpyll", [], [a, b]) -> Just (V64 (F.dfmpyll (to64 a) (to64 b)))
  ("dfmpylh", [], [a, b]) -> Just (V64 (F.dfmpylh (to64 a) (to64 b)))
  ("sffixupn", [], [a, b]) -> Just (V32 (F.fixupn (to32 a) (to32 b)))
  ("sffixupd", [], [a, b]) -> Just (V32 (F.fixupd (to32 a) (to32 b)))
  ("sffixupr", [], [a]) -> Just (V32 (F.fixupr (to32 a)))
  ("add", ["raw", h], [V64 a, V64 b]) | h `elem` ["lo", "hi"] ->
    Just (V64 (T.Bin Add b (SExt (Trunc (if h == "hi" then Shift Shr a (k32 32) else a) :: E))))
  ("add", ["<<16"], [V16 a, V16 b]) -> Just (V32 (Shift Shl (ZExt (T.Bin Add a b)) (k32 16)))
  ("sub", ["<<16"], [V16 a, V16 b]) -> Just (V32 (Shift Shl (ZExt (T.Bin Sub a b)) (k32 16)))
  _ | Just o <- stripPrefix "sfcmp." f, [a, b] <- vs, null sf -> VB <$> F.fcmp o (to32 a) (to32 b)
    | Just o <- stripPrefix "dfcmp." f, [a, b] <- vs, null sf -> VB <$> F.fcmp o (to64 a) (to64 b)
    | Just conv <- stripPrefix "convert_" f, [a] <- vs -> convert conv (sf == ["chop"]) a
  _ -> Nothing
  where
    fp32 o a b = T.Bin (Fp o) (to32 a) (to32 b)
    fp64 o a b = T.Bin (Fp o) (to64 a) (to64 b)

-- | @convert_X2Y@: from w, uw, d, ud (integers of 32 and 64 bits, signed
-- or not), sf, df (single, double), to those. To an integer only toward
-- zero (@:chop@: the others round as the USR says).
convert :: String -> Bool -> V -> Maybe V
convert c chop a = case break (== '2') c of
  (from, _ : to) -> do
    src <- lookup from [ ("w", Right (False, SExt (to32 a))), ("uw", Right (True, ZExt (to32 a)))
                       , ("d", Right (False, to64 a)), ("ud", Right (True, to64 a))
                       , ("sf", Left (True, F.double (to32 a))), ("df", Left (False, to64 a)) ]
    case (src, to) of
      (Right (u, x), "sf") -> Just (either V32 V64 (F.fromInt False u x))
      (Right (u, x), "df") -> Just (either V32 V64 (F.fromInt True u x))
      (Left (True, d), "df") -> Just (V64 d)
      (Left (False, d), "sf") -> Just (V32 (Trunc (Un (FpTo F64ToF32) d)))
      (Left (_, d), _) | chop, Just (bits, u) <- lookup to [("w", (32, False)), ("uw", (32, True)), ("d", (64, False)), ("ud", (64, True))] ->
        let v = F.toInt bits u d in Just (if bits == 32 then V32 (Trunc v) else V64 v)
      _ -> Nothing
  _ -> Nothing

-- | The loads: bits, sign-extended.
loads :: [(String, (Int, Bool))]
loads = [ ("memb", (8, True)), ("memub", (8, False)), ("memh", (16, True)), ("memuh", (16, False))
        , ("memw", (32, False)), ("memd", (64, False)) ]

load :: Int -> Bool -> E -> M V
load bits signed a = pure $ case bits of
  8 -> V32 (if signed then SExt (MemE a :: Expr 'W8) else ZExt (MemE a :: Expr 'W8))
  16 -> V32 (if signed then SExt (MemE a :: Expr 'W16) else ZExt (MemE a :: Expr 'W16))
  32 -> V32 (MemE a)
  _ -> V64 (MemE a)

-- | A memory operand's address; post-increment and absolute-set write
-- their register.
address :: X -> M E
address x = case x of
  XPost n inc -> do
    r <- regOf n
    v <- readReg r
    i <- value Nothing inc
    writeReg r (arith Add v i)
    pure (to32 v)
  XSetTo n k -> do
    r <- regOf n
    v <- value Nothing k
    writeReg r v
    pure (to32 v)
  XSuf _ sf -> failM ("address :" ++ concat sf)
  _ -> to32 <$> value Nothing x

-- | Run one statement of an instruction's text.
run :: S -> M ()
run s = case s of
  SSeq ss -> mapM_ run ss
  SIf c body -> do
    b <- cond <$> value Nothing c
    e <- getE
    let outer = enCond e
    modifyE (\en -> en { enCond = Just (maybe b (\o -> T.Logic T.LAnd o b) outer) })
    run body
    modifyE (\en -> en { enCond = outer })
  SJump "jump" t -> target t >>= effect . KJump
  SJump "call" t -> target t >>= \a -> effect (KCall (k32 (toInteger a)))
  SJump "jumpr" x -> named x >>= \r -> if r == "r31" then effect KRet else getE >>= \e -> case enCases e of
    [] -> readReg r >>= effect . KTail . to32
    ts -> effect (KSwitch ts)
  SJump "callr" x -> named x >>= readReg >>= effect . KCall . to32
  SDo "immext" _ _ -> pure ()
  SWord "nop" -> pure ()
  SDo l [st, n] [] | Just (sa, lc) <- lookup l [("loop0", ("sa0", "lc0")), ("loop1", ("sa1", "lc1"))] -> do
    a <- target st
    c <- value Nothing n
    unconditional (writeReg sa (VK (toInteger a)) >> writeReg lc c)
  SDo "allocframe" [k] [] -> allocframe "r29" k
  SDo "allocframe" [XOpd x, k] ["raw"] -> regOf x >>= \r -> allocframe r k
  SWord "deallocframe" -> deallocframe "r31_r30" "r30"
  SAssign (XOpd d) "=" (XCall "deallocframe" [XOpd b] ["raw"]) -> do { rd <- regOf d; rb <- regOf b; deallocframe rd rb }
  SWord "dealloc_return" -> deallocframe "r31_r30" "r30" >> effect KRet
  SAssign (XOpd d) "=" (XCall "dealloc_return" [XOpd b] ["raw"]) -> do
    rd <- regOf d
    rb <- regOf b
    deallocframe rd rb
    effect KRet
  -- the first approximations of division and square root, and how the
  -- library is to scale ("Disasm.ISA.Hexagon.Float")
  SAssign (XCall "," [XOpd d, XOpd e] []) "=" (XCall f as []) | f `elem` ["sfrecipa", "sfinvsqrta"] -> do
    vs <- mapM (fmap to32 . value Nothing) as
    (v, pe) <- case (f, vs) of
      ("sfrecipa", [a, b]) -> pure (F.recipa a b)
      ("sfinvsqrta", [a]) -> pure (F.invsqrta a)
      _ -> failM f
    rd <- regOf d
    re' <- regOf e
    writeReg rd (V32 v)
    writeReg re' (V8 pe)
  SAssign lhs op rhs -> assign lhs op rhs
  _ -> failM "statement"
  where
    named x = case x of
      XOpd n -> regOf n
      XId r -> pure (modelName r)
      _ -> failM "jump through"
    unconditional m = getE >>= \e -> case enCond e of
      Nothing -> m
      Just _ -> failM "conditional loop"

target :: X -> M Word64
target x = value Nothing x >>= \v -> case v of
  VK t -> pure (fromInteger (t .&. 0xFFFFFFFF))
  _ -> failM "target"

-- | @allocframe@: the return address and the frame pointer stored below
-- the stack pointer, the frame pointer there, the frame below it. (A
-- program could change FRAMEKEY, which these are xored with: Linux leaves
-- it 0.)
allocframe :: String -> X -> M ()
allocframe sp k = do
  v <- value Nothing k
  s <- to32 <$> readReg sp
  let fp = T.Bin Sub s (k32 8)
  ra <- readReg "r31_r30"
  store 64 fp ra
  writeReg "r30" (V32 fp)
  writeReg sp (V32 (T.Bin Sub fp (to32 v)))

-- | @deallocframe@: the return address and frame pointer back, the stack
-- pointer above them. A condition on it is the effect's own (the loads
-- are not made when it is false).
deallocframe :: String -> String -> M ()
deallocframe d b = do
  fp <- to32 <$> readReg b
  e <- getE
  case enCond e of
    Nothing -> do
      v <- load 64 False fp
      writeReg d v
      writeReg "r29" (V32 (T.Bin Add fp (k32 8)))
    Just _ -> do
      effect (KReg d (V64 (MemE fp)))
      effect (KReg "r29" (V32 (T.Bin Add fp (k32 8))))

store :: Int -> E -> V -> M ()
store bits a v = effect (KStore bits a v)

assign :: X -> String -> X -> M ()
assign lhs op rhs = case lhs of
  XCall m [a] [] | Just (bits, _) <- lookup m loads -> do
    addr <- address a
    v <- case (op, rhs) of
      ("=", XCall f [x] []) | f `elem` ["setbit", "clrbit"] -> do
        k <- value Nothing x >>= \v -> case v of { VK k -> pure k; _ -> failM f }
        old <- load bits False addr
        pure (bitOp f old k)
      ("=", _) -> value (Just bits) rhs
      _ -> do
        old <- load bits False addr
        new <- value Nothing rhs
        o <- binOp op
        pure (arith o old new)
    store bits addr v
  XHalf n h -> do
    r <- regOf n
    old <- to32 <$> readReg r
    v <- to32 <$> value Nothing rhs
    if op /= "=" then failM "half" else pure ()
    writeReg r (V32 (if h then T.Bin Or (T.Bin And old (k32 0xFFFF)) (Shift Shl v (k32 16))
                         else T.Bin Or (T.Bin And old (k32 0xFFFF0000)) (T.Bin And v (k32 0xFFFF))))
  _ -> do
    r <- case lhs of
      XOpd n -> regOf n
      XId n -> pure (modelName n)
      _ -> failM "destination"
    w <- maybe (failM ("register " ++ r)) pure (widthOfName r)
    case (op, rhs) of
      -- a fused multiply-add, rounded once; the last step of a product of
      -- doubles ("Disasm.ISA.Hexagon.Float")
      (o, XCall "sfmpy" [x, y] []) | o `elem` ["+=", "-="] -> do
        a <- value Nothing x
        b <- value Nothing y
        old <- readReg r
        writeReg r (V32 (F.fma32 (o == "-=") (to32 a) (to32 b) (to32 old)))
      (o, XCall "sfmpy" [x, y] ["lib"]) | o `elem` ["+=", "-="] -> do
        a <- value Nothing x
        b <- value Nothing y
        old <- readReg r
        writeReg r (V32 (F.fmaLib (o == "-=") (to32 a) (to32 b) (to32 old)))
      ("+=", XCall "sfmpy" [x, y, pu] ["scale"]) -> do
        a <- value Nothing x
        b <- value Nothing y
        p <- value Nothing pu
        old <- readReg r
        writeReg r (V32 (F.fmaScaled (to32 a) (to32 b) (to32 old) (to8 p)))
      ("+=", XCall "dfmpyhh" [x, y] []) -> do
        a <- value Nothing x
        b <- value Nothing y
        old <- readReg r
        writeReg r (V64 (F.dfmpyhh (to64 old) (to64 a) (to64 b)))
      _ -> plain r w
  where
    bitOp f old k0 = let k = k0 `mod` 32 in V32 (if f == "setbit" then T.Bin Or (to32 old) (k32 (2 ^ k))
                         else T.Bin And (to32 old) (k32 (0xFFFFFFFF - 2 ^ k)))
    plain r w = do
     v <- case rhs of
      -- a field of the register itself replaced
      XCall "insert" [src, wx, ox] [] | w == 32 -> do
        sv <- to32 <$> value Nothing src
        ks <- mapM (value Nothing) [wx, ox]
        old <- to32 <$> readReg r
        case ks of
          [VK wd, VK o] | wd >= 0, wd <= 32, o >= 0, o < 32 ->
            let m = 2 ^ wd - 1
            in pure (V32 (T.Bin Or (T.Bin And old (k32 (0xFFFFFFFF - m * 2 ^ o)))
                                   (Shift Shl (T.Bin And sv (k32 m)) (k32 o))))
          _ -> failM "insert"
      XCall "insert" [src, wx, ox] [] | w == 64 -> do
        sv <- to64 <$> value Nothing src
        ks <- mapM (value Nothing) [wx, ox]
        old <- to64 <$> readReg r
        case ks of
          [VK wd, VK o] | wd >= 0, wd <= 64, o >= 0, o < 64 ->
            let m = 2 ^ wd - 1
                full = 2 ^ (64 :: Integer) - 1
            in pure (V64 (T.Bin Or (T.Bin And old (cnst (full - (m * 2 ^ o) `mod` 2 ^ (64 :: Integer))))
                                   (Shift Shl (T.Bin And sv (cnst m)) (k32 o))))
          _ -> failM "insert"
      _ -> value (Just w) rhs
     v' <- if op == "=" then pure v else do
       o <- binOp op
       old <- readReg r
       pure (arith o old v)
     writeReg r v'

binOp :: String -> M BinOp
binOp o = maybe (failM ("operator " ++ o)) pure
  (lookup o [("+=", Add), ("-=", Sub), ("&=", And), ("|=", Or), ("^=", Xor)])

-- ---------------------------------------------------------------------------
-- A packet

-- | The packet an instruction holds ('Disasm.ISA.Hexagon.packetAt'), decoded
-- again from its words.
packetOf :: Instruction -> Maybe Packet
packetOf i = do
  let hs = insnRaw i
      ws = [ fromIntegral lo + fromIntegral hi * 0x10000 | (lo, hi) <- byTwo hs ] :: [Word32]
      at a = let k = (a - insnAddr i) `div` 4 in
        if a >= insnAddr i && (a - insnAddr i) `mod` 4 == 0 && k < fromIntegral (length ws) then Just (ws !! fromIntegral k) else Nothing
  p <- either (const Nothing) Just (decodePacket at (insnAddr i))
  if 4 * length (pkWords p) == insnUnits i then Just p else Nothing
  where
    byTwo (a : b : rest) = (a, b) : byTwo rest
    byTwo _ = []

-- | The instructions of a packet, run in order: each one's effects, or why
-- it is not lifted.
lifted :: Word64 -> [Word64] -> [Insn] -> [Either String [Eff]]
lifted pc cases insns = map (fmap fst) (pass final)
  where
    -- twice: the second time a .new reads what the whole packet writes
    final = case reverse [ new | Right (_, new) <- pass M.empty ] of
      new : _ -> new
      [] -> M.empty
    pass fin = go fin M.empty insns
      where
        go _ _ [] = []
        go f new (x : more) = case runOne f new x of
          Right (effs, new') -> Right (effs, new') : go f new' more
          Left why -> Left why : go f new more
    runOne fin new x
      | iOp x == A4_ext = Right ([], new)
      | otherwise = do
          let r = rowOf (iOp x)
          s <- maybe (Left ("text: " ++ rAsm r)) Right (parse (rAsm r))
          let env = Env (M.fromList (zip (map spName (rSpecs r)) (iVals x))) pc new fin Nothing [] cases
          ((), env') <- either (\m -> Left (rAsm r ++ ": " ++ m)) Right (runM (run s) env)
          pure (reverse (enEffs env'), enNew env')

liftPacket :: Instruction -> [Stmt]
liftPacket i = case packetOf i of
  Nothing -> [Todo ("not a packet at 0x" ++ showHex (insnAddr i) "") ReadsAny]
  Just p ->
    let insns = [ x | (_, s) <- pkWords p, x <- slotInsns s ]
        results = lifted (insnAddr i) [ fromInteger t | C.Field "case" t <- insnOps i ] insns
        -- (a jump by a table: its index, which this packet loads by)
        index = [ Set (r32 "index") (RegE (r32 (modelName rI)))
                | or [ True | C.Field "index" _ <- insnOps i ], Insn L4_loadri_rr [_, _, VReg rI, _] _ <- insns ]
        effs = concat [ es | Right es <- results ]
        todos = [ why | Left why <- results ]
        again k = [ fromInteger v | C.Field n v <- insnOps i, n == "again:" ++ k ]
        ends = [ (k, again k) | (k, True) <- [("lc0", pkLoop0 p), ("lc1", pkLoop1 p)] ]
        next = insnAddr i + fromIntegral (insnUnits i)
        reads = ReadsRegs (nub [ r | x <- insns, VReg n <- iVals x, Just r <- [someReg (modelName n)] ])
    in index ++ case todos of
         [] -> emit next effs ends
         why : _ -> Todo why reads : control next [ e | e <- effs, isBranch (efKind e) ]

someReg :: String -> Maybe SomeReg
someReg n = case widthOfName n of
  Just 8 -> Just (SomeReg (p8 n))
  Just 64 -> Just (SomeReg (r64 n))
  Just _ -> Just (SomeReg (r32 n))
  Nothing -> Nothing

isBranch :: K -> Bool
isBranch k = case k of { KJump _ -> True; KRet -> True; KCall _ -> True; KTail _ -> True; KSwitch _ -> True; _ -> False }

-- | The branches of a packet whose data could not be lifted, so that what
-- follows it is still found.
control :: Word64 -> [Eff] -> [Stmt]
control next bs = case bs of
  [] -> []
  Eff (Just c) (KJump t) : more -> IfGoto c t : control next more
  Eff Nothing (KJump t) : _ -> [Goto t]
  Eff Nothing KRet : _ -> [Ret]
  Eff Nothing (KTail e) : _ -> [Call e std [] [], Ret]
  Eff Nothing (KSwitch ts) : _ -> [Switch (RegE (r32 "index")) ts]
  Eff Nothing (KCall e) : more -> Call e std [] [] : control next more
  Eff (Just c) k : more -> [IfGoto (notB c) next] ++ control next [Eff Nothing k] ++ more'
    where more' = if null more then [] else [Todo "more after a conditional branch" ReadsAny]
  _ : more -> control next more

-- | Temporaries: how many of each width are taken.
data Temps = Temps { t1, t8, t32, t64 :: Int }

-- | The statements of a packet's effects (see the module header): values
-- that what is written before them would change, in temporaries; the
-- stores; the register writes; what runs only under a condition; the
-- branches; the loop ends.
emit :: Word64 -> [Eff] -> [(String, [Word64])] -> [Stmt]
emit next effs ends =
  let -- a register written twice: the last value has the first in it
      regs = lastOf [ (r, v) | Eff Nothing (KReg r v) <- effs ]
      lastOf xs = [ x | (k, x@(r, _)) <- zip [0 :: Int ..] xs, r `notElem` [ r' | (r', _) <- drop (k + 1) xs ] ]
      branches = [ e | e@(Eff c k) <- effs, isBranch k, isJump k || isNothing' c ]
      guarded0 = [ e | e@(Eff (Just _) k) <- effs, not (isJump k) ]
      -- conditional stores beside a branch, a loop end, what runs under
      -- another condition, or a load after them in the packet (which reads
      -- what they store, so they come before the register writes), or a
      -- store after them without a condition (which may be to the same
      -- place, and is the last there): each
      -- stores what is there unless its condition holds (no jump around
      -- them inside a packet)
      gStores = [ e | e@(Eff _ (KStore {})) <- guarded0 ]
      gOthers = [ e | e@(Eff _ k) <- guarded0, not (isStore k) ]
      asStores = not (null gStores)
                 && (not (null branches) || not (null ends) || not (null gOthers) || length (nub [ c | Eff c _ <- gStores ]) > 1
                     || not (null afterStore)
                     || or [ True | Eff Nothing (KStore {}) <- dropWhile (isNothing' . efCond) [ e | e@(Eff _ k) <- effs, isStore k ] ])
      -- (in the packet's order)
      stores = [ (n, a, maybe v (\g -> select g (wordOf n v) (loadV n a)) c) | Eff c (KStore n a v) <- effs, asStores || isNothing' c ]
      guarded = if asStores then gOthers else guarded0
      wordOf n v = if n == 64 then sized 64 v else sized 32 v
      loadV n a = case n of
        8 -> V32 (ZExt (MemE a :: Expr 'W8))
        16 -> V32 (ZExt (MemE a :: Expr 'W16))
        64 -> V64 (MemE a)
        _ -> V32 (MemE a)
      overl = concatMap (rmOverlaps regModel)
      wU = overl (map fst regs)
      wAll = wU ++ overl [ r | Eff _ (KReg r _) <- guarded ]
      stored = not (null stores) || or [ True | Eff _ (KStore {}) <- guarded ]
      -- the register writes in order: a value in a temporary if a write
      -- before it changes what it reads, or if it loads and a store comes
      -- first. The memory operations of a packet run in slot order, slot 1
      -- (the first) before slot 0: a load after a store in the packet
      -- reads what it stored (qemu-hexagon so, and clang relies on it), so
      -- its temporary is taken after the stores.
      afterStore = [ r | (k, Eff Nothing (KReg r v)) <- zip [0 :: Int ..] effs, mem v
                       , or [ True | Eff _ (KStore {}) <- take k effs ] ]
      writes ts _ [] = Right ([], [], [], ts)
      writes ts w ((r, v) : more) = do
        let lateLoad = mem v && r `elem` afterStore
        (pre, v', ts') <- if touches w v || (stored && mem v) then hold ts v else Right ([], v, ts)
        (pres, posts, sets, ts'') <- writes ts' (w ++ rmOverlaps regModel r) more
        pure (if lateLoad then (pres, pre ++ posts, set r v' : sets, ts'') else (pre ++ pres, posts, set r v' : sets, ts''))
      -- what runs under the condition, after all of that (a load is not
      -- moved out of it)
      guards ts _ [] = Right ([], [], ts)
      guards ts w (Eff _ k : more) = case k of
        KReg r v -> do
          (pre, v', ts') <- keep ts w v
          (pres, ss, ts'') <- guards ts' (w ++ rmOverlaps regModel r) more
          pure (pre ++ pres, set r v' : ss, ts'')
        KStore n a v -> do
          (pa, a', ts1) <- keep ts w (V32 a)
          (pv, v', ts2) <- keep ts1 w v
          (pres, ss, ts3) <- guards ts2 w more
          pure (pa ++ pv ++ pres, storeStmt n (to32 a') v' : ss, ts3)
        _ -> guards ts w more
      keep ts w v
        | not (touches w v) = Right ([], v, ts)
        | mem v = Left "a conditional load of what the packet writes"
        | otherwise = hold ts v
      -- conditions and targets, read after every write
      late ts [] = Right ([], [], ts)
      late ts (Eff c k : more) = do
        (pc, c', ts1) <- case c of
          Just b | touches wAll (VB b) -> do { (p, b', t) <- hold ts (VB b); pure (p, Just (cond b'), t) }
          _ -> Right ([], c, ts)
        (pk, k', ts2) <- case k of
          KCall e | touches wAll (V32 e) -> do { (p, e', t) <- hold ts1 (V32 e); pure (p, KCall (to32 e'), t) }
          KTail e | touches wAll (V32 e) -> do { (p, e', t) <- hold ts1 (V32 e); pure (p, KTail (to32 e'), t) }
          _ -> Right ([], k, ts1)
        (pres, rest, ts3) <- late ts2 more
        pure (pc ++ pk ++ pres, Eff c' k' : rest, ts3)
      built = do
        (preR, postR, sets, ts1) <- writes (Temps 0 0 0 0) [] regs
        (preG, gss, ts2) <- guards ts1 wU guarded
        (preB, branches', ts3) <- late ts2 branches
        -- the condition once, and the targets of what branches under it
        (preC, gcond, ts4) <- case guarded of
          Eff (Just g) _ : _ | touches wAll (VB g) -> do { (p, b', t) <- hold ts3 (VB g); pure (p, Just (cond b'), t) }
          Eff c _ : _ -> Right ([], c, ts3)
          [] -> Right ([], Nothing, ts3)
        (preT, gks, ts5) <- late ts4 [ Eff Nothing k | Eff _ k <- guarded ]
        if fits ts5 then Right () else Left "a packet with too many values to keep"
        let same = and [ efCond e == efCond e0 | e0 : _ <- [guarded], e <- guarded ]
        if same then Right () else Left "a packet with two conditions"
        tail' <- finish next branches' [ (gcond, k) | Eff _ k <- gks ] gss ends
        pure (preR ++ preG ++ preB ++ preC ++ preT ++ [ storeStmt n a v | (n, a, v) <- stores ] ++ postR ++ sets ++ tail')
  in either (\why -> Todo why ReadsAny : control next branches) id built
  where
    isJump k = case k of { KJump _ -> True; _ -> False }
    isStore k = case k of { KStore {} -> True; _ -> False }
    isNothing' = maybe True (const False)
    fits (Temps a b c d) = a <= 4 && b <= 8 && c <= 16 && d <= 8

-- | After the writes: the branches, what runs only under a condition (its
-- statements given), and the loop ends.
finish :: Word64 -> [Eff] -> [(Maybe B, K)] -> [Stmt] -> [(String, [Word64])] -> Either String [Stmt]
finish next branches guarded gss ends = case guarded of
  [] | null ends -> Right (control next branches)
     | null branches -> Right (loopEnds next ends)
     | otherwise -> Left "a packet with a branch and a loop end"
  (Just g, _) : _
    | not (null ends) -> Left "a packet with a condition and a loop end"
    | all ((== Just g) . fst) guarded ->
        let bs = [ k | (_, k) <- guarded, isBranch k ]
        in case (branches, bs) of
             ([], _) | length bs <= 1 -> Right (IfGoto (notB g) next : gss ++ control next [ Eff Nothing k | k <- bs ])
             ([Eff Nothing (KJump t)], []) -> Right (IfGoto (notB g) t : gss ++ [Goto t])
             (_, [b]) | null gss -> Right (control next branches ++ [IfGoto (notB g) next] ++ control next [Eff Nothing b])
             _ -> Left "a packet with conditional stores and branches"
  _ -> Left "a packet with two conditions"

loopEnds :: Word64 -> [(String, [Word64])] -> [Stmt]
loopEnds next ends = case ends of
  [("lc0", [s])] -> one lc0 s
  [("lc1", [s])] -> one lc1 s
  [("lc0", [s0]), ("lc1", [s1])] ->
    let t = reg "tmp1_0" :: Reg 'W1
    in [ Set t (Rel UGt (RegE lc0) (k32 1)), Set lc0 (Sel (RegE t) (T.Bin Sub (RegE lc0) (k32 1)) (RegE lc0))
       , IfGoto (RegE t) s0 ] ++ one lc1 s1
  _ -> [Todo "the end of a hardware loop whose start is not known" ReadsAny]
  where
    lc0 = r32 "lc0"
    lc1 = r32 "lc1"
    one lc s = [IfGoto (Rel ULe (RegE lc) (k32 1)) next, Set lc (T.Bin Sub (RegE lc) (k32 1)), Goto s]

-- | A value into a new temporary of its width.
hold :: Temps -> V -> Either String ([Stmt], V, Temps)
hold ts v = Right $ case v of
  VB b -> let r = reg ("tmp1_" ++ show (t1 ts)) :: Reg 'W1 in ([Set r b], VB (RegE r), ts { t1 = t1 ts + 1 })
  V8 e -> let r = p8 ("tmp8_" ++ show (t8 ts)) in ([Set r e], V8 (RegE r), ts { t8 = t8 ts + 1 })
  V64 e -> let r = r64 ("tmp64_" ++ show (t64 ts)) in ([Set r e], V64 (RegE r), ts { t64 = t64 ts + 1 })
  VK _ -> ([], v, ts)
  _ -> let r = r32 ("tmp32_" ++ show (t32 ts)) in ([Set r (to32 v)], V32 (RegE r), ts { t32 = t32 ts + 1 })

set :: String -> V -> Stmt
set r v = case widthOfName r of
  Just 8 -> Set (p8 r) (to8 v)
  Just 64 -> Set (r64 r) (to64 v)
  _ -> Set (r32 r) (to32 v)

storeStmt :: Int -> E -> V -> Stmt
storeStmt n a v = case n of
  8 -> Store a (case v of { VK k -> cnst k; _ -> Trunc (to32 v) } :: Expr 'W8)
  16 -> Store a (to16 v)
  64 -> Store a (to64 v)
  _ -> Store a (to32 v)

-- | What a value reads.
readsOf :: V -> [String]
readsOf v = map someName $ case v of
  VB e -> regsOf e
  V8 e -> regsOf e
  V16 e -> regsOf e
  V32 e -> regsOf e
  V64 e -> regsOf e
  VK _ -> []

touches :: [String] -> V -> Bool
touches w v = any (`elem` w) (readsOf v)

mem :: V -> Bool
mem v = case v of
  VB e -> hasMem e
  V8 e -> hasMem e
  V16 e -> hasMem e
  V32 e -> hasMem e
  V64 e -> hasMem e
  VK _ -> False
