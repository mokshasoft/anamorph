-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Where a jump table ends. A table has no length, so a decoder reads
-- entries for as long as they look like code addresses: past the end of
-- the table, into the next one or a table of functions. The entries that
-- do not belong to it are the ones the bounds check in front of the jump
-- never lets through.
--
-- 'functionCode' cuts them off before anything else looks at the function:
-- they are other code, with another stack frame and other registers.
module Disasm.Decompile.Tables
  ( functionCode
  , boundSwitches
  , boundKept
  ) where

import qualified Anamorph.Flow.Bound as A
import           Data.Bits ((.&.), (.|.), testBit, xor)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core (Image, Isa, Semantics(semLift, semRegs))
import           Disasm.Decompile.Bridge (blocksFrom, blockU)
import           Disasm.Decompile.CFG
  ( Block
  , BlockOf(bStart, bStmts, bTerm)
  , Cases(Cases, caseArms)
  , TBlock
  , Term(TFall, TGoto, TIf, TSwitch)
  , TTerm(TTSwitch)
  , functionBlocks
  , lowerBlock
  )
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  , liveCfgA
  , predMap
  , pruneUnreachable
  )
import           Disasm.Decompile.Propagate (selectRegisters)
import           Disasm.IR
  ( BinOp(Add, And, Or, Sub, Xor)
  , Expr(Bin, Const, MemE, RegE, Sel, Un)
  , RegModel
  , Stmt(Comment, Intrinsic, Set, Store)
  , UnOp(SExt16, SExt32, SExt8)
  , bitsOf
  , rmOverlaps
  , simplifyE
  )
import           Disasm.IR.Eval (evalE, initSt)

-- | The blocks of the function at an address, as every pass takes them.
functionCode :: Isa -> Semantics -> S.Set Word64 -> Image -> Word64 -> [TBlock]
functionCode isa sem funcs img entry =
  selectRegisters rm entry (cut (functionBlocks isa rm (semLift sem) funcs img entry))
  where
    rm = semRegs sem
    -- (what is cut off may have jumped to a switch that is left)
    -- (where the function's code ends: part of the lifting, as the decoder
    -- is, before the IR the passes are proved on; not checked)
    cut bs = let bs' = pruneUnreachable entry (proposed rm entry bs)
             in if length bs' == length bs then bs' else cut bs'

-- | Drop the cases of a jump table that the index can never have, as
-- 'proposed' finds them, where Anamorph.Flow.Bound, extracted from the Agda
-- where it is proved (formal/Anamorph/Flow/Bound.agda, plan 0.16), checks
-- that the index cannot have them there: too wide for its bits, or every
-- way in tests it, with what the blocks set substituted, to go elsewhere.
-- A key the check does not see so is kept.
boundSwitches :: RegModel -> Word64 -> [TBlock] -> [TBlock]
boundSwitches rm entry bs =
  blocksFrom bs (A.boundStep (liveCfgA plain) (toInteger entry) (boundKept rm entry bs) (map blockU bs))
  where
    -- (the check reads only the registers' overlaps and the machine)
    plain = LiveCfg { lcRm = rm, lcSigs = [], lcAll = S.empty, lcAtRet = const S.empty, lcCallRd = const S.empty
                    , lcResults = \_ _ -> [], lcUnit = 8 }

-- | What each switch keeps, by its block (the analysis's: the step drops
-- only cases it proves no path takes, formal/Anamorph/Flow/Bound.agda).
boundKept :: RegModel -> Word64 -> [TBlock] -> M.Map Integer [Integer]
boundKept rm entry bs = M.fromList [ (toInteger (bStart b), concatMap fst (caseArms cs)) | b <- proposed rm entry bs, TTSwitch _ cs <- [bTerm b] ]

-- | The cases of a jump table that the index can never have (a switch
-- on @x & 7@ needs no bounds check), and those that no path into the switch
-- lets through. A path is the block before it, which ends in a condition, and
-- jumps from there. Both blocks are run on symbols, so that it does not
-- matter where the index is kept or how it is compared; then the condition
-- is asked about each case.
proposed :: RegModel -> Word64 -> [TBlock] -> [TBlock]
proposed rm entry bs = map trim bs
  where
    preds = predMap bs
    byA   = M.fromList [ (bStart b, lowerBlock b) | b <- bs ]
    trim b = case bTerm b of
      TTSwitch e (Cases arms Nothing)
        ->
            let paths = enters (3 :: Int) (lowerBlock b) (bStart b) <$$> into (bStart b)
                (m, v) = maybe (0, 0) knownBits (indexOf (lowerBlock b))
                taken k = k .&. m == v && maybe True (any ($ k)) paths
            in b { bTerm = TTSwitch e (Cases [ (ks', t) | (ks, t) <- arms, let ks' = filter taken ks, not (null ks') ] Nothing) }
      _ -> b
    f <$$> ps = map f <$> ps
    indexOf sw = case bTerm sw of
      TSwitch e _ -> Just (value (foldl (run rm) start (bStmts sw)) e)
      _           -> Nothing
    -- the blocks before one, if they are the only way in (the caller is
    -- another)
    into s = if s == entry then Nothing else M.lookup s preds
    -- may the switch see the index k, coming to address s from block p?
    enters d sw s p k = case M.lookup p byA of
      Just pb -> case bTerm pb of
        TIf c t n | t /= n -> case passes rm pb c sw k of
          Just (Just v) -> v == (t == s)
          Just Nothing  -> True
          Nothing       -> False
        TGoto _ | null (bStmts pb), d > 0 -> further
        TFall _ | null (bStmts pb), d > 0 -> further
        _ -> True
        where further = maybe True (any (\q -> enters (d - 1) sw p q k)) (into p)
      Nothing -> True

-- | The condition at the end of a block, when the switch after it has this
-- index, if that decides it; nothing at all when it cannot have the index.
passes :: RegModel -> Block -> Expr -> Block -> Integer -> Maybe (Maybe Bool)
passes rm guard c sw = case bTerm sw of
  TSwitch e _ ->
    let st    = foldl (run rm) start (bStmts guard)
        cond  = value st c
        index = value (foldl (run rm) st (bStmts sw)) e
    in \k -> case index of
         Const i | i /= k -> Nothing
                 | otherwise -> Just (decided cond)
         _ -> Just (decided (put index (Const k) cond))
  _ -> const (Just Nothing)
  where
    put old new x
      | x == old  = new
      | otherwise = case x of
          Bin op a b -> Bin op (put old new a) (put old new b)
          Un op a    -> Un op (put old new a)
          Sel p a b  -> Sel (put old new p) (put old new a) (put old new b)
          _          -> x
    decided x = case knownBits x of
      (m, v) | m == allBits -> Just (v /= 0)
      _                     -> Nothing

allBits :: Integer
allBits = 2 ^ (64 :: Int) - 1

-- | The bits of a value that are the same whatever the registers hold, and
-- what they are (0 where not known).
knownBits :: Expr -> (Integer, Integer)
knownBits e = case e of
  Const k     -> (allBits, k .&. allBits)
  Bin And a b -> both a b (\(m, v) (n, w) -> ((m .&. n) .|. (m .&. off v) .|. (n .&. off w), v .&. w))
  Bin Or a b  -> both a b (\(m, v) (n, w) -> ((m .&. n) .|. v .|. w, v .|. w))
  Bin Xor a b -> both a b (\(m, v) (n, w) -> (m .&. n, (v `xor` w) .&. m .&. n))
  Bin Add a b -> both a b (carried (+))
  Bin Sub a b -> both a b (carried (-))
  Un op a | Just n <- lookup op [(SExt8, 8), (SExt16, 16), (SExt32, 32)], (m, v) <- knownBits a, low m >= (n :: Int) -> worth (Un op (Const v))
          | (m, v) <- knownBits a, m == allBits -> worth (Un op (Const v))
  Bin op a b | (m, v) <- knownBits a, (n, w) <- knownBits b, m == allBits, n == allBits -> worth (Bin op (Const v) (Const w))
  _ -> narrow
  where
    both a b f = f (knownBits a) (knownBits b)
    off v  = allBits - v
    low m  = length (takeWhile (testBit m) [0 .. 63])
    -- (a carry goes up: the sum's low bits are known as far as both are)
    carried f (m, v) (n, w) = let k = 2 ^ min (low m) (low n) - 1 in (k, f v w .&. k)
    worth x = maybe narrow (\v -> (allBits, v .&. allBits)) (evalE (initSt (const 0) (const 0)) x)
    narrow  = (allBits - (2 ^ bitsOf e - 1), 0)

-- | What straight-line code has computed: registers and memory, in terms of
-- names for what was there before. A register or place that is not in it
-- has a name made from its own and from when it may last have changed:
-- @lost@ for registers (a call, 0 if never), @age@ for memory.
data State = State
  { regs   :: !(M.Map String Expr)
  , memory :: ![((Expr, Int), Expr)]
  , age    :: !Int
  , lost   :: !Int
  }

start :: State
start = State M.empty [] 0 0

run :: RegModel -> State -> Stmt -> State
run rm st s = case s of
  Set r e ->
    let new   = age st + 1
        parts = M.fromList [ (r', RegE (r' ++ "#" ++ show new)) | r' <- rmOverlaps rm r, r' /= r ]
    in (loads st e) { regs = M.insert r (named new (value st e)) (M.union parts (regs st)), age = new }
  Store a n e ->
    let at = value st a
    in st { memory = ((at, n), value st e) : [ m | m@(place, _) <- memory (loads st e), place `apart` (at, n) ], age = age st + 1 }
  Intrinsic _ -> st
  Comment _   -> st
  _           -> State M.empty [] (age st + 1) (age st + 1)
  where
    -- (values that are used twice per step grow without end)
    named new e | size e > 200 = RegE ("value#" ++ show new)
                | otherwise    = e
    size :: Expr -> Int
    size e = case e of
      Bin _ a b -> 1 + size a + size b
      Un _ a    -> 1 + size a
      Sel c a b -> 1 + size c + size a + size b
      _         -> 1

-- | The places an expression reads, remembered: they hold the same until
-- something is stored there.
loads :: State -> Expr -> State
loads st e = case e of
  MemE a n  -> let st' = loads st a; at = (value st a, n)
               in case lookup at (memory st') of
                    Just _  -> st'
                    Nothing -> st' { memory = (at, value st' e) : memory st' }
  Bin _ a b -> loads (loads st a) b
  Un _ a    -> loads st a
  Sel c a b -> loads (loads (loads st c) a) b
  _         -> st

value :: State -> Expr -> Expr
value st = simplifyE . go
  where
    go e = case e of
      RegE r    -> M.findWithDefault (RegE (if lost st == 0 then r else r ++ "#" ++ show (lost st))) r (regs st)
      MemE a n  -> let at = (simplifyE (go a), n) in case lookup at (memory st) of
                     Just v  -> v
                     Nothing -> RegE ("memory#" ++ show (age st) ++ show at)
      Bin op a b -> Bin op (go a) (go b)
      Un op a    -> Un op (go a)
      Sel c a b  -> Sel (go c) (go a) (go b)
      _          -> e

-- | Two places that share nothing: from one base, far enough apart. (In
-- bytes, which is more than enough where a unit has 16 bits.)
apart :: (Expr, Int) -> (Expr, Int) -> Bool
apart (a, n) (b, m) = case (based a, based b) of
  ((x, i), (y, j)) -> x == y && (i + toInteger (n `div` 8) <= j || j + toInteger (m `div` 8) <= i)
  where
    based e = case e of
      Const k             -> (Const 0, k)
      Bin Add x (Const k) -> (x, signed k)
      Bin Sub x (Const k) -> (x, negate (signed k))
      _                   -> (e, 0)
    signed k = if k >= 2 ^ (63 :: Int) then k - 2 ^ (64 :: Int) else k
