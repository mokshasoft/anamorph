-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Lifting a whole function and cutting it into basic blocks.
module Disasm.Decompile.CFG
  ( Term(..)
  , Block(..)
  , liftFunction
  , toBlocks
  , functionBlocks
  , succsOf
  , targetOf
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)

import Disasm.Core
import Disasm.IR

data Term
  = TRet   ![(String, Expr)]    -- ^ return; the returned values (filled in later)
  | TFall  !Word64              -- ^ fall through to addr
  | TGoto  !Word64
  | TIf    !Expr !Word64 !Word64   -- ^ cond, taken target, fallthrough
  | TSwitch !Expr ![Word64]     -- ^ jump table: index, target per index
  | TEnd                        -- ^ lifting stopped here (unknown continuation)
  deriving (Eq, Show)

data Block = Block
  { bStart :: !Word64
  , bStmts :: ![Stmt]
  , bTerm  :: !Term
  } deriving (Eq, Show)

succsOf :: Term -> [Word64]
succsOf (TFall n)     = [n]
succsOf (TGoto t)     = [t]
succsOf (TIf _ t n)   = [t, n]
succsOf (TSwitch _ ts) = ts
succsOf _             = []

targetOf :: Stmt -> [Word64]
targetOf (Goto t)      = [t]
targetOf (IfGoto _ t)  = [t]
targetOf (Switch _ ts) = ts
targetOf _             = []

-- | Lift and cut into blocks, in one step.
functionBlocks :: Isa -> (Instruction -> [Stmt]) -> S.Set Word64 -> Image -> Word64 -> [Block]
functionBlocks isa lift funcs img entry = toBlocks entry (liftFunction isa lift funcs img entry)

-- | Decode + lift from the entry by following control flow: every
-- fallthrough and every branch/jump-table target at or after the entry is
-- decoded (recursive descent), so code is only lifted when something
-- reaches it -- jump-table data is never decoded, and code between a table
-- and its first case is still found when a branch goes there.
--
-- @funcs@ are known function entries (direct call targets): an
-- unconditional jump to one of them is a tail call, lifted as a call
-- followed by a return, and is not followed. Any other target is code of
-- this function wherever it lies: compilers share tails between functions
-- (gcc's common "return -1" stub before the entry), and lifting a shared
-- tail into each function that branches to it keeps its meaning.
liftFunction :: Isa -> (Instruction -> [Stmt]) -> S.Set Word64 -> Image -> Word64 -> [(Word64, [Stmt])]
liftFunction isa liftInsn funcs img entry =
  -- the entry's code first (passes start at the first block), then any
  -- shared tail lifted from before the entry, each in address order
  let (before, from) = span ((< entry) . fst) (M.toAscList (go M.empty [entry]))
  in from ++ before
  where
    limit = entry + 0x10000
    lower = entry - min entry 0x10000
    go done [] = done
    go done (a : work)
      | a `M.member` done || a < lower || a >= limit || M.size done > 4000 = go done work
      | otherwise = case isaDecode isa img a of
          Left _ -> go done work
          Right insn ->
            let ss   = concatMap tailCall (liftInsn insn)
                next = a + fromIntegral (max 1 (insnUnits insn))
                tgts = [ t | s <- ss, t <- targetOf s ]
                more = tgts ++ [ next | not (any isTerm ss) ]
            in go (insertSplit a (insnUnits insn) ss done) (more ++ work)
    -- an instruction that loops on itself (x86 rep movs: test rcx, one
    -- step, back to the start) branches in the middle of its statements;
    -- the part after the branch becomes its own block at a synthetic
    -- address inside the instruction (no instruction starts there)
    insertSplit a units ss done = case break isTermS ss of
      (pre, t@(IfGoto _ _) : post@(_ : _)) | units >= 2 ->
        M.insert (a + 1) post (M.insert a (pre ++ [t]) done)
      _ -> M.insert a ss done
    tailCall (Goto t) | t /= entry, t `S.member` funcs = [Call (Const (toInteger t)) [] [] [], Ret]
    tailCall s = [s]
    isTerm Ret          = True
    isTerm (Goto _)     = True
    isTerm (Switch _ _) = True
    isTerm _            = False

toBlocks :: Word64 -> [(Word64, [Stmt])] -> [Block]
toBlocks entry insns = map outside (build leaders insns)
  where
    addrs    = map fst insns
    nextOf   = M.fromList (zip addrs (drop 1 addrs ++ [0]))
    allTgts  = S.fromList (concatMap (concatMap targetOf . snd) insns)
    afterTerm = S.fromList
      [ nextA | ((_, ss), Just nextA) <- zip insns (map (`M.lookup` nextOf) addrs)
              , any isTermS ss ]
    leaders  = S.insert entry (S.union allTgts afterTerm)
    starts   = S.fromList addrs
    -- a jump out of the lifted code (to shared code before the entry, or
    -- past what was lifted) is a tail call
    outside b = case bTerm b of
      TGoto t | not (t `S.member` starts) ->
        b { bStmts = bStmts b ++ [Call (Const (toInteger t)) [] [] []], bTerm = TRet [] }
      _ -> b

isTermS :: Stmt -> Bool
isTermS s = case s of
  Ret        -> True
  Goto _     -> True
  IfGoto _ _ -> True
  Switch _ _ -> True
  _          -> False

build :: S.Set Word64 -> [(Word64, [Stmt])] -> [Block]
build leaders = goList
  where
    goList [] = []
    goList ((a, ss):rest) = blk : goList rest'
      where (blk, rest') = oneBlock a ss rest
    oneBlock a ss rest =
      let (effects, term, rest') = consume ss rest
      in (Block a effects term, rest')

    consume ss rest =
      case break isTermS ss of
        (eff, t : _) -> (eff, mkTerm t (nextAddr rest), rest)
        (eff, [])    ->
          case rest of
            ((a2, ss2):more)
              | a2 `S.member` leaders -> (eff, TFall a2, rest)  -- next is a leader: stop
              | otherwise ->
                  let (eff2, term2, rest2) = consume ss2 more
                  in (eff ++ eff2, term2, rest2)
            [] -> (eff, TEnd, [])
    nextAddr ((a2,_):_) = Just a2
    nextAddr []         = Nothing

mkTerm :: Stmt -> Maybe Word64 -> Term
mkTerm Ret           _       = TRet []
mkTerm (Goto t)      _       = TGoto t
mkTerm (Switch e ts) _       = TSwitch e ts
mkTerm (IfGoto c t) (Just n) = TIf c t n
mkTerm (IfGoto c t)  Nothing = TIf c t t
mkTerm _             (Just n)= TFall n
mkTerm _             Nothing = TEnd
