-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes #-}
-- | One variable per pointer.
--
-- A register holds one thing after another: a pointer to a channel, then
-- one to a buffer, then a count. As one C variable it can have no type.
-- 'splitPointers' gives each pointer a variable of its own: the
-- definitions that reach a common use, with those uses (a web), are one
-- value. The first keeps the register's name, the others are @XAR4_2@,
-- @XAR4_3@.
--
-- What is no pointer stays together under one name: a sum built up in a
-- register reads better as one variable. But not with a parameter: what the
-- function was given keeps the register's name, and another value put there
-- later has its own, or naming the parameter would name that too.
--
-- It runs last, on the finished graph: from here on a name is only what
-- the C reads and writes, and no pass asks the register model about it.
--
-- Which definitions are one web, and the names, are worked out here; the
-- renaming is Anamorph.Flow.Webs, extracted from the Agda where it is
-- proved (formal/Anamorph/Flow/Webs/): given the name of each definition,
-- it renames each read by what holds it there, and checks that every read
-- finds one name. Where that fails the function keeps its names.
module Disasm.Decompile.Webs
  ( splitPointers
  , splitPointersB
  , pointerParams
  ) where

import qualified Anamorph.Flow.Model as AM
import qualified Anamorph.Flow.Pipeline as PL
import qualified Anamorph.Flow.Webs as W
import qualified Anamorph.IR.Expr as UE
import qualified Anamorph.IR.Stmt as U
import           Data.List (sortOn)
import qualified Data.List as List
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.Access (pointerOf, universeE)
import           Disasm.Decompile.Bridge (blockB, blockU, convB, exprB, someRegU)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , mapTTerm
  , ttermExprs
  )
import           Disasm.IR (RegModel(rmPointerArgs, rmRegs, rmSP), callClobbers)
import qualified Disasm.IR as L
import qualified Disasm.IR.Lower as Lo
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, Sub)
  , Expr(Bin, Const, RegE, Trunc, ZExt)
  , Reg(Reg, regName, regW)
  , Res(Res)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Set, Store)
  , mapExpr
  , mapStmtExprs
  , regsOf
  , resVar
  , someName
  , stmtExprs
  )

-- | Where a value comes from: the function's entry, or a statement.
data Def = Entry | At !Word64 !Int
  deriving (Eq, Ord)

type Reach = M.Map String (S.Set Def)

-- | Split the variables that the predicate allows (of an address's width).
-- The next argument says which parameters of a function are pointers, the
-- one after what a call reads besides its arguments, by its target (the
-- frame's slots, for an indirect call). With the blocks come the names
-- that are pointers, in all of their uses: only those can have a pointer's
-- type. Split only where the function's returns give its results (check
-- (1), 'Anamorph.Flow.Rets', the theorem's premise): else as it was.
splitPointers :: RegModel -> Int -> (String -> Bool) -> (Word64 -> String -> Bool) -> (SomeExpr -> [SomeReg]) -> Word64 -> Bool -> [TBlock] -> ([TBlock], S.Set String)
splitPointers rm unitBits may callee callRd entry kept bs = (bs', ps')
  where (bs', ps', _) = splitPointersB rm unitBits [] may callee callRd entry [] (\wc us -> if kept then W.webs wc us else Nothing) bs

-- | 'splitPointers', given the function's parameters, with the names given in place of others and theirs:
-- a definition gets one only where they list it (Anamorph.Flow.Model's
-- guardDef), and the width check sees each at its own's width
-- (formal/Anamorph/Flow/Model/Widths.agda).
splitPointersB :: RegModel -> Int -> [String] -> (String -> Bool) -> (Word64 -> String -> Bool) -> (SomeExpr -> [SomeReg]) -> Word64
               -> [(Integer, [UE.Reg])] -> (W.WebCfg -> [U.Block] -> Maybe [U.Block]) -> [TBlock] -> ([TBlock], S.Set String, [(String, String)])
splitPointersB rm unitBits params may callee callRd entry sigs try bs = case m of
  Just _  -> (bs', ps, bases)
  -- (what the check refuses with the parameters' names it may take without)
  Nothing | not (null params) -> splitPointersB rm unitBits [] may callee callRd entry sigs try bs
          | otherwise -> (bs', whole, [])
  where
    -- the step, guarded (formal/Anamorph/Flow/Pipeline.agda's websTry);
    -- its blocks, or the blocks as they were (orKeep)
    m   = try cfg (map blockU bs)
    bs' = map blockB (PL.orKeep (map blockU bs) m)
    (_, ps, whole, _, defName, bases) = webs rm unitBits params may callee entry bs
    cfg = W.MkWebCfg
      { W.wcDef    = AM.guardDef bases (\a i v -> defName (fromInteger a) (fromInteger i) v)
      , W.wcClob   = callClobbers rm . convB
      , W.wcRegs   = map someRegU (M.elems (rmRegs rm) ++ sp0Of)
      , W.wcCallRd = map someRegU . callRd . exprB
      , W.wcEntry  = toInteger entry
      , W.wcSigs   = sigs
      }
    -- and sp0, which a function jumped to is given too (what
    -- leaves the function is seen at every name it is given)
    sp0Of = [ SomeReg (Reg "sp0" (regW r)) | Just n <- [rmSP rm], Just (SomeReg r) <- [M.lookup n (rmRegs rm)] ]

-- | The registers a function takes pointers in, as far as it shows itself;
-- and those it hands on, each with the function and register it goes to.
pointerParams :: RegModel -> Int -> (String -> Bool) -> Word64 -> [TBlock] -> (S.Set String, [(String, (Word64, String))])
pointerParams rm unitBits may entry bs = let (_, _, _, ps, _, _) = webs rm unitBits [] may (\_ _ -> False) entry bs in ps

-- (With the variables that are pointers as they were, all their webs, and
-- the name each definition gets, by its block and statement.)
webs :: RegModel -> Int -> [String] -> (String -> Bool) -> (Word64 -> String -> Bool) -> Word64 -> [TBlock]
     -> ([TBlock], S.Set String, S.Set String, (S.Set String, [(String, (Word64, String))]), Word64 -> Int -> String -> String, [(String, String)])
webs rm unitBits params may callee entry bs0 =
  ( map renamed bs, S.map (\w@(v, _) -> M.findWithDefault v w nameOf) pointers
  , S.fromList [ v | (v, ws) <- M.toList joined, all (\w -> (v, S.findMin w) `S.member` pointers) ws ]
  , (atEntry pointers, handedOn)
  , \a i v -> if v `S.member` vars then name v (At a i) else v
  , [ (n, v) | ((v, _), n) <- M.toList nameOf, n /= v ] )
  where
    accessed e = [ r | L.MemE a n <- universeE (L.simplifyE e), Just r <- [pointerOf rm unitBits a n] ]
    -- (a saved register restored unchanged is no statement)
    bs = [ b { bStmts = filter (not . toItself) (bStmts b) } | b <- bs0 ]
    toItself s = case s of { Set r (RegE x) -> regName r == regName x; _ -> False }
    vars = S.filter (\v -> may v || v `elem` params) (S.fromList [ v | b <- bs, v <- blockNames b ])
    known = S.fromList [ v | b <- bs, v <- blockNames b ]
    reach0 = M.fromSet (const (S.singleton Entry)) vars
    reachAt = fixpoint (M.singleton entry reach0) [entry]
    byAddr = M.fromList [ (bStart b, b) | b <- bs ]
    startOf b = M.findWithDefault reach0 (bStart b) reachAt

    fixpoint ins [] = ins
    fixpoint ins (a : work) = case M.lookup a byAddr of
      Nothing -> fixpoint ins work
      Just b ->
        let out = List.foldl' (step (bStart b)) (M.findWithDefault M.empty a ins) (numbered b)
            push (m, ch) s = case M.lookup s m of
              Nothing -> (M.insert s out m, s : ch)
              Just old | new <- M.unionWith S.union old out, new /= old -> (M.insert s new m, s : ch)
                       | otherwise -> (m, ch)
            (ins', changed) = List.foldl' push (ins, []) (succsOf (bTerm b))
        in fixpoint ins' (changed ++ work)

    step a r (i, s) = List.foldl' (\m v -> M.insert v (S.singleton (At a i)) m) r (defines s)
    numbered b = zip [0 ..] (bStmts b)
    defines s = filter (`S.member` vars) (definedBy s)

    -- every use, with the definitions that reach it
    uses = [ (v, ds, how)
           | b <- bs
           , let (end, here) = List.foldl' (\(r, acc) (i, s) -> (step (bStart b) r (i, s), [ (v, at v r, h) | (v, h) <- stmtUses accessed callee s ] : acc)) (startOf b, []) (numbered b)
           , (v, ds, how) <- concat here ++ [ (v, at v end, h) | SomeExpr e <- ttermExprs (bTerm b), (v, h) <- exprUses accessed e ]
           , v `S.member` vars ]
    at v r = M.findWithDefault (S.singleton Entry) v r

    -- r = r + 1: the new value is the same thing, moved (and r = 12 * r + k
    -- is another)
    updates = [ (v, S.insert (At (bStart b) i) (at v r))
              | b <- bs, (i, s, r) <- states b, Set d e <- [s], let v = regName d, v `S.member` vars, v `elem` movedFrom e ]
    states b = go (startOf b) (numbered b)
      where go _ [] = []
            go r ((i, s) : more) = (i, s, r) : go (step (bStart b) r (i, s)) more

    -- the webs of each variable: its definitions, joined where a use or an
    -- update sees several
    webOf :: M.Map (String, Def) Def
    webOf = M.fromList [ ((v, d), S.findMin w) | (v, ws) <- M.toList joined, w <- ws, d <- S.toList w ]
    joined = M.fromListWith (flip (List.foldl' joinIn)) [ (v, [ds]) | (v, ds) <- [ (v, ds) | (v, ds, _) <- uses ] ++ updates ++ alone ]
    alone = [ (v, S.singleton (At (bStart b) i)) | b <- bs, (i, s) <- numbered b, v <- defines s ]
    joinIn ws d = let (hit, miss) = foldr (\w (h, m) -> if S.disjoint w d then (h, w : m) else (w : h, m)) ([], []) ws
                  in S.unions (d : hit) : miss

    -- a web is a pointer when memory is accessed at it, and when it is
    -- handed on to one: a parameter that is a pointer, or a variable. And
    -- what a function gets in a register that only pointers are passed in
    -- (another value it puts there later may be none)
    pointers = S.filter (may . fst) $ close (S.fromList ([ (v, web v d) | (v, ds, True) <- uses, d <- take 1 (S.toList ds) ]
                                  ++ [ (v, web v Entry) | (v, ds, _) <- uses, v `elem` rmPointerArgs rm, Entry `S.member` ds ]))
    close ps | S.null new = ps
             | otherwise  = close (S.union ps new)
      where new = S.fromList [ from | (to, from) <- copies, to `S.member` ps ] S.\\ ps
    atEntry ws = S.fromList [ v | (v, Entry) <- S.toList ws ]
    handedOn = [ (v, (fromInteger g, regName p))
               | b <- bs, (_, s, r) <- states b, Call (Const g) _ as _ <- [s], Arg p (RegE x) <- as, regName x `S.member` vars
               , d <- take 1 (S.toList (at (regName x) r)), v <- S.toList (atEntry (close (S.singleton (regName x, web (regName x) d)))) ]
    copies = [ ((regName d, web (regName d) (At (bStart b) i)), (v, web v def))
             | b <- bs, (i, s, r) <- states b, Set d (RegE x) <- [s], let v = regName x, v `S.member` vars, def <- take 1 (S.toList (at v r)) ]
    web v d = M.findWithDefault d (v, d) webOf

    -- the name of each web: pointers have their own, the rest share one
    nameOf = M.fromList [ ((v, w), n) | (v, ws) <- M.toList joined, (w, n) <- names v (S.toList (S.fromList (map S.findMin ws))) ]
    names v ws
      | null (filter isPtr ws) && null given = [ (w, v) | w <- ws ]
      | otherwise = [ (w, n) | (g, n) <- zip groups (v : fresh v), w <- g ]
      where
        isPtr w = (v, w) `S.member` pointers
        -- (what a parameter was given, which 'Entry' names)
        given = [ w | w@Entry <- ws, v `elem` params, not (isPtr w) ]
        plain = filter (\w -> not (isPtr w) && w `notElem` given) ws
        -- (the first in the code first: the value at entry, a parameter)
        groups = sortOn (take 1) ([ [w] | w <- ws, isPtr w ] ++ [ given | not (null given) ] ++ [ plain | not (null plain) ])
    fresh v = [ n | k <- [2 :: Int ..], let n = v ++ "_" ++ show k, not (n `S.member` known) ]

    renamed b = b { bStmts = [ rename r i s | (i, s, r) <- states b ], bTerm = mapTTerm (rename1 (List.foldl' (step (bStart b)) (startOf b) (numbered b))) (bTerm b) }
      where
        rename r i s = defs i (mapStmtExprs (rename1 r) s)
        defs i s = case s of
          Set d e -> Set (renameDef i d) e
          Call t c as rs -> Call t c as [ Res r (renameDef i d) | Res r d <- rs ]
          _ -> s
        renameDef :: Int -> Reg w -> Reg w
        renameDef i d | v `S.member` vars = Reg (name v (At (bStart b) i)) (regW d)
                      | otherwise = d
          where v = regName d
    rename1 :: Reach -> Expr w -> Expr w
    rename1 r = mapExpr f
      where
        f :: Expr v -> Expr v
        f e = case e of
          RegE x | v <- regName x, v `S.member` vars, d : _ <- S.toList (at v r) -> RegE (Reg (name v d) (regW x))
          _ -> e
    name v d = M.findWithDefault v (v, web v d) nameOf

blockNames :: TBlock -> [String]
blockNames b = concat [ definedBy s ++ [ someName x | SomeExpr e <- stmtExprs s, x <- regsOf e ] | s <- bStmts b ]
               ++ [ someName x | SomeExpr e <- ttermExprs (bTerm b), x <- regsOf e ]

definedBy :: Stmt -> [String]
definedBy s = case s of
  Set r _ -> [regName r]
  Call _ _ _ rs -> map (someName . resVar) rs
  _ -> []

-- | The variables a statement or terminator reads, and whether each is read
-- as a pointer: for an access, or as an argument that is one.
stmtUses :: (L.Expr -> [String]) -> (Word64 -> String -> Bool) -> Stmt -> [(String, Bool)]
stmtUses accessed callee s = concat [ exprUses accessed e | SomeExpr e <- stmtExprs s ] ++ case s of
  Store _ _ | L.Store a n _ <- Lo.lowerStmt s -> [ (r, True) | r <- accessed (L.MemE a n) ]
  Call (Const g) _ as _ -> [ (regName r, True) | Arg p (RegE r) <- as, callee (fromInteger g) (regName p) ]
  _ -> []

exprUses :: (L.Expr -> [String]) -> Expr w -> [(String, Bool)]
exprUses accessed e = [ (someName r, False) | r <- regsOf e ] ++ [ (r, True) | r <- accessed (Lo.exact e) ]

-- | The registers the value may be a step away from.
movedFrom :: Expr w -> [String]
movedFrom e = case e of
  RegE r -> [regName r]
  Bin Add a b -> movedFrom a ++ movedFrom b
  Bin Sub a _ -> movedFrom a
  Trunc a -> movedFrom a
  ZExt a -> movedFrom a
  _ -> []
