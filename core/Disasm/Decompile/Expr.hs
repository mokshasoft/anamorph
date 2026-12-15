-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Small helpers over IR expressions and statements, shared by the
-- decompiler passes.
module Disasm.Decompile.Expr
  ( mentions
  , regsOf
  , hasMem
  , subst
  , mapExpr
  , exprSize
  , mapStmtExprs
  , stmtReads
  , neg
  ) where

import qualified Data.Map.Strict as M
import           Disasm.IR
  ( BinOp(Eq, Ge, Gt, LAnd, Le, LOr, Lt, Ne, UGe, UGt, ULe, ULt)
  , Expr(Bin, Const, MemE, RegE, Sel, Un)
  , Stmt(Call, IfGoto, Set, Store, Switch)
  , UnOp(Not)
  , simplifyE
  )

mentions :: String -> Expr -> Bool
mentions r = elem r . regsOf

regsOf :: Expr -> [String]
regsOf (RegE x)    = [x]
regsOf (MemE a _)  = regsOf a
regsOf (Bin _ a b) = regsOf a ++ regsOf b
regsOf (Un _ a)    = regsOf a
regsOf (Sel c a b) = regsOf c ++ regsOf a ++ regsOf b
regsOf _           = []

hasMem :: Expr -> Bool
hasMem (MemE _ _)  = True
hasMem (Bin _ a b) = hasMem a || hasMem b
hasMem (Un _ a)    = hasMem a
hasMem (Sel c a b) = hasMem c || hasMem a || hasMem b
hasMem _           = False

-- | One level of substitution: binding values are already in terms of
-- current register values, so they are inserted as-is.
subst :: M.Map String Expr -> Expr -> Expr
subst env = simplifyE . mapExpr go
  where go (RegE r) = M.findWithDefault (RegE r) r env
        go e        = e

-- | Number of nodes, counted up to a bound (the count stops there, so a
-- huge expression costs no more than the bound to measure).
exprSize :: Int -> Expr -> Int
exprSize lim e0 = go e0 0
  where
    go _ n | n > lim = n
    go e n = case e of
      MemE a _   -> go a (n + 1)
      Bin _ a b  -> go b (go a (n + 1))
      Un _ a     -> go a (n + 1)
      Sel c a b  -> go b (go a (go c (n + 1)))
      _          -> n + 1

-- | Rewrite bottom-up: children first, then the node itself.
mapExpr :: (Expr -> Expr) -> Expr -> Expr
mapExpr f = go
  where
    go e = f $ case e of
      MemE a n   -> MemE (go a) n
      Bin op a b -> Bin op (go a) (go b)
      Un op a    -> Un op (go a)
      Sel c a b  -> Sel (go c) (go a) (go b)
      _          -> e

-- | Apply a function to every expression a statement contains.
mapStmtExprs :: (Expr -> Expr) -> Stmt -> Stmt
mapStmtExprs f s = case s of
  Set r e            -> Set r (f e)
  Store a n e        -> Store (f a) n (f e)
  Call t ks args res -> Call (f t) ks [ (r, f e) | (r, e) <- args ] res
  IfGoto c t         -> IfGoto (f c) t
  Switch e ts        -> Switch (f e) ts
  _                  -> s

-- | Registers a statement reads (exact names; a call reads its target
-- and the arguments attached to it).
stmtReads :: Stmt -> [String]
stmtReads s = case s of
  Set _ e           -> regsOf e
  Store a _ e       -> regsOf a ++ regsOf e
  Call t _ args _   -> regsOf t ++ concatMap (regsOf . snd) args
  IfGoto c _        -> regsOf c
  Switch e _        -> regsOf e
  _                 -> []

-- | Negate a predicate by flipping the comparison where possible.
neg :: Expr -> Expr
neg (Bin Eq  a b)  = Bin Ne  a b
neg (Bin Ne  a b)  = Bin Eq  a b
neg (Bin Lt  a b)  = Bin Ge  a b
neg (Bin Ge  a b)  = Bin Lt  a b
neg (Bin Gt  a b)  = Bin Le  a b
neg (Bin Le  a b)  = Bin Gt  a b
neg (Bin ULt a b)  = Bin UGe a b
neg (Bin UGe a b)  = Bin ULt a b
neg (Bin UGt a b)  = Bin ULe a b
neg (Bin ULe a b)  = Bin UGt a b
neg (Bin LAnd a b) = Bin LOr (neg a) (neg b)
neg (Bin LOr a b)  = Bin LAnd (neg a) (neg b)
neg (Un Not e)     = e
neg (Const k)      = Const (if k == 0 then 1 else 0)
neg e              = Un Not e
