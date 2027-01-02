-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it is compiled by agda2hs.)
--
-- The passes on the control flow, ported from
-- core/Disasm/Decompile/Flow.hs as they were: a condition that is constant
-- is no branch (constBranches), a jump to a block that only jumps goes on
-- (threadJumps), a branch to a block that only branches is one condition
-- (joinConds) and one whose sides only say which was taken a value
-- (values), what no path reaches goes (pruneUnreachable), and a block's
-- end says what the order of the blocks no longer does (onward).
--
-- Where the Haskell needed a fixpoint by general recursion, the Agda has
-- fuel that suffices, and what it gives is checked before it is used:
-- pruneUnreachable keeps the blocks only where what it keeps is closed
-- under the successors (else all of them), and joinConds merges as many
-- times as there are blocks at most (each merge takes one away).
module Anamorph.Flow.Control where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.Simplify using (Fuel; Done; More; deep; notE; logicE)
open import Anamorph.IR.Stmt
open import Anamorph.C.Check using (negT)
open import Anamorph.Flow.Live using (byAddr; predMap)
open import Anamorph.Prim using (eqI)
open import Anamorph.Prim.Names using (AddrMap; emptyM; lookupM; memberM; insertM)

-- ---------------------------------------------------------------------------
-- Fuel

-- One unit for each element, on top of f.
fuelL : {a : Set} → List a → Fuel → Fuel
fuelL []       f = f
fuelL (_ ∷ xs) f = More (fuelL xs f)
{-# COMPILE AGDA2HS fuelL #-}

-- ---------------------------------------------------------------------------
-- Reachability

mutual
  -- The addresses of blocks a path from the work list reaches, beside acc.
  -- Each step takes one address off the list; each block is entered once,
  -- and then adds its successors: 2 + all the successors of all the blocks
  -- is fuel enough (reachFuel).
  reachFrom : Fuel → AddrMap Block → AddrMap Bool → List Integer → AddrMap Bool
  reachFrom Done     _   acc _       = acc
  reachFrom (More _) _   acc []      = acc
  reachFrom (More f) byA acc (a ∷ w) = if memberM a acc then reachFrom f byA acc w else reachAt f byA acc a w (lookupM a byA)

  reachAt : Fuel → AddrMap Block → AddrMap Bool → Integer → List Integer → Maybe Block → AddrMap Bool
  reachAt f byA acc _ w Nothing  = reachFrom f byA acc w
  reachAt f byA acc a w (Just b) = reachFrom f byA (insertM a True acc) (succsOf (bTerm b) ++ w)
{-# COMPILE AGDA2HS reachFrom #-}
{-# COMPILE AGDA2HS reachAt #-}

reachFuel : List Block → Fuel
reachFuel bs = More (More (fuelL (concatMap (λ b → succsOf (bTerm b)) bs) Done))
{-# COMPILE AGDA2HS reachFuel #-}

reached : Integer → List Block → AddrMap Bool
reached entry bs = reachFrom (reachFuel bs) (byAddr bs) emptyM (entry ∷ [])
{-# COMPILE AGDA2HS reached #-}

-- Kept, or no block of the function.
keptOrOut : AddrMap Block → AddrMap Bool → Integer → Bool
keptOrOut byA seen a = memberM a seen || not (memberM a byA)
{-# COMPILE AGDA2HS keptOrOut #-}

-- What is kept is closed: the entry, and every successor of a block kept.
closedUnder : Integer → List Block → AddrMap Bool → Bool
closedUnder entry bs seen =
  keptOrOut (byAddr bs) seen entry
  && all (λ b → not (memberM (bStart b) seen) || all (keptOrOut (byAddr bs) seen) (succsOf (bTerm b))) bs
{-# COMPILE AGDA2HS closedUnder #-}

keptBy : AddrMap Bool → List Block → List Block
keptBy seen bs = filter (λ b → memberM (bStart b) seen) bs
{-# COMPILE AGDA2HS keptBy #-}

prunedBy : Integer → List Block → AddrMap Bool → List Block
prunedBy entry bs seen = if closedUnder entry bs seen then keptBy seen bs else bs
{-# COMPILE AGDA2HS prunedBy #-}

-- Drop blocks no path from the entry reaches.
pruneUnreachable : Integer → List Block → List Block
pruneUnreachable entry bs = prunedBy entry bs (reached entry bs)
{-# COMPILE AGDA2HS pruneUnreachable #-}

-- ---------------------------------------------------------------------------
-- Constant conditions

-- The value of a constant, as the evaluator has it (Haskell's constBranches
-- read the literal: a constant not cut to its width took the wrong side).
constCond : Expr → Maybe Bool
constCond (Const w k)     = Just (eqI (mod2I (bitsI w) k) 0)
constCond (RegE _)        = Nothing
constCond (MemE _ _)      = Nothing
constCond (Bin _ _ _)     = Nothing
constCond (Shift _ _ _)   = Nothing
constCond (Rel _ _ _)     = Nothing
constCond (Logic _ _ _)   = Nothing
constCond (Not _)         = Nothing
constCond (Un _ _)        = Nothing
constCond (ZExt _ _)      = Nothing
constCond (SExt _ _)      = Nothing
constCond (Trunc _ _)     = Nothing
constCond (Sel _ _ _)     = Nothing
constCond (Unk _ _)       = Nothing
{-# COMPILE AGDA2HS constCond #-}

fixedIf : Maybe Bool → Expr → Integer → Integer → Term
fixedIf Nothing      c g n = TIf c g n
fixedIf (Just True)  _ _ n = TFall n
fixedIf (Just False) _ g _ = TGoto g
{-# COMPILE AGDA2HS fixedIf #-}

fixedT : Term → Term
fixedT (TIf c g n)    = fixedIf (constCond c) c g n
fixedT (TRet xs)      = TRet xs
fixedT (TFall n)      = TFall n
fixedT (TGoto g)      = TGoto g
fixedT (TSwitch e ts) = TSwitch e ts
fixedT TEnd           = TEnd
{-# COMPILE AGDA2HS fixedT #-}

withTerm : (Term → Term) → Block → Block
withTerm h b = MkBlock (bStart b) (bStmts b) (h (bTerm b))
{-# COMPILE AGDA2HS withTerm #-}

-- A condition that became constant is no branch: what it never reaches
-- goes away.
constBranches : Integer → List Block → List Block
constBranches entry bs = pruneUnreachable entry (map (withTerm fixedT) bs)
{-# COMPILE AGDA2HS constBranches #-}

-- ---------------------------------------------------------------------------
-- Jumps to jumps

-- A block that only jumps on: where to.
hopT : Bool → Term → Maybe Integer
hopT c (TGoto t)      = if c then Just t else Nothing
hopT _ (TRet _)       = Nothing
hopT _ (TFall _)      = Nothing
hopT _ (TIf _ _ _)    = Nothing
hopT _ (TSwitch _ _)  = Nothing
hopT _ TEnd           = Nothing
{-# COMPILE AGDA2HS hopT #-}

hopTo : Block → Maybe Integer
hopTo b = hopT (null (bStmts b)) (bTerm b)
{-# COMPILE AGDA2HS hopTo #-}

mutual
  -- Where a jump to a ends up, through the blocks that only jump on (the
  -- block at an address as a run finds it: byAddr); seen stops a cycle.
  -- Each step adds to seen an address with a block: one unit of fuel more
  -- than there are blocks suffices, and where it would not, the address
  -- reached is as good (every address on the way is).
  follow : Fuel → AddrMap Bool → AddrMap Block → Integer → Integer
  follow Done     _    _   a = a
  follow (More f) seen byA a = followB f seen byA a (lookupM a byA)

  followB : Fuel → AddrMap Bool → AddrMap Block → Integer → Maybe Block → Integer
  followB _ _    _   a Nothing  = a
  followB f seen byA a (Just b) = followH f seen byA a (hopTo b)

  followH : Fuel → AddrMap Bool → AddrMap Block → Integer → Maybe Integer → Integer
  followH _ _    _   a Nothing  = a
  followH f seen byA a (Just t) = if memberM a seen then a else follow f (insertM a True seen) byA t
{-# COMPILE AGDA2HS follow #-}
{-# COMPILE AGDA2HS followB #-}
{-# COMPILE AGDA2HS followH #-}

mapTargets : (Integer → Integer) → Term → Term
mapTargets h (TFall n)      = TFall (h n)
mapTargets h (TGoto g)      = TGoto (h g)
mapTargets h (TIf c g n)    = TIf c (h g) (h n)
mapTargets h (TSwitch e cs) = TSwitch e (mapCases h cs)
mapTargets _ (TRet xs)      = TRet xs
mapTargets _ TEnd           = TEnd
{-# COMPILE AGDA2HS mapTargets #-}

followAll : List Block → Integer → Integer
followAll bs = follow (More (fuelL bs Done)) emptyM (byAddr bs)
{-# COMPILE AGDA2HS followAll #-}

-- ---------------------------------------------------------------------------
-- The order of the blocks

-- What does not go on to the next block is a jump; of a condition, the
-- side that does is the fallthrough.
onwardT : Maybe Integer → Term → Term
onwardT next (TFall n)      = if next /= Just n then TGoto n else TFall n
onwardT next (TIf c t n)    = if next /= Just n && next == Just t then TIf (notE deep c) n t else TIf c t n
onwardT _    (TGoto g)      = TGoto g
onwardT _    (TSwitch e ts) = TSwitch e ts
onwardT _    (TRet xs)      = TRet xs
onwardT _    TEnd           = TEnd
{-# COMPILE AGDA2HS onwardT #-}

onward : List Block → List Block
onward []           = []
onward (b ∷ [])     = withTerm (onwardT Nothing) b ∷ []
onward (b ∷ c ∷ bs) = withTerm (onwardT (Just (bStart c))) b ∷ onward (c ∷ bs)
{-# COMPILE AGDA2HS onward #-}

-- A jump to a block that only jumps on goes where that one does (Thumb-2
-- reaches a far target by hops; a shared return is then out of sight).
threadJumps : Integer → List Block → List Block
threadJumps entry bs = onward (pruneUnreachable entry (map (withTerm (mapTargets (followAll bs))) bs))
{-# COMPILE AGDA2HS threadJumps #-}

-- ---------------------------------------------------------------------------
-- Short-circuit conditions

-- The two branches as one, where the second goes where the first does.
combine : Expr → Integer → Expr → Integer → Integer → Maybe Term
combine c1 t1 c2 t2 n2 =
  if t2 == t1 then Just (TIf (logicE deep LOr c1 c2) t1 n2)
  else if n2 == t1 then Just (TIf (logicE deep LAnd (notE deep c1) c2) t2 n2)
  else Nothing
{-# COMPILE AGDA2HS combine #-}

-- B's branch, if B does nothing but branch and only A reaches it.
mergeB : Integer → AddrMap (List Integer) → Block → Expr → Integer → Block → Term → Maybe Term
mergeB entry preds a c1 t1 b (TIf c2 t2 n2) =
  if null (bStmts b) && bStart b /= entry && lookupM (bStart b) preds == Just (bStart a ∷ []) then combine c1 t1 c2 t2 n2 else Nothing
mergeB _ _ _ _ _ _ (TRet _)      = Nothing
mergeB _ _ _ _ _ _ (TFall _)     = Nothing
mergeB _ _ _ _ _ _ (TGoto _)     = Nothing
mergeB _ _ _ _ _ _ (TSwitch _ _) = Nothing
mergeB _ _ _ _ _ _ TEnd          = Nothing
{-# COMPILE AGDA2HS mergeB #-}

-- A's end with B's, if A branches to B as its fallthrough.
mergeA : Integer → AddrMap (List Integer) → Block → Block → Term → Maybe Term
mergeA entry preds a b (TIf c1 t1 n1) = if n1 == bStart b && t1 /= n1 then mergeB entry preds a c1 t1 b (bTerm b) else Nothing
mergeA _ _ _ _ (TRet _)       = Nothing
mergeA _ _ _ _ (TFall _)      = Nothing
mergeA _ _ _ _ (TGoto _)      = Nothing
mergeA _ _ _ _ (TSwitch _ _)  = Nothing
mergeA _ _ _ _ TEnd           = Nothing
{-# COMPILE AGDA2HS mergeA #-}

mutual
  -- The first merge in the list after a, B dropped.
  mergeAt : Integer → AddrMap (List Integer) → Block → List Block → Maybe (List Block)
  mergeAt _ _ _ []       = Nothing
  mergeAt entry preds a (b ∷ bs) = mergeHere entry preds a b bs (mergeA entry preds a b (bTerm a))

  mergeHere : Integer → AddrMap (List Integer) → Block → Block → List Block → Maybe Term → Maybe (List Block)
  mergeHere _ _ a _ bs (Just t) = Just (MkBlock (bStart a) (bStmts a) t ∷ bs)
  mergeHere entry preds a b bs Nothing  = fmap (a ∷_) (mergeAt entry preds b bs)
{-# COMPILE AGDA2HS mergeAt #-}
{-# COMPILE AGDA2HS mergeHere #-}

mergeIn : Integer → AddrMap (List Integer) → List Block → Maybe (List Block)
mergeIn _ _ []       = Nothing
mergeIn entry preds (a ∷ bs) = mergeAt entry preds a bs
{-# COMPILE AGDA2HS mergeIn #-}

mutual
  foldGo : Fuel → Integer → List Block → List Block
  foldGo Done     _     bs = bs
  foldGo (More f) entry bs = foldNext f entry bs (mergeIn entry (predMap bs) bs)

  foldNext : Fuel → Integer → List Block → Maybe (List Block) → List Block
  foldNext _ _     bs Nothing    = bs
  foldNext f entry _  (Just bs2) = foldGo f entry bs2
{-# COMPILE AGDA2HS foldGo #-}
{-# COMPILE AGDA2HS foldNext #-}

-- Merge a conditional branch into the one before it when the second is
-- reached only from the first and does nothing else:
--
--   A: if (c1) goto T; B: if (c2) goto T; N:   =>  A: if (c1 || c2) goto T; N:
--   A: if (c1) goto N; B: if (c2) goto T; N:   =>  A: if (!c1 && c2) goto T; N:
--
-- c2 was computed from the state at the end of A (B is empty and its only
-- predecessor is A), so evaluating it there is exact.
joinConds : Integer → List Block → List Block
joinConds entry bs = foldGo (More (fuelL bs Done)) entry bs
{-# COMPILE AGDA2HS joinConds #-}

-- ---------------------------------------------------------------------------
-- A condition that is a value

-- A block that only sets a register to 1 (True) or 0, and goes on to j.
record Arm : Set where
  no-eta-equality
  pattern
  constructor MkArm
  field
    armReg : Reg
    armBit : Bool
    armTo  : Integer
open Arm public
{-# COMPILE AGDA2HS Arm #-}

bitOf : Expr → Maybe Bool
bitOf (Const _ k) = if eqI k 1 then Just True else if eqI k 0 then Just False else Nothing
bitOf _           = Nothing
{-# COMPILE AGDA2HS bitOf #-}

toOf : Term → Maybe Integer
toOf (TFall n) = Just n
toOf (TGoto n) = Just n
toOf _         = Nothing
{-# COMPILE AGDA2HS toOf #-}

armWith : Reg → Maybe Bool → Maybe Integer → Maybe Arm
armWith r (Just v) (Just j) = Just (MkArm r v j)
armWith _ _        _        = Nothing
{-# COMPILE AGDA2HS armWith #-}

armS : List Stmt → Term → Maybe Arm
armS (Assign r e ∷ []) t = armWith r (bitOf e) (toOf t)
armS _                 _ = Nothing
{-# COMPILE AGDA2HS armS #-}

armOf : Maybe Block → Maybe Arm
armOf Nothing  = Nothing
armOf (Just b) = armS (bStmts b) (bTerm b)
{-# COMPILE AGDA2HS armOf #-}

-- The condition, as wide as the register.
widen : W → Expr → Expr
widen w c = if eqW w W1 then c else ZExt w c
{-# COMPILE AGDA2HS widen #-}

-- The value the two arms give, where they give one register 1 and 0 and go
-- on to one place.
valueE : Expr → Maybe Arm → Maybe Arm → Maybe Expr
valueE c (Just (MkArm r v j)) (Just (MkArm q u k)) =
  if regName r == regName q && eqW (regW r) (regW q) && eqI j k && not (v == u)
    then Just (widen (regW r) (if v then c else negT c)) else Nothing
valueE _ _ _ = Nothing
{-# COMPILE AGDA2HS valueE #-}

-- A's branch, if it is such a value, set in the block it branches to: one
-- that only A reaches, and not the entry.
siteT : Integer → AddrMap Block → AddrMap (List Integer) → Integer → Term → Maybe (Integer × Expr)
siteT entry bm preds a (TIf c g n) =
  if g /= entry && g /= n && lookupM g preds == Just (a ∷ [])
    then fmap (λ e → (g , e)) (valueE c (armOf (lookupM g bm)) (armOf (lookupM n bm))) else Nothing
siteT _ _ _ _ _ = Nothing
{-# COMPILE AGDA2HS siteT #-}

siteAt : Integer → AddrMap Block → AddrMap (List Integer) → Maybe Block → Maybe (Integer × Expr)
siteAt _     _  _     Nothing  = Nothing
siteAt entry bm preds (Just a) = siteT entry bm preds (bStart a) (bTerm a)
{-# COMPILE AGDA2HS siteAt #-}

endV : Term → Maybe (Integer × Expr) → Term
endV t Nothing        = t
endV _ (Just (g , _)) = TGoto g
{-# COMPILE AGDA2HS endV #-}

setV : Expr → List Stmt → List Stmt
setV e (Assign r _ ∷ ss) = Assign r e ∷ ss
setV _ ss                = ss
{-# COMPILE AGDA2HS setV #-}

-- (the block b, where the one block that reaches it has its value in b)
stmtsV : Integer → List Stmt → Maybe (Integer × Expr) → List Stmt
stmtsV _ ss Nothing        = ss
stmtsV b ss (Just (g , e)) = if eqI g b then setV e ss else ss
{-# COMPILE AGDA2HS stmtsV #-}

onlyPred : Maybe (List Integer) → Maybe Integer
onlyPred (Just (a ∷ [])) = Just a
onlyPred _               = Nothing
{-# COMPILE AGDA2HS onlyPred #-}

predBlock : AddrMap Block → Maybe Integer → Maybe Block
predBlock _  Nothing  = Nothing
predBlock bm (Just a) = lookupM a bm
{-# COMPILE AGDA2HS predBlock #-}

valueB : Integer → AddrMap Block → AddrMap (List Integer) → Block → Block
valueB entry bm preds b =
  MkBlock (bStart b)
          (stmtsV (bStart b) (bStmts b) (siteAt entry bm preds (predBlock bm (onlyPred (lookupM (bStart b) preds)))))
          (endV (bTerm b) (siteT entry bm preds (bStart b) (bTerm b)))
{-# COMPILE AGDA2HS valueB #-}

-- A branch whose two sides only say whether it was taken is the condition's
-- value:
--
--   A: if (c) goto X; Y: r = 0; goto J; X: r = 1; J:  =>  A: goto X; X: r = c; J:
--
-- It is set in X, where the run was given the 1, so a run cut after A is
-- the same. Nothing else reaches X; Y may be reached from elsewhere.
values : Integer → List Block → List Block
values entry bs = map (valueB entry (byAddr bs) (predMap bs)) bs
{-# COMPILE AGDA2HS values #-}

-- Conditions joined, then those that are values, and without what is no
-- longer reached.
-- (Of a list that is there: of one not known yet Agda goes no further, and
-- does not write the steps out in every type that says foldConds.)
valued : Integer → List Block → List Block
valued _     []       = []
valued entry (b ∷ bs) = pruneUnreachable entry (values entry (b ∷ bs))
{-# COMPILE AGDA2HS valued #-}

foldConds : Integer → List Block → List Block
foldConds entry bs = valued entry (joinConds entry bs)
{-# COMPILE AGDA2HS foldConds #-}
