-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The check of a switch made from tests (core/Disasm/Decompile/Cases.hs finds
-- it). Cases.hs gives, for a block
-- (the root) whose end tests a value x, the switch on x its region of
-- tests is; this checks it, and gives the blocks with the root ending in
-- the switch (and dse's of them), or nothing.
--
-- What the region does is a tree of tests from the root's end: each block
-- of it sets registers to values (substituted, as expressions in what the
-- registers hold at the root's end) and tests a condition that is, so
-- substituted, a function of x alone (XC). Such a condition can change its
-- answer only at a few values of x (its points); between two of those, and
-- two of the points where the cases change theirs, the tree and the cases
-- each go one way. So the tree is run at every point, and must go where the
-- cases send that value. What the region's blocks set must be dead where
-- the switch goes (the liveness of the blocks with the switch, a solution).
module Anamorph.Flow.Cases where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (isJust)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.EvalI using (MachineI; bitsI; mod2I; signedI; boolI; nonzeroI)
open import Anamorph.IR.Simplify using (total; simplifyT)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.Prim using (eqI; ltI; leI; addI; subI; pow2; divI)
open import Anamorph.Prim.Names
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Prop using (hasMem; hasUnk; exprSize; Env; Bind; MkBind; bVal; bReg; lookupE; substWith; regsOf)
open import Anamorph.Flow.Control using (fuelL)

-- ---------------------------------------------------------------------------
-- A value in x: x plus constants, extended

data XE : Set where
  XV   : W → XE                    -- x, of its width
  XAdd : XE → W → Integer → XE      -- q + k at width w (q's width)
  XZ   : W → XE → XE                -- q zero-extended to w
  XS   : W → XE → XE                -- q sign-extended to w
{-# COMPILE AGDA2HS XE #-}

widthX : XE → W
widthX (XV w)       = w
widthX (XAdd _ w _) = w
widthX (XZ w _)     = w
widthX (XS w _)     = w
{-# COMPILE AGDA2HS widthX #-}

evalXI : XE → Integer → Integer
evalXI (XV _)       v = v
evalXI (XAdd q w k) v = mod2I (bitsI w) (addI (evalXI q v) (mod2I (bitsI w) k))
evalXI (XZ _ q)     v = evalXI q v
evalXI (XS w q)     v = mod2I (bitsI w) (signedI (bitsI (widthX q)) (evalXI q v))
{-# COMPILE AGDA2HS evalXI #-}

-- A condition on x: what a branch tests.
data XC : Set where
  XK    : Integer → XC              -- a constant's value
  XNot  : XC → XC
  XAnd  : XC → XC → XC
  XOr   : XC → XC → XC
  XRel  : RelOp → XE → Integer → XC  -- q o k
  XRelF : RelOp → Integer → XE → XC  -- k o q
{-# COMPILE AGDA2HS XC #-}

relX : RelOp → Integer → Integer → Integer → Bool
relX Eq       _ x y = eqI x y
relX Ne       _ x y = not (eqI x y)
relX Lt       n x y = ltI (signedI n x) (signedI n y)
relX Gt       n x y = ltI (signedI n y) (signedI n x)
relX Le       n x y = leI (signedI n x) (signedI n y)
relX Ge       n x y = leI (signedI n y) (signedI n x)
relX ULt      _ x y = ltI x y
relX UGt      _ x y = ltI y x
relX ULe      _ x y = leI x y
relX UGe      _ x y = leI y x
relX (FpIs _) _ _ _ = False
{-# COMPILE AGDA2HS relX #-}

intRel : RelOp → Bool
intRel (FpIs _) = False
intRel Eq       = True
intRel Ne       = True
intRel Lt       = True
intRel Gt       = True
intRel Le       = True
intRel Ge       = True
intRel ULt      = True
intRel UGt      = True
intRel ULe      = True
intRel UGe      = True
{-# COMPILE AGDA2HS intRel #-}

condXI : XC → Integer → Integer
condXI (XK k)        _ = k
condXI (XNot a)      v = boolI (eqI (condXI a v) 0)
condXI (XAnd a b)    v = if nonzeroI (condXI a v) then boolI (nonzeroI (condXI b v)) else 0
condXI (XOr a b)     v = if nonzeroI (condXI a v) then 1 else boolI (nonzeroI (condXI b v))
condXI (XRel o q k)  v = boolI (relX o (bitsI (widthX q)) (evalXI q v) (mod2I (bitsI (widthX q)) k))
condXI (XRelF o k q) v = boolI (relX o (bitsI (widthX q)) (mod2I (bitsI (widthX q)) k) (evalXI q v))
{-# COMPILE AGDA2HS condXI #-}

-- ---------------------------------------------------------------------------
-- From an expression: x itself (as eqE says), plus constants, extended

constOf : Expr → Maybe (W × Integer)
constOf (Const w k)   = Just (w , k)
constOf (RegE _)      = Nothing
constOf (MemE _ _)    = Nothing
constOf (Bin _ _ _)   = Nothing
constOf (Shift _ _ _) = Nothing
constOf (Rel _ _ _)   = Nothing
constOf (Logic _ _ _) = Nothing
constOf (Not _)       = Nothing
constOf (Un _ _)      = Nothing
constOf (ZExt _ _)    = Nothing
constOf (SExt _ _)    = Nothing
constOf (Trunc _ _)   = Nothing
constOf (Sel _ _ _)   = Nothing
constOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS constOf #-}

orElseM : {a : Set} → Maybe a → Maybe a → Maybe a
orElseM (Just y) _ = Just y
orElseM Nothing  o = o
{-# COMPILE AGDA2HS orElseM #-}

-- (Sub adds 0 - k)
addOf : W → Maybe XE → Maybe (W × Integer) → Bool → Maybe XE
addOf _  _        Nothing        _ = Nothing
addOf _  Nothing  (Just _)       _ = Nothing
addOf wa (Just q) (Just (w , k)) s = if eqW wa w then Just (XAdd q w (if s then k else subI 0 k)) else Nothing
{-# COMPILE AGDA2HS addOf #-}

extOf : (W → XE → XE) → W → W → Maybe XE → Maybe XE
extOf _ _ _  Nothing  = Nothing
extOf f w wa (Just q) = if leI (bitsI wa) (bitsI w) then Just (f w q) else Nothing
{-# COMPILE AGDA2HS extOf #-}

mutual
  toXE : Expr → Expr → Maybe XE
  toXE x e = if eqE x e then Just (XV (widthOf x)) else toXE2 x e

  toXE2 : Expr → Expr → Maybe XE
  toXE2 x (Bin o a b)   = binX x o a b
  toXE2 x (ZExt w a)    = extOf XZ w (widthOf a) (toXE x a)
  toXE2 x (SExt w a)    = extOf XS w (widthOf a) (toXE x a)
  toXE2 _ (Const _ _)   = Nothing
  toXE2 _ (RegE _)      = Nothing
  toXE2 _ (MemE _ _)    = Nothing
  toXE2 _ (Shift _ _ _) = Nothing
  toXE2 _ (Rel _ _ _)   = Nothing
  toXE2 _ (Logic _ _ _) = Nothing
  toXE2 _ (Not _)       = Nothing
  toXE2 _ (Un _ _)      = Nothing
  toXE2 _ (Trunc _ _)   = Nothing
  toXE2 _ (Sel _ _ _)   = Nothing
  toXE2 _ (Unk _ _)     = Nothing

  binX : Expr → BinOp → Expr → Expr → Maybe XE
  binX x Add    a b = orElseM (addOf (widthOf a) (toXE x a) (constOf b) True) (addOf (widthOf b) (toXE x b) (constOf a) True)
  binX x Sub    a b = addOf (widthOf a) (toXE x a) (constOf b) False
  binX _ Mul    _ _ = Nothing
  binX _ And    _ _ = Nothing
  binX _ Or     _ _ = Nothing
  binX _ Xor    _ _ = Nothing
  binX _ UDiv   _ _ = Nothing
  binX _ UMod   _ _ = Nothing
  binX _ SDiv   _ _ = Nothing
  binX _ SMod   _ _ = Nothing
  binX _ UMulHi _ _ = Nothing
  binX _ SMulHi _ _ = Nothing
  binX _ (Fp _) _ _ = Nothing
{-# COMPILE AGDA2HS toXE #-}
{-# COMPILE AGDA2HS toXE2 #-}
{-# COMPILE AGDA2HS binX #-}

relOf : RelOp → Maybe XE → Maybe (W × Integer) → W → Maybe XC
relOf _ _        Nothing        _  = Nothing
relOf _ Nothing  (Just _)       _  = Nothing
relOf o (Just q) (Just (w , k)) wq = if eqW wq w then Just (XRel o q k) else Nothing
{-# COMPILE AGDA2HS relOf #-}

relOfF : RelOp → Maybe XE → Maybe (W × Integer) → W → Maybe XC
relOfF _ _        Nothing        _  = Nothing
relOfF _ Nothing  (Just _)       _  = Nothing
relOfF o (Just q) (Just (w , k)) wq = if eqW wq w then Just (XRelF o k q) else Nothing
{-# COMPILE AGDA2HS relOfF #-}

both : (XC → XC → XC) → Maybe XC → Maybe XC → Maybe XC
both _ Nothing  _        = Nothing
both _ (Just _) Nothing  = Nothing
both f (Just a) (Just b) = Just (f a b)
{-# COMPILE AGDA2HS both #-}

toXC : Expr → Expr → Maybe XC
toXC _ (Const w k)      = Just (XK (mod2I (bitsI w) k))
toXC x (Not a)          = fmap XNot (toXC x a)
toXC x (Logic LAnd a b) = both XAnd (toXC x a) (toXC x b)
toXC x (Logic LOr a b)  = both XOr (toXC x a) (toXC x b)
toXC x (Rel o a b)      =
  if intRel o then orElseM (relOf o (toXE x a) (constOf b) (widthOf a)) (relOfF o (toXE x b) (constOf a) (widthOf b)) else Nothing
toXC _ (RegE _)         = Nothing
toXC _ (MemE _ _)       = Nothing
toXC _ (Bin _ _ _)      = Nothing
toXC _ (Shift _ _ _)    = Nothing
toXC _ (Un _ _)         = Nothing
toXC _ (ZExt _ _)       = Nothing
toXC _ (SExt _ _)       = Nothing
toXC _ (Trunc _ _)      = Nothing
toXC _ (Sel _ _ _)      = Nothing
toXC _ (Unk _ _)        = Nothing
{-# COMPILE AGDA2HS toXC #-}

-- ---------------------------------------------------------------------------
-- The points: where a value in x reaches one of ps (or 0, where it wraps),
-- as values of x

backS : Integer → Integer → Integer → Integer → Maybe Integer
backS s h size p = if ltI p h then Just p else if leI (subI size h) p then Just (addI (subI p size) s) else Nothing
{-# COMPILE AGDA2HS backS #-}

backsS : Integer → Integer → Integer → List Integer → List Integer
backsS _ _ _    []       = []
backsS s h size (p ∷ ps) = maybe (backsS s h size ps) (λ q → q ∷ backsS s h size ps) (backS s h size p)
{-# COMPILE AGDA2HS backsS #-}

pullX : XE → List Integer → List Integer
pullX (XV _)       ps = 0 ∷ ps
pullX (XAdd q w k) ps = pullX q (map (λ p → mod2I (bitsI w) (subI p k)) (0 ∷ ps))
pullX (XZ _ q)     ps = pullX q (filter (λ p → ltI p (pow2 (bitsI (widthX q)))) (0 ∷ ps))
pullX (XS w q)     ps =
  pullX q (divI (pow2 (bitsI (widthX q))) 2
           ∷ backsS (pow2 (bitsI (widthX q))) (divI (pow2 (bitsI (widthX q))) 2) (pow2 (bitsI w)) (0 ∷ ps))
{-# COMPILE AGDA2HS pullX #-}

-- Where a comparison with k may turn: k, k + 1, and the sign bit.
cmpPoints : XE → Integer → List Integer
cmpPoints q k =
  pullX q (mod2I (bitsI (widthX q)) k ∷ mod2I (bitsI (widthX q)) (addI (mod2I (bitsI (widthX q)) k) 1)
           ∷ pow2 (subI (bitsI (widthX q)) 1) ∷ [])
{-# COMPILE AGDA2HS cmpPoints #-}

pointsX : XC → List Integer
pointsX (XK _)        = []
pointsX (XNot a)      = pointsX a
pointsX (XAnd a b)    = pointsX a ++ pointsX b
pointsX (XOr a b)     = pointsX a ++ pointsX b
pointsX (XRel _ q k)  = cmpPoints q k
pointsX (XRelF _ k q) = cmpPoints q k
{-# COMPILE AGDA2HS pointsX #-}

-- Where the cases may change where they send a value.
keysNext : List Integer → List Integer
keysNext []       = []
keysNext (k ∷ ks) = k ∷ addI k 1 ∷ keysNext ks
{-# COMPILE AGDA2HS keysNext #-}

armsPoints : List (List Integer × Integer) → List Integer
armsPoints []               = []
armsPoints ((ks , _) ∷ arms) = keysNext ks ++ armsPoints arms
{-# COMPILE AGDA2HS armsPoints #-}

keyPoints : Cases → List Integer
keyPoints (MkCases arms _) = armsPoints arms
{-# COMPILE AGDA2HS keyPoints #-}

-- ---------------------------------------------------------------------------
-- The region's tree

data Tree : Set where
  Exit : Integer → Tree
  Pass : Integer → Tree → Tree
  IfX  : Integer → XC → Tree → Tree → Tree
  TabX : Integer → XE → Cases → List (Integer × Tree) → Tree   -- a switch on a value in x
{-# COMPILE AGDA2HS Tree #-}

-- Where the tree leaves for a value of x (nothing: a switch has no case
-- for it).
mutual
  runTree : Tree → Integer → Maybe Integer
  runTree (Exit a)          _ = Just a
  runTree (Pass _ t)        v = runTree t v
  runTree (IfX _ c t f)     v = if nonzeroI (condXI c v) then runTree t v else runTree f v
  runTree (TabX _ q cs arms) v = runArm arms (caseFor cs (evalXI q v)) v

  runArm : List (Integer × Tree) → Maybe Integer → Integer → Maybe Integer
  runArm _    Nothing  _ = Nothing
  runArm arms (Just t) v = runPick arms t v

  runPick : List (Integer × Tree) → Integer → Integer → Maybe Integer
  runPick []                _ _ = Nothing
  runPick ((s , st) ∷ arms) t v = if s == t then runTree st v else runPick arms t v
{-# COMPILE AGDA2HS runTree #-}
{-# COMPILE AGDA2HS runArm #-}
{-# COMPILE AGDA2HS runPick #-}

mutual
  pointsT : Tree → List Integer
  pointsT (Exit _)           = []
  pointsT (Pass _ t)         = pointsT t
  pointsT (IfX _ c t f)      = pointsX c ++ pointsT t ++ pointsT f
  pointsT (TabX _ q cs arms) = pullX q (keyPoints cs) ++ pointsArms arms

  pointsArms : List (Integer × Tree) → List Integer
  pointsArms []              = []
  pointsArms ((_ , t) ∷ arms) = pointsT t ++ pointsArms arms
{-# COMPILE AGDA2HS pointsT #-}
{-# COMPILE AGDA2HS pointsArms #-}

-- The blocks the region passes through, after the root.
mutual
  innerT : Tree → List Integer
  innerT (Exit _)          = []
  innerT (Pass a t)        = a ∷ innerT t
  innerT (IfX a _ t f)     = a ∷ innerT t ++ innerT f
  innerT (TabX a _ _ arms) = a ∷ innerArms arms

  innerArms : List (Integer × Tree) → List Integer
  innerArms []              = []
  innerArms ((_ , t) ∷ arms) = innerT t ++ innerArms arms
{-# COMPILE AGDA2HS innerT #-}
{-# COMPILE AGDA2HS innerArms #-}

-- Below the root (whose statements stay).
innerKids : Tree → List Integer
innerKids (Exit _)          = []
innerKids (Pass _ t)        = innerT t
innerKids (IfX _ _ t f)     = innerT t ++ innerT f
innerKids (TabX _ _ _ arms) = innerArms arms
{-# COMPILE AGDA2HS innerKids #-}

-- ---------------------------------------------------------------------------
-- What registers hold (Prop's bindings: each name, the register and the
-- expression of its value)

-- Each register e reads is bound, or one not set since (not in d).
-- Of its width (the Typing relation, decided): so its value is a word.
typedE : Expr → Bool
typedE (Const w k)   = leI 0 k && ltI k (pow2 (bitsI w))
typedE (RegE _)      = True
typedE (MemE _ a)    = typedE a
typedE (Bin _ a b)   = typedE a && typedE b && eqW (widthOf a) (widthOf b)
typedE (Shift _ a c) = typedE a && typedE c
typedE (Rel _ a b)   = typedE a && typedE b && eqW (widthOf a) (widthOf b)
typedE (Logic _ a b) = typedE a && typedE b && eqW (widthOf a) W1 && eqW (widthOf b) W1
typedE (Not a)       = typedE a && eqW (widthOf a) W1
typedE (Un _ a)      = typedE a
typedE (ZExt w a)    = typedE a && ltW (widthOf a) w
typedE (SExt w a)    = typedE a && ltW (widthOf a) w
typedE (Trunc w a)   = typedE a && ltW w (widthOf a)
typedE (Sel c a b)   = typedE c && typedE a && typedE b && eqW (widthOf c) W1 && eqW (widthOf a) (widthOf b)
typedE (Unk _ _)     = True
{-# COMPILE AGDA2HS typedE #-}

readsOk : Env → List String → Expr → Bool
readsOk env d e = all (λ r → isJust (lookupE r env) || not (elem (regName r) d)) (regsOf e)
{-# COMPILE AGDA2HS readsOk #-}

-- An expression in the registers as they are, as one in what env and the
-- names not dirty say (Cases.hs's substEnv), where it is that.
substR : MachineI → Env → List String → Expr → Maybe Expr
substR mi env d e =
  if readsOk env d e && typedE (substWith (λ r → lookupE r env) e)
    then Just (simplifyT mi (substWith (λ r → lookupE r env) e)) else Nothing
{-# COMPILE AGDA2HS substR #-}

small : Expr → Bool
small e = leI (exprSize 200 e) 200
{-# COMPILE AGDA2HS small #-}

-- No load and no unknown (Cases.hs's pureE): only such values are kept.
pureV : Expr → Bool
pureV e = not (hasMem e) && not (hasUnk e)
{-# COMPILE AGDA2HS pureV #-}

anyIn : List String → List String → Bool
anyIn ns ov = any (λ n → elem n ov) ns
{-# COMPILE AGDA2HS anyIn #-}

-- The root's statements: a register set to a value of others, while none
-- of them is set again (Cases.hs's known; anything else forgets all).
forgetK : List String → Env → Env
forgetK ov env = filterWithKeyNM (λ k b → not (elem k ov) && not (anyIn (map regName (regsOf (bVal b))) ov)) env
{-# COMPILE AGDA2HS forgetK #-}

knownSet : Reg → List String → Env → Maybe Expr → Env
knownSet _ _  env Nothing  = env
knownSet q ov env (Just e) =
  if small e && eqW (widthOf e) (regW q) && not (anyIn (map regName (regsOf e)) ov) then insertNM (regName q) (MkBind q e) env else env
{-# COMPILE AGDA2HS knownSet #-}

knownS : LiveCfg → Env → Stmt → Env
knownS cfg env (Assign r e)    =
  knownSet r (lcOverlaps cfg (regName r)) (forgetK (lcOverlaps cfg (regName r)) env) (if pureV e then substR (lcMachine cfg) env [] e else Nothing)
knownS _   _   (Store _ _)     = emptyNM
knownS _   _   Ret             = emptyNM
knownS _   _   (Call _ _ _ _)  = emptyNM
knownS _   _   (Goto _)        = emptyNM
knownS _   _   (IfGoto _ _)    = emptyNM
knownS _   _   (Switch _ _)    = emptyNM
knownS _   _   (Intrinsic _)   = emptyNM
knownS _   _   (Comment _)     = emptyNM
knownS _   _   (Todo _ _)      = emptyNM
{-# COMPILE AGDA2HS knownS #-}

knownAll : LiveCfg → Env → List Stmt → Env
knownAll _   env []       = env
knownAll cfg env (s ∷ ss) = knownAll cfg (knownS cfg env s) ss
{-# COMPILE AGDA2HS knownAll #-}

-- A region's block: only registers set, each to a value in what they held
-- at the root's end.
dropK : List String → Env → Env
dropK ov env = filterWithKeyNM (λ k _ → not (elem k ov)) env
{-# COMPILE AGDA2HS dropK #-}

mutual
  setsR : LiveCfg → Env → List String → List Stmt → Maybe (Env × List String)
  setsR _   env d []                  = Just (env , d)
  setsR cfg env d (Assign r e ∷ ss)   = setR cfg env d r ss (if pureV e then substR (lcMachine cfg) env d e else Nothing)
  setsR _   _   _ (Store _ _ ∷ _)     = Nothing
  setsR _   _   _ (Ret ∷ _)           = Nothing
  setsR _   _   _ (Call _ _ _ _ ∷ _)  = Nothing
  setsR _   _   _ (Goto _ ∷ _)        = Nothing
  setsR _   _   _ (IfGoto _ _ ∷ _)    = Nothing
  setsR _   _   _ (Switch _ _ ∷ _)    = Nothing
  setsR _   _   _ (Intrinsic _ ∷ _)   = Nothing
  setsR _   _   _ (Comment _ ∷ _)     = Nothing
  setsR _   _   _ (Todo _ _ ∷ _)      = Nothing

  setR : LiveCfg → Env → List String → Reg → List Stmt → Maybe Expr → Maybe (Env × List String)
  setR _   _   _ _ _  Nothing  = Nothing
  setR cfg env d r ss (Just e) =
    if small e && eqW (widthOf e) (regW r)
      then setsR cfg (insertNM (regName r) (MkBind r e) (dropK (lcOverlaps cfg (regName r)) env)) (lcOverlaps cfg (regName r) ++ d) ss
      else Nothing
{-# COMPILE AGDA2HS setsR #-}
{-# COMPILE AGDA2HS setR #-}

-- The tree from a block on (a block the root's tree already passed, the
-- root, a target of the cases, or one that is not only sets and a test or
-- a jump, is where it leaves).
record Region : Set where
  no-eta-equality
  constructor MkRegion
  field
    rgCfg     : LiveCfg
    rgByA     : AddrMap Block
    rgRoot    : Integer
    rgTargets : List Integer
    rgX       : Expr
open Region public
{-# COMPILE AGDA2HS Region #-}

mutual
  treeAt : Region → Fuel → List Integer → Env → List String → Integer → Tree
  treeAt _  Done     _    _   _ a = Exit a
  treeAt rg (More n) path env d a =
    if a == rgRoot rg || elem a path || elem a (rgTargets rg) then Exit a
    else treeBlock rg n path a (lookupM a (rgByA rg)) env d

  treeBlock : Region → Fuel → List Integer → Integer → Maybe Block → Env → List String → Tree
  treeBlock _  _ _    a Nothing  _   _ = Exit a
  treeBlock rg n path a (Just b) env d = treeSets rg n path a (bTerm b) (setsR (rgCfg rg) env d (bStmts b))

  treeSets : Region → Fuel → List Integer → Integer → Term → Maybe (Env × List String) → Tree
  treeSets _  _ _    a _ Nothing           = Exit a
  treeSets rg n path a t (Just (env , d)) = treeTerm rg n path a env d t

  treeTerm : Region → Fuel → List Integer → Integer → Env → List String → Term → Tree
  treeTerm rg n path a env d (TIf c y m)  = treeIf rg n path a env d y m (condIn rg env d c)
  treeTerm rg n path a env d (TFall m)    = Pass a (treeAt rg n (a ∷ path) env d m)
  treeTerm rg n path a env d (TGoto m)    = Pass a (treeAt rg n (a ∷ path) env d m)
  treeTerm _  _ _    a _   _ (TRet _)     = Exit a
  treeTerm rg n path a env d (TSwitch e cs) = treeTab rg n path a env d cs (xeIn rg env d e)
  treeTerm _  _ _    a _   _ TEnd         = Exit a

  treeIf : Region → Fuel → List Integer → Integer → Env → List String → Integer → Integer → Maybe XC → Tree
  treeIf _  _ _    a _   _ _ _ Nothing  = Exit a
  treeIf rg n path a env d y m (Just q) = IfX a q (treeAt rg n (a ∷ path) env d y) (treeAt rg n (a ∷ path) env d m)

  treeTab : Region → Fuel → List Integer → Integer → Env → List String → Cases → Maybe XE → Tree
  treeTab _  _ _    a _   _ _  Nothing  = Exit a
  treeTab rg n path a env d cs (Just q) = TabX a q cs (treeArms rg n (a ∷ path) env d (caseTargets cs))

  treeArms : Region → Fuel → List Integer → Env → List String → List Integer → List (Integer × Tree)
  treeArms _  _ _    _   _ []       = []
  treeArms rg n path env d (t ∷ ts) = (t , treeAt rg n path env d t) ∷ treeArms rg n path env d ts

  xeIn : Region → Env → List String → Expr → Maybe XE
  xeIn rg env d e = xeOf (rgX rg) (substR (lcMachine (rgCfg rg)) env d e)

  xeOf : Expr → Maybe Expr → Maybe XE
  xeOf _ Nothing  = Nothing
  xeOf x (Just e) = toXE x e

  condIn : Region → Env → List String → Expr → Maybe XC
  condIn rg env d c = condOf (rgX rg) (substR (lcMachine (rgCfg rg)) env d c)

  condOf : Expr → Maybe Expr → Maybe XC
  condOf _ Nothing  = Nothing
  condOf x (Just c) = toXC x c
{-# COMPILE AGDA2HS treeAt #-}
{-# COMPILE AGDA2HS treeBlock #-}
{-# COMPILE AGDA2HS treeSets #-}
{-# COMPILE AGDA2HS treeTerm #-}
{-# COMPILE AGDA2HS treeIf #-}
{-# COMPILE AGDA2HS treeTab #-}
{-# COMPILE AGDA2HS treeArms #-}
{-# COMPILE AGDA2HS xeIn #-}
{-# COMPILE AGDA2HS xeOf #-}
{-# COMPILE AGDA2HS condIn #-}
{-# COMPILE AGDA2HS condOf #-}

rootIf : Region → Fuel → Env → Integer → Integer → Maybe XC → Maybe Tree
rootIf _  _ _   _ _ Nothing  = Nothing
rootIf rg n env y m (Just q) =
  Just (IfX (rgRoot rg) q (treeAt rg n (rgRoot rg ∷ []) env [] y) (treeAt rg n (rgRoot rg ∷ []) env [] m))
{-# COMPILE AGDA2HS rootIf #-}

-- The root's tree: its own test, then the region.
rootTab : Region → Fuel → Env → Cases → Maybe XE → Maybe Tree
rootTab _  _ _   _  Nothing  = Nothing
rootTab rg n env cs (Just q) = Just (TabX (rgRoot rg) q cs (treeArms rg n (rgRoot rg ∷ []) env [] (caseTargets cs)))
{-# COMPILE AGDA2HS rootTab #-}

rootTree : Region → Fuel → Env → Term → Maybe Tree
rootTree rg n env (TIf c y m)   = rootIf rg n env y m (condIn rg env [] c)
rootTree _  _ _   (TRet _)      = Nothing
rootTree _  _ _   (TFall _)     = Nothing
rootTree _  _ _   (TGoto _)     = Nothing
rootTree rg n env (TSwitch e cs) = rootTab rg n env cs (xeIn rg env [] e)
rootTree _  _ _   TEnd          = Nothing
{-# COMPILE AGDA2HS rootTree #-}

-- ---------------------------------------------------------------------------
-- The check

-- Both go to one place.
eqMM : Maybe Integer → Maybe Integer → Bool
eqMM (Just b) (Just a) = eqI b a
eqMM (Just _) Nothing  = False
eqMM Nothing  _        = False
{-# COMPILE AGDA2HS eqMM #-}

inRange : Expr → Integer → Bool
inRange x p = leI 0 p && ltI p (pow2 (bitsI (widthOf x)))
{-# COMPILE AGDA2HS inRange #-}

-- At every point, the tree goes where the cases send the value.
agreesAt : Expr → Cases → Tree → List Integer → Bool
agreesAt x cs t ps = all (λ p → not (inRange x p) || eqMM (caseFor cs p) (runTree t p)) (0 ∷ ps)
{-# COMPILE AGDA2HS agreesAt #-}

assignsOf : List Stmt → List Reg
assignsOf []                = []
assignsOf (Assign r _ ∷ ss) = r ∷ assignsOf ss
assignsOf (Store _ _ ∷ ss)    = assignsOf ss
assignsOf (Ret ∷ ss)          = assignsOf ss
assignsOf (Call _ _ _ _ ∷ ss) = assignsOf ss
assignsOf (Goto _ ∷ ss)       = assignsOf ss
assignsOf (IfGoto _ _ ∷ ss)   = assignsOf ss
assignsOf (Switch _ _ ∷ ss)   = assignsOf ss
assignsOf (Intrinsic _ ∷ ss)  = assignsOf ss
assignsOf (Comment _ ∷ ss)    = assignsOf ss
assignsOf (Todo _ _ ∷ ss)     = assignsOf ss
{-# COMPILE AGDA2HS assignsOf #-}

-- What the region's blocks set is dead where the switch goes.
deadAt : LiveCfg → AddrMap Block → AddrMap NameSet → List Integer → Reg → Bool
deadAt cfg byA starts ts r = all (λ t → not (anyLive (succNeeds cfg byA starts t) (lcOverlaps cfg (regName r)))) ts
{-# COMPILE AGDA2HS deadAt #-}

innerDead : LiveCfg → AddrMap Block → AddrMap Block → AddrMap NameSet → List Integer → Integer → Bool
innerDead cfg byIn byOut starts ts a = maybe True (λ b → all (deadAt cfg byOut starts ts) (assignsOf (bStmts b))) (lookupM a byIn)
{-# COMPILE AGDA2HS innerDead #-}

setTermAt : Integer → Term → Block → Block
setTermAt a t b = if bStart b == a then MkBlock (bStart b) (bStmts b) t else b
{-# COMPILE AGDA2HS setTermAt #-}


pureX : Expr → Bool
pureX x = total x && not (hasMem x) && typedE x
{-# COMPILE AGDA2HS pureX #-}

checkTree : LiveCfg → List Block → List Block → AddrMap NameSet → Expr → Cases → Maybe Tree → Bool
checkTree _   _  _   _  _ _  Nothing  = False
checkTree cfg bs out lv x cs (Just t) =
  agreesAt x cs t (pointsT t ++ keyPoints cs)
  && all (innerDead cfg (byAddr bs) (byAddr out) (startsOf cfg lv out) (caseTargets cs)) (innerKids t)
  && validLive cfg out lv
{-# COMPILE AGDA2HS checkTree #-}

-- The region from the root a0, if it is the switch on x with these cases.
regionOf : LiveCfg → List Block → Integer → Expr → Cases → Region
regionOf cfg bs a0 x cs = MkRegion cfg (byAddr bs) a0 (caseTargets cs) x
{-# COMPILE AGDA2HS regionOf #-}

treeOf : LiveCfg → List Block → Integer → Expr → Cases → Maybe Block → Maybe Tree
treeOf _   _  _  _ _  Nothing   = Nothing
treeOf cfg bs a0 x cs (Just b0) =
  rootTree (regionOf cfg bs a0 x cs) (fuelL bs (More Done)) (knownAll cfg emptyNM (bStmts b0)) (bTerm b0)
{-# COMPILE AGDA2HS treeOf #-}

casesOut : Integer → Expr → Cases → List Block → List Block
casesOut a0 x cs bs = map (setTermAt a0 (TSwitch x cs)) bs
{-# COMPILE AGDA2HS casesOut #-}

-- The blocks with the root ending in the switch, and dse's of them, where
-- the check passes.
casesStep : LiveCfg → List Block → Integer → Expr → Cases → Maybe (List Block)
casesStep cfg bs a0 x cs =
  if pureX x && checkTree cfg bs (casesOut a0 x cs bs) (liveness cfg (casesOut a0 x cs bs)) x cs
                  (treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs)))
    then Just (map (dseWith cfg (liveness cfg (casesOut a0 x cs bs))) (casesOut a0 x cs bs))
    else Nothing
{-# COMPILE AGDA2HS casesStep #-}
