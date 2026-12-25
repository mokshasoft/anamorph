-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- One variable per pointer (plan 0.16, section 3): the renaming of
-- core/Disasm/Decompile/Webs.hs's splitPointers, compiled, and checked as
-- it is made. Which definitions are one web, and which webs are pointers
-- and get a name of their own, the Haskell works out (nothing here depends
-- on how): it gives the name each definition gets (wcDef). Here every read
-- is renamed by what is known at it of the output's names, and where that
-- is not one name holding the value, the code is left as it was.
--
-- What is known, of each name x of the input, at a point: the output's
-- name that holds x's value (Full n), or holds it in the low w bits (Part n
-- w: what reads x at that width reads alike), or none (Gone). Where nothing
-- is said, x holds it itself. At the start of each block, what every path
-- into it knows (a fixpoint, within fuel); then checked: every read finds
-- its name; a call sees what it reads, and its results are read from what
-- it gives; and where the code goes past the function (and at an end), the
-- machine's registers are themselves.
--
-- What differs from Webs.hs:
--  * A call by the convention changes the registers it clobbers in the
--    output too: a register read after such a call is read as the call
--    left it (the Haskell read the variable of the value before it, which
--    the call does not keep).
--  * Where the check fails, nothing is renamed.
module Anamorph.Flow.Webs where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.Flow.FixCall using (paramRegsRd; Sigs)
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (eqI; addI)
open import Anamorph.Prim.Names
open import Haskell.Data.Maybe using (fromMaybe)
open import Anamorph.Flow.Live using (byAddr)
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.Flow.Control using (fuelL)

-- ---------------------------------------------------------------------------
-- What the pass is given

record WebCfg : Set where
  no-eta-equality
  constructor MkWebCfg
  field
    -- the name a definition gets: its block, its statement (counted
    -- without the copies of a variable to itself, which go), the variable
    wcDef    : Integer → Integer → String → String
    wcClob   : Conv → List String   -- ^ callClobbers
    -- the machine's registers: what a helper with its own convention, and
    -- the code past the function, may read
    wcRegs   : List Reg
    -- what else a call by the convention reads, by its target (an indirect
    -- call: the frame's slots that are variables)
    wcCallRd : Expr → List Reg
    wcEntry  : Integer
    wcSigs   : Sigs   -- ^ each target's parameters (Flow.FixCall)
open WebCfg public
{-# COMPILE AGDA2HS WebCfg #-}

-- ---------------------------------------------------------------------------
-- What is known of a name

data Fact : Set where
  Full : String → Fact
  Part : String → W → Fact
  Gone : Fact
{-# COMPILE AGDA2HS Fact #-}

Facts : Set
Facts = NameMap Fact
{-# COMPILE AGDA2HS Facts #-}

factOf : Facts → String → Fact
factOf m x = fromMaybe (Full x) (lookupNM x m)
{-# COMPILE AGDA2HS factOf #-}

-- Does the fact rest on the output's name n?
targets : String → Fact → Bool
targets n (Full k)   = k == n
targets n (Part k _) = k == n
targets _ Gone       = False
{-# COMPILE AGDA2HS targets #-}

-- What is known of k once the output's name n is written for the input's
-- x: what rested on n is gone.
killStep : String → String → Facts → String → Facts → Facts
killStep x n m k acc = if not (k == x) && targets n (factOf m k) then insertNM k Gone acc else acc
{-# COMPILE AGDA2HS killStep #-}

killKeys : String → String → Facts → List String → Facts → Facts
killKeys _ _ _ []       acc = acc
killKeys x n m (k ∷ ks) acc = killStep x n m k (killKeys x n m ks acc)
{-# COMPILE AGDA2HS killKeys #-}

-- The output's name n is written (for the input's x): what rested on it,
-- of every other name, is gone (n itself, where nothing was said of it,
-- held its own value).
killAt : String → String → Facts → Facts
killAt x n m = killKeys x n m (keysNM m) (if x == n || memberNM n m then m else insertNM n Gone m)
{-# COMPILE AGDA2HS killAt #-}

-- x is defined, and the output's n holds it (at width w).
assignF : String → String → W → Facts → Facts
assignF x n w m = insertNM x (Part n w) (killAt x n m)
{-# COMPILE AGDA2HS assignF #-}

-- What a copy of x to itself at width w leaves known of x.
downW : W → Fact → Fact
downW w (Full n)   = Part n w
downW w (Part n v) = if eqW v w then Part n w else Gone
downW _ Gone       = Gone
{-# COMPILE AGDA2HS downW #-}

-- After a call that changes the names ks: each holds what the call gave
-- (in both), and what rested on them is gone.
anyTargets : List String → Fact → Bool
anyTargets []       _ = False
anyTargets (k ∷ ks) f = targets k f || anyTargets ks f
{-# COMPILE AGDA2HS anyTargets #-}

clobKeys : List String → Facts → List String → Facts → Facts
clobKeys _  _ []       acc = acc
clobKeys ks m (k ∷ l) acc =
  if not (elem k ks) && anyTargets ks (factOf m k) then insertNM k Gone (clobKeys ks m l acc) else clobKeys ks m l acc
{-# COMPILE AGDA2HS clobKeys #-}

setFull : List String → Facts → Facts
setFull []       m = m
setFull (k ∷ ks) m = insertNM k (Full k) (setFull ks m)
{-# COMPILE AGDA2HS setFull #-}

clobFacts : List String → Facts → Facts
clobFacts ks m = setFull ks (clobKeys ks m (keysNM m) m)
{-# COMPILE AGDA2HS clobFacts #-}

-- ---------------------------------------------------------------------------
-- Reads

-- Can a read of a register be said in the output?
okFact : W → Fact → Bool
okFact _ (Full _)   = True
okFact w (Part _ v) = eqW v w
okFact _ Gone       = False
{-# COMPILE AGDA2HS okFact #-}

nameFact : String → Fact → String
nameFact _ (Full n)   = n
nameFact _ (Part n _) = n
nameFact x Gone       = x
{-# COMPILE AGDA2HS nameFact #-}

renR : Facts → Reg → Reg
renR m r = MkReg (nameFact (regName r) (factOf m (regName r))) (regW r)
{-# COMPILE AGDA2HS renR #-}

renE : Facts → Expr → Expr
renE _ (Const w k)   = Const w k
renE m (RegE r)      = RegE (renR m r)
renE m (MemE w a)    = MemE w (renE m a)
renE m (Bin o a b)   = Bin o (renE m a) (renE m b)
renE m (Shift o a b) = Shift o (renE m a) (renE m b)
renE m (Rel o a b)   = Rel o (renE m a) (renE m b)
renE m (Logic o a b) = Logic o (renE m a) (renE m b)
renE m (Not a)       = Not (renE m a)
renE m (Un o a)      = Un o (renE m a)
renE m (ZExt w a)    = ZExt w (renE m a)
renE m (SExt w a)    = SExt w (renE m a)
renE m (Trunc w a)   = Trunc w (renE m a)
renE m (Sel c a b)   = Sel (renE m c) (renE m a) (renE m b)
renE _ (Unk w s)     = Unk w s
{-# COMPILE AGDA2HS renE #-}

okE : Facts → Expr → Bool
okE _ (Const _ _)   = True
okE m (RegE r)      = okFact (regW r) (factOf m (regName r))
okE m (MemE _ a)    = okE m a
okE m (Bin _ a b)   = okE m a && okE m b
okE m (Shift _ a b) = okE m a && okE m b
okE m (Rel _ a b)   = okE m a && okE m b
okE m (Logic _ a b) = okE m a && okE m b
okE m (Not a)       = okE m a
okE m (Un _ a)      = okE m a
okE m (ZExt _ a)    = okE m a
okE m (SExt _ a)    = okE m a
okE m (Trunc _ a)   = okE m a
okE m (Sel c a b)   = okE m c && okE m a && okE m b
okE _ (Unk _ _)     = True
{-# COMPILE AGDA2HS okE #-}

-- The output has the register under its own name, at its width.
sameAt : String → W → Fact → Bool
sameAt x _ (Full n)   = n == x
sameAt x w (Part n v) = n == x && eqW v w
sameAt _ _ Gone       = False
{-# COMPILE AGDA2HS sameAt #-}

sees : Facts → List Reg → Bool
sees _ []       = True
sees m (r ∷ rs) = sameAt (regName r) (regW r) (factOf m (regName r)) && sees m rs
{-# COMPILE AGDA2HS sees #-}

renArg : Facts → Arg → Arg
renArg m a = MkArg (argReg a) (renE m (argVal a))
{-# COMPILE AGDA2HS renArg #-}

okArgs : Facts → List Arg → Bool
okArgs _ []       = True
okArgs m (a ∷ xs) = okE m (argVal a) && okArgs m xs
{-# COMPILE AGDA2HS okArgs #-}

-- The callee's registers its results are read from.
okRes : Facts → List Res → Bool
okRes _ []       = True
okRes m (r ∷ rs) = sameAt (regName (resReg r)) (regW (resReg r)) (factOf m (regName (resReg r))) && okRes m rs
{-# COMPILE AGDA2HS okRes #-}

-- ---------------------------------------------------------------------------
-- A statement

-- A copy of a variable to itself (Webs.hs's toItself): it goes.
isSelfE : Reg → Expr → Bool
isSelfE r (RegE x)      = regName r == regName x
isSelfE _ (Const _ _)   = False
isSelfE _ (MemE _ _)    = False
isSelfE _ (Bin _ _ _)   = False
isSelfE _ (Shift _ _ _) = False
isSelfE _ (Rel _ _ _)   = False
isSelfE _ (Logic _ _ _) = False
isSelfE _ (Not _)       = False
isSelfE _ (Un _ _)      = False
isSelfE _ (ZExt _ _)    = False
isSelfE _ (SExt _ _)    = False
isSelfE _ (Trunc _ _)   = False
isSelfE _ (Sel _ _ _)   = False
isSelfE _ (Unk _ _)     = False
{-# COMPILE AGDA2HS isSelfE #-}

isSelf : Stmt → Bool
isSelf (Assign r e)     = isSelfE r e
isSelf (Store _ _)      = False
isSelf Ret              = False
isSelf (Call _ _ _ _)   = False
isSelf (Goto _)         = False
isSelf (IfGoto _ _)     = False
isSelf (Switch _ _)     = False
isSelf (Intrinsic _)    = False
isSelf (Comment _)      = False
isSelf (Todo _ _)       = False
{-# COMPILE AGDA2HS isSelf #-}

-- The copy to itself: what is known of the variable after it.
selfE : Reg → Expr → Facts → Facts
selfE r (RegE x)      m = insertNM (regName r) (if eqW (regW r) (regW x) then downW (regW r) (factOf m (regName r)) else Gone) m
selfE _ (Const _ _)   m = m
selfE _ (MemE _ _)    m = m
selfE _ (Bin _ _ _)   m = m
selfE _ (Shift _ _ _) m = m
selfE _ (Rel _ _ _)   m = m
selfE _ (Logic _ _ _) m = m
selfE _ (Not _)       m = m
selfE _ (Un _ _)      m = m
selfE _ (ZExt _ _)    m = m
selfE _ (SExt _ _)    m = m
selfE _ (Trunc _ _)   m = m
selfE _ (Sel _ _ _)   m = m
selfE _ (Unk _ _)     m = m
{-# COMPILE AGDA2HS selfE #-}

resFacts : WebCfg → Integer → Integer → List Res → Facts → Facts
resFacts _ _ _ []       m = m
resFacts cfg a i (r ∷ rs) m = resFacts cfg a i rs (assignF (regName (resVar r)) (wcDef cfg a i (regName (resVar r))) (regW (resVar r)) m)
{-# COMPILE AGDA2HS resFacts #-}

-- What is known after a statement (the a-th block's i-th).
factsS : WebCfg → Integer → Integer → Facts → Stmt → Facts
factsS cfg a i m (Assign r e)       =
  if isSelfE r e then selfE r e m else assignF (regName r) (wcDef cfg a i (regName r)) (regW r) m
factsS cfg a i m (Call _ c _ rs) = resFacts cfg a i rs (clobFacts (wcClob cfg c) m)
factsS _ _ _ m (Store _ _)        = m
factsS _ _ _ m Ret                = m
factsS _ _ _ m (Goto _)           = m
factsS _ _ _ m (IfGoto _ _)       = m
factsS _ _ _ m (Switch _ _)       = m
factsS _ _ _ m (Intrinsic _)      = m
factsS _ _ _ m (Comment _)        = m
factsS _ _ _ m (Todo _ _)         = m
{-# COMPILE AGDA2HS factsS #-}

renRes : WebCfg → Integer → Integer → Res → Res
renRes cfg a i r = MkRes (resReg r) (MkReg (wcDef cfg a i (regName (resVar r))) (regW (resVar r)))
{-# COMPILE AGDA2HS renRes #-}

-- The statement in the output.
renS : WebCfg → Integer → Integer → Facts → Stmt → List Stmt
renS cfg a i m (Assign r e)       =
  if isSelfE r e then [] else Assign (MkReg (wcDef cfg a i (regName r)) (regW r)) (renE m e) ∷ []
renS _ _ _ m (Store x e)        = Store (renE m x) (renE m e) ∷ []
renS cfg a i m (Call t c args rs) = Call (renE m t) c (map (renArg m) args) (map (renRes cfg a i) rs) ∷ []
renS _ _ _ _ Ret                = Ret ∷ []
renS _ _ _ _ (Goto g)           = Goto g ∷ []
renS _ _ _ m (IfGoto c g)       = IfGoto (renE m c) g ∷ []
renS _ _ _ m (Switch e ts)      = Switch (renE m e) ts ∷ []
renS _ _ _ _ (Intrinsic s)      = Intrinsic s ∷ []
renS _ _ _ _ (Comment s)        = Comment s ∷ []
renS _ _ _ _ (Todo s r)         = Todo s r ∷ []
{-# COMPILE AGDA2HS renS #-}

callSees : WebCfg → Facts → Expr → List Arg → Conv → Bool
callSees cfg m t args (Std _) = sees m (wcCallRd cfg t ++ paramRegsRd (wcSigs cfg) t args)
callSees cfg m t args (Own _) = sees m (wcCallRd cfg t ++ paramRegsRd (wcSigs cfg) t args) && sees m (wcRegs cfg)
{-# COMPILE AGDA2HS callSees #-}

-- Can the statement be said in the output?
okS : WebCfg → Facts → Stmt → Bool
okS _ m (Assign r e)       = isSelfE r e || okE m e
okS _ m (Store x e)        = okE m x && okE m e
okS cfg m (Call t c args rs) =
  okE m t && okArgs m args && callSees cfg m t args c && okRes (clobFacts (wcClob cfg c) m) rs
okS _ _ Ret                = True
okS _ _ (Goto _)           = True
okS _ _ (IfGoto _ _)       = True
okS _ _ (Switch _ _)       = True
okS _ _ (Intrinsic _)      = True
okS _ _ (Comment _)        = True
okS _ _ (Todo _ _)         = True
{-# COMPILE AGDA2HS okS #-}

nextI : Integer → Stmt → Integer
nextI i s = if isSelf s then i else addI i 1
{-# COMPILE AGDA2HS nextI #-}

-- ---------------------------------------------------------------------------
-- A block

walkF : WebCfg → Integer → Integer → Facts → List Stmt → Facts
walkF _ _ _ m []       = m
walkF cfg a i m (s ∷ ss) = walkF cfg a (nextI i s) (factsS cfg a i m s) ss
{-# COMPILE AGDA2HS walkF #-}

walkR : WebCfg → Integer → Integer → Facts → List Stmt → List Stmt
walkR _ _ _ _ []       = []
walkR cfg a i m (s ∷ ss) = renS cfg a i m s ++ walkR cfg a (nextI i s) (factsS cfg a i m s) ss
{-# COMPILE AGDA2HS walkR #-}

walkOk : WebCfg → Integer → Integer → Facts → List Stmt → Bool
walkOk _ _ _ _ []       = True
walkOk cfg a i m (s ∷ ss) = okS cfg m s && walkOk cfg a (nextI i s) (factsS cfg a i m s) ss
{-# COMPILE AGDA2HS walkOk #-}

renT : Facts → Term → Term
renT m (TRet xs)     = TRet (map (renArg m) xs)
renT _ (TFall n)     = TFall n
renT _ (TGoto g)     = TGoto g
renT m (TIf c g n)   = TIf (renE m c) g n
renT m (TSwitch e ts) = TSwitch (renE m e) ts
renT _ TEnd          = TEnd
{-# COMPILE AGDA2HS renT #-}

okT : WebCfg → Facts → Term → Bool
okT _ m (TRet xs)     = okArgs m xs
okT _ _ (TFall _)     = True
okT _ _ (TGoto _)     = True
okT _ m (TIf c _ _)   = okE m c
okT _ m (TSwitch e _) = okE m e
okT cfg m TEnd          = sees m (wcRegs cfg)
{-# COMPILE AGDA2HS okT #-}

endFacts : WebCfg → Facts → Block → Facts
endFacts cfg m b = walkF cfg (bStart b) 0 m (bStmts b)
{-# COMPILE AGDA2HS endFacts #-}

-- ---------------------------------------------------------------------------
-- Where paths meet

meetF : Fact → Fact → Fact
meetF (Full n)   (Full k)   = if n == k then Full n else Gone
meetF (Full n)   (Part k w) = if n == k then Part k w else Gone
meetF (Full _)   Gone       = Gone
meetF (Part n w) (Full k)   = if n == k then Part n w else Gone
meetF (Part n w) (Part k v) = if n == k && eqW w v then Part n w else Gone
meetF (Part _ _) Gone       = Gone
meetF Gone       _          = Gone
{-# COMPILE AGDA2HS meetF #-}

meetM : Facts → Facts → Facts
meetM m1 m2 = fromListNM (map (λ x → (x , meetF (factOf m1 x) (factOf m2 x))) (keysNM m1 ++ keysNM m2))
{-# COMPILE AGDA2HS meetM #-}

meetAll : Maybe Facts → List Facts → Maybe Facts
meetAll acc            []       = acc
meetAll Nothing        (m ∷ ms) = meetAll (Just m) ms
meetAll (Just a)       (m ∷ ms) = meetAll (Just (meetM a m)) ms
{-# COMPILE AGDA2HS meetAll #-}

eqF : Fact → Fact → Bool
eqF (Full n)   (Full k)   = n == k
eqF (Full _)   (Part _ _) = False
eqF (Full _)   Gone       = False
eqF (Part _ _) (Full _)   = False
eqF (Part n w) (Part k v) = n == k && eqW w v
eqF (Part _ _) Gone       = False
eqF Gone       (Full _)   = False
eqF Gone       (Part _ _) = False
eqF Gone       Gone       = True
{-# COMPILE AGDA2HS eqF #-}

eqM : Facts → Facts → Bool
eqM m1 m2 = all (λ x → eqF (factOf m1 x) (factOf m2 x)) (keysNM m1 ++ keysNM m2)
{-# COMPILE AGDA2HS eqM #-}

eqMb : Maybe Facts → Maybe Facts → Bool
eqMb Nothing  Nothing  = True
eqMb Nothing  (Just _) = False
eqMb (Just _) Nothing  = False
eqMb (Just a) (Just b) = eqM a b
{-# COMPILE AGDA2HS eqMb #-}

-- What each block starts from: none yet (Nothing), or what is known.
Table : Set
Table = List (Integer × Maybe Facts)
{-# COMPILE AGDA2HS Table #-}

lookupT : Table → Integer → Maybe Facts
lookupT []        _ = Nothing
lookupT (kv ∷ t) a = if eqI (fst kv) a then snd kv else lookupT t a
{-# COMPILE AGDA2HS lookupT #-}

outsAt : WebCfg → Block → Maybe Facts → List (Integer × Facts)
outsAt _ _ Nothing  = []
outsAt cfg b (Just m) = map (λ s → (s , endFacts cfg m b)) (succsOf (bTerm b))
{-# COMPILE AGDA2HS outsAt #-}

allOuts : WebCfg → List Block → Table → List (Integer × Facts)
allOuts cfg bs t = (wcEntry cfg , emptyNM) ∷ concatMap (λ b → outsAt cfg b (lookupT t (bStart b))) bs
{-# COMPILE AGDA2HS allOuts #-}

into : Integer → List (Integer × Facts) → List Facts
into a os = map snd (filter (λ o → eqI (fst o) a) os)
{-# COMPILE AGDA2HS into #-}

stepWith : List Block → Table → List (Integer × Facts) → Table
stepWith bs t os = map (λ b → (bStart b , meetAll (lookupT t (bStart b)) (into (bStart b) os))) bs
{-# COMPILE AGDA2HS stepWith #-}

eqT : Table → Table → Bool
eqT []        []        = True
eqT []        (_ ∷ _)   = False
eqT (_ ∷ _)   []        = False
eqT (x ∷ xs) (y ∷ ys) = eqI (fst x) (fst y) && eqMb (snd x) (snd y) && eqT xs ys
{-# COMPILE AGDA2HS eqT #-}

-- To a fixpoint, within the fuel: where it is not reached, the check fails.
mutual
  settle : WebCfg → List Block → Fuel → Table → Table
  settle _ _ Done     t = t
  settle cfg bs (More n) t = settleBy cfg bs n t (stepWith bs t (allOuts cfg bs t))

  settleBy : WebCfg → List Block → Fuel → Table → Table → Table
  settleBy cfg bs n t t2 = if eqT t2 t then t else settle cfg bs n t2
{-# COMPILE AGDA2HS settle #-}
{-# COMPILE AGDA2HS settleBy #-}

tableOf : WebCfg → List Block → Table
tableOf cfg bs =
  settle cfg bs (fuelL (concatMap (λ b → b ∷ b ∷ b ∷ map (λ _ → b) (bStmts b)) bs) (More (More Done)))
         (map (λ b → (bStart b , Nothing)) bs)
{-# COMPILE AGDA2HS tableOf #-}

-- ---------------------------------------------------------------------------
-- The check

-- Does what holds at the end of a path hold of what the successor starts
-- from?
impF : Fact → Fact → Bool
impF _          Gone       = True
impF (Full n)   (Full k)   = n == k
impF (Full n)   (Part k _) = n == k
impF (Part _ _) (Full _)   = False
impF (Part n w) (Part k v) = n == k && eqW w v
impF Gone       (Full _)   = False
impF Gone       (Part _ _) = False
{-# COMPILE AGDA2HS impF #-}

impM : Facts → Facts → Bool
impM m1 m2 = all (λ x → impF (factOf m1 x) (factOf m2 x)) (keysNM m1 ++ keysNM m2)
{-# COMPILE AGDA2HS impM #-}

succIn : Facts → Maybe Facts → Bool
succIn _ Nothing   = False
succIn m (Just ms) = impM m ms
{-# COMPILE AGDA2HS succIn #-}

succAt : WebCfg → Table → Facts → Integer → Maybe Block → Bool
succAt cfg _ m _ Nothing  = sees m (wcRegs cfg)
succAt _ t m s (Just _) = succIn m (lookupT t s)
{-# COMPILE AGDA2HS succAt #-}

succsOK : WebCfg → List Block → Table → Facts → List Integer → Bool
succsOK _ _ _ _ []       = True
succsOK cfg bs t m (s ∷ ss) = succAt cfg t m s (lookupM s (byAddr bs)) && succsOK cfg bs t m ss
{-# COMPILE AGDA2HS succsOK #-}

blockAt : WebCfg → List Block → Table → Block → Maybe Facts → Bool
blockAt _ _ _ _ Nothing  = True
blockAt cfg bs t b (Just m) =
  walkOk cfg (bStart b) 0 m (bStmts b) && okT cfg (endFacts cfg m b) (bTerm b)
  && succsOK cfg bs t (endFacts cfg m b) (succsOf (bTerm b))
{-# COMPILE AGDA2HS blockAt #-}

blocksOK : WebCfg → List Block → Table → List Block → Bool
blocksOK _ _ _ []       = True
blocksOK cfg bs t (b ∷ xs) = blockAt cfg bs t b (lookupT t (bStart b)) && blocksOK cfg bs t xs
{-# COMPILE AGDA2HS blocksOK #-}

entryAt : Table → Integer → Maybe Block → Bool
entryAt _ _ Nothing  = True
entryAt t a (Just _) = succIn emptyNM (lookupT t a)
{-# COMPILE AGDA2HS entryAt #-}

checked : WebCfg → List Block → Table → Bool
checked cfg bs t = entryAt t (wcEntry cfg) (lookupM (wcEntry cfg) (byAddr bs)) && blocksOK cfg bs t bs
{-# COMPILE AGDA2HS checked #-}

-- ---------------------------------------------------------------------------
-- The pass

renB : WebCfg → Table → Block → Block
renB cfg t b =
  MkBlock (bStart b) (walkR cfg (bStart b) 0 (fromMaybe emptyNM (lookupT t (bStart b))) (bStmts b))
          (renT (endFacts cfg (fromMaybe emptyNM (lookupT t (bStart b))) b) (bTerm b))
{-# COMPILE AGDA2HS renB #-}

websWith : WebCfg → List Block → Table → Maybe (List Block)
websWith cfg bs t = if checked cfg bs t then Just (map (renB cfg t) bs) else Nothing
{-# COMPILE AGDA2HS websWith #-}

-- The blocks with each definition named as wcDef says, and each read by
-- what holds it; Nothing where that cannot be checked.
webs : WebCfg → List Block → Maybe (List Block)
webs cfg bs = websWith cfg bs (tableOf cfg bs)
{-# COMPILE AGDA2HS webs #-}
