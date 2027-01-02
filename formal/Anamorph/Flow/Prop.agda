-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Copy and constant propagation: Propagate.hs, ported
-- close to the Haskell and compiled by agda2hs in its place, on expressions
-- whose width is a value. A binding (a register and the value it holds) is
-- kept while every register it reads is unchanged; memory reads are never
-- copied or moved; a call keeps what the convention says it keeps. The
-- virtual registers (flags) are written nowhere: a binding holds each, and
-- where it would be lost it is first copied into a variable.
--
-- Recursion that is not on the data is given fuel (Anamorph.IR.Simplify's
-- Fuel, more than it could take): the flags copied before a flag, and the
-- work list of the modes' dataflow.
module Anamorph.Flow.Prop where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (isJust; fromMaybe; mapMaybe)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.EvalI using (MachineI; bitsI)
open import Anamorph.IR.Simplify using (simplifyT; cnst)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (visits; countF; predMap)
open import Anamorph.Flow.Target using (byAddr)
open import Anamorph.Prim using (addI; subI; mulI; divI; modI; pow2; eqI; ltI; leI)
open import Anamorph.Prim.Names

-- What propagation asks of the register file (Propagate.hs's RegModel).
record PropCfg : Set where
  no-eta-equality
  constructor MkPropCfg
  field
    pcIO          : String → Bool           -- ^ rmIO: read each time
    pcVirtual     : String → Bool           -- ^ rmVirtual: a flag, in no statement
    pcModes       : List String             -- ^ rmModes
    pcModesAtCalls : List (String × Integer) -- ^ rmModesAtCalls
    pcOverlaps    : String → List String    -- ^ rmOverlaps
    pcParts       : String → List String    -- ^ rmParts
    pcSplit       : String → List String    -- ^ rmSplit
    pcClobbers    : Conv → List String      -- ^ callClobbers
    pcRegAt       : String → Maybe Reg      -- ^ someRegOf
    pcMachine     : MachineI                -- ^ the simplifier's evaluator
open PropCfg public
{-# COMPILE AGDA2HS PropCfg #-}

callChanges : PropCfg → Conv → List Res → List String
callChanges cfg c res = pcClobbers cfg c ++ map (λ x → regName (resVar x)) res
{-# COMPILE AGDA2HS callChanges #-}

-- ---------------------------------------------------------------------------
-- Expressions

substWith : (Reg → Maybe Expr) → Expr → Expr
substWith _ (Const w k)   = Const w k
substWith f (RegE r)      = fromMaybe (RegE r) (f r)
substWith f (MemE w a)    = MemE w (substWith f a)
substWith f (Bin o a b)   = Bin o (substWith f a) (substWith f b)
substWith f (Shift o a b) = Shift o (substWith f a) (substWith f b)
substWith f (Rel o a b)   = Rel o (substWith f a) (substWith f b)
substWith f (Logic o a b) = Logic o (substWith f a) (substWith f b)
substWith f (Not a)       = Not (substWith f a)
substWith f (Un o a)      = Un o (substWith f a)
substWith f (ZExt w a)    = ZExt w (substWith f a)
substWith f (SExt w a)    = SExt w (substWith f a)
substWith f (Trunc w a)   = Trunc w (substWith f a)
substWith f (Sel c a b)   = Sel (substWith f c) (substWith f a) (substWith f b)
substWith _ (Unk w t)     = Unk w t
{-# COMPILE AGDA2HS substWith #-}

regsOf : Expr → List Reg
regsOf (Const _ _)   = []
regsOf (RegE r)      = r ∷ []
regsOf (MemE _ a)    = regsOf a
regsOf (Bin _ a b)   = regsOf a ++ regsOf b
regsOf (Shift _ a b) = regsOf a ++ regsOf b
regsOf (Rel _ a b)   = regsOf a ++ regsOf b
regsOf (Logic _ a b) = regsOf a ++ regsOf b
regsOf (Not a)       = regsOf a
regsOf (Un _ a)      = regsOf a
regsOf (ZExt _ a)    = regsOf a
regsOf (SExt _ a)    = regsOf a
regsOf (Trunc _ a)   = regsOf a
regsOf (Sel c a b)   = regsOf c ++ regsOf a ++ regsOf b
regsOf (Unk _ _)     = []
{-# COMPILE AGDA2HS regsOf #-}

hasMem : Expr → Bool
hasMem (Const _ _)   = False
hasMem (RegE _)      = False
hasMem (MemE _ _)    = True
hasMem (Bin _ a b)   = hasMem a || hasMem b
hasMem (Shift _ a b) = hasMem a || hasMem b
hasMem (Rel _ a b)   = hasMem a || hasMem b
hasMem (Logic _ a b) = hasMem a || hasMem b
hasMem (Not a)       = hasMem a
hasMem (Un _ a)      = hasMem a
hasMem (ZExt _ a)    = hasMem a
hasMem (SExt _ a)    = hasMem a
hasMem (Trunc _ a)   = hasMem a
hasMem (Sel c a b)   = hasMem c || hasMem a || hasMem b
hasMem (Unk _ _)     = False
{-# COMPILE AGDA2HS hasMem #-}

hasUnk : Expr → Bool
hasUnk (Const _ _)   = False
hasUnk (RegE _)      = False
hasUnk (MemE _ a)    = hasUnk a
hasUnk (Bin _ a b)   = hasUnk a || hasUnk b
hasUnk (Shift _ a b) = hasUnk a || hasUnk b
hasUnk (Rel _ a b)   = hasUnk a || hasUnk b
hasUnk (Logic _ a b) = hasUnk a || hasUnk b
hasUnk (Not a)       = hasUnk a
hasUnk (Un _ a)      = hasUnk a
hasUnk (ZExt _ a)    = hasUnk a
hasUnk (SExt _ a)    = hasUnk a
hasUnk (Trunc _ a)   = hasUnk a
hasUnk (Sel c a b)   = hasUnk c || hasUnk a || hasUnk b
hasUnk (Unk _ _)     = True
{-# COMPILE AGDA2HS hasUnk #-}

-- Unknown whatever the registers hold.
alwaysUnk : Expr → Bool
alwaysUnk (Const _ _)   = False
alwaysUnk (RegE _)      = False
alwaysUnk (MemE _ a)    = alwaysUnk a
alwaysUnk (Bin _ a b)   = alwaysUnk a || alwaysUnk b
alwaysUnk (Shift _ a b) = alwaysUnk a || alwaysUnk b
alwaysUnk (Rel _ a b)   = alwaysUnk a || alwaysUnk b
alwaysUnk (Logic _ a _) = alwaysUnk a
alwaysUnk (Not a)       = alwaysUnk a
alwaysUnk (Un _ a)      = alwaysUnk a
alwaysUnk (ZExt _ a)    = alwaysUnk a
alwaysUnk (SExt _ a)    = alwaysUnk a
alwaysUnk (Trunc _ a)   = alwaysUnk a
alwaysUnk (Sel c a b)   = alwaysUnk c || (alwaysUnk a && alwaysUnk b)
alwaysUnk (Unk _ _)     = True
{-# COMPILE AGDA2HS alwaysUnk #-}

-- The number of nodes, counted up to a bound; widenings and narrowings are
-- free.
sizeE : Integer → Expr → Integer → Integer
sizeGo : Integer → Expr → Integer → Integer → Integer

sizeE lim e n = if ltI lim n then n else sizeGo lim e n (addI n 1)

sizeGo _   (Const _ _)   _ m = m
sizeGo _   (RegE _)      _ m = m
sizeGo lim (MemE _ a)    _ m = sizeE lim a m
sizeGo lim (Bin _ a b)   _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Shift _ a b) _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Rel _ a b)   _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Logic _ a b) _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Not a)       _ m = sizeE lim a m
sizeGo lim (Un _ a)      _ m = sizeE lim a m
sizeGo lim (ZExt _ a)    n _ = sizeE lim a n
sizeGo lim (SExt _ a)    n _ = sizeE lim a n
sizeGo lim (Trunc _ a)   n _ = sizeE lim a n
sizeGo lim (Sel c a b)   _ m = sizeE lim c (sizeE lim a (sizeE lim b m))
sizeGo _   (Unk _ _)     _ m = m
{-# COMPILE AGDA2HS sizeE #-}
{-# COMPILE AGDA2HS sizeGo #-}

exprSize : Integer → Expr → Integer
exprSize lim e = sizeE lim e 0
{-# COMPILE AGDA2HS exprSize #-}

maxInline : Integer
maxInline = 60
{-# COMPILE AGDA2HS maxInline #-}

-- ---------------------------------------------------------------------------
-- Lists

lengthI : {a : Set} → List a → Integer
lengthI xs = foldr (λ _ n → addI n 1) 0 xs
{-# COMPILE AGDA2HS lengthI #-}

takeI : {a : Set} → Integer → List a → List a
takeI _ []       = []
takeI n (x ∷ xs) = if leI n 0 then [] else x ∷ takeI (subI n 1) xs
{-# COMPILE AGDA2HS takeI #-}

nubI : List Integer → List Integer → List Integer
nubI _ []          = []
nubI seen (x ∷ xs) = if elem x seen then nubI seen xs else x ∷ nubI (x ∷ seen) xs
{-# COMPILE AGDA2HS nubI #-}

-- By name, the first of each (SomeReg's Eq is by name).
nubName : List String → List Reg → List Reg
nubName _ []          = []
nubName seen (r ∷ rs) = if elem (regName r) seen then nubName seen rs else r ∷ nubName (regName r ∷ seen) rs
{-# COMPILE AGDA2HS nubName #-}

allJust : {a : Set} → List (Maybe a) → Maybe (List a)
allJust []              = Just []
allJust (Nothing ∷ _)   = Nothing
allJust (Just x ∷ xs)   = fmap (x ∷_) (allJust xs)
{-# COMPILE AGDA2HS allJust #-}

-- ---------------------------------------------------------------------------
-- Bindings

-- A register and the value it holds.
record Bind : Set where
  no-eta-equality
  constructor MkBind
  field
    bReg : Reg
    bVal : Expr
open Bind public
{-# COMPILE AGDA2HS Bind #-}

eqBind : Bind → Bind → Bool
eqBind b c = regName (bReg b) == regName (bReg c) && (eqW (regW (bReg b)) (regW (bReg c)) && eqE (bVal b) (bVal c))
{-# COMPILE AGDA2HS eqBind #-}

-- The binding found is the one given.
eqMB : Maybe Bind → Bind → Bool
eqMB Nothing  _ = False
eqMB (Just b) c = eqBind b c
{-# COMPILE AGDA2HS eqMB #-}

-- Bindings by register name.
Env : Set
Env = NameMap Bind
{-# COMPILE AGDA2HS Env #-}

lookupAt : Reg → Maybe Bind → Maybe Expr
lookupAt _ Nothing  = Nothing
lookupAt r (Just b) = if eqW (regW r) (regW (bReg b)) then Just (bVal b) else Nothing
{-# COMPILE AGDA2HS lookupAt #-}

-- The value bound to a register, at its width.
lookupE : Reg → Env → Maybe Expr
lookupE r env = lookupAt r (lookupNM (regName r) env)
{-# COMPILE AGDA2HS lookupE #-}

bind : Reg → Expr → Env → Env
bind r e env = insertNM (regName r) (MkBind r e) env
{-# COMPILE AGDA2HS bind #-}

-- One level of substitution: a binding's value is in terms of the
-- registers as they are now.
subst : PropCfg → Env → Expr → Expr
subst cfg env e = simplifyT (pcMachine cfg) (substWith (λ r → lookupE r env) e)
{-# COMPILE AGDA2HS subst #-}

mentions : String → Expr → Bool
mentions n e = elem n (map regName (regsOf e))
{-# COMPILE AGDA2HS mentions #-}

bindMentions : String → Bind → Bool
bindMentions n b = mentions n (bVal b)
{-# COMPILE AGDA2HS bindMentions #-}

regNamed : Expr → Maybe Reg
regNamed (RegE r) = Just r
regNamed _        = Nothing
{-# COMPILE AGDA2HS regNamed #-}

isConstE : Expr → Bool
isConstE (Const _ _) = True
isConstE _           = False
{-# COMPILE AGDA2HS isConstE #-}

-- The C variable holding a flag: cc.b is cc_b. Never the flag's own name.
-- (Always ending in "_": a name with a dot, cc.eq, gets cc_eq_, so no
-- name propagation makes is one of the program's own, a frame's local_10.)
flagVar : String → String
flagVar r = map (λ c → if c == '.' then '_' else c) r ++ "_"
{-# COMPILE AGDA2HS flagVar #-}

-- A name ends with s.
endsWith : String → String → Bool
endsWith s []       = s == []
endsWith s (c ∷ cs) = s == (c ∷ cs) || endsWith s cs
{-# COMPILE AGDA2HS endsWith #-}

-- Of the shape of the names propagation makes (flagVar's, wasReg's and
-- retName's): a name not of it is none of them.
freshShaped : String → Bool
freshShaped n = endsWith "_" n || (endsWith "_was" n || endsWith "_ret" n)
{-# COMPILE AGDA2HS freshShaped #-}

flagReg : Reg → Reg
flagReg r = MkReg (flagVar (regName r)) (regW r)
{-# COMPILE AGDA2HS flagReg #-}

isFlagCopyM : String → Maybe Reg → Bool
isFlagCopyM _ Nothing  = False
isFlagCopyM k (Just v) = regName v == flagVar k
{-# COMPILE AGDA2HS isFlagCopyM #-}

isFlagCopy : String → Bind → Bool
isFlagCopy k b = isFlagCopyM k (regNamed (bVal b))
{-# COMPILE AGDA2HS isFlagCopy #-}

-- Flag plumbing kept in a variable when it outlives the registers it was
-- computed from: every virtual register but the modes (DP, SXM), which
-- have their own dataflow.
keptFlag : PropCfg → String → Bool
keptFlag cfg r = pcVirtual cfg r && notElem r (pcModes cfg)
{-# COMPILE AGDA2HS keptFlag #-}

-- What a write to r changes: r, what overlaps it, and what overlaps its parts.
touched : PropCfg → String → List String
touched cfg r = pcOverlaps cfg r ++ concatMap (pcOverlaps cfg) (pcParts cfg r)
{-# COMPILE AGDA2HS touched #-}

-- Drop every binding for r (and what overlaps it) and every one whose
-- value reads any of them.
invalidate : PropCfg → String → Env → Env
invalidate cfg r env =
  filterWithKeyNM (λ k v → notElem k (touched cfg r) && not (any (λ o → bindMentions o v) (touched cfg r))) env
{-# COMPILE AGDA2HS invalidate #-}

regBind : String → Integer → Reg → List (String × Bind)
regBind n v r = (n , MkBind r (cnst (regW r) v)) ∷ []
{-# COMPILE AGDA2HS regBind #-}

-- A constant binding of the register so named. (Haskell's someRegOf stopped
-- the program on a name not in the register file; here none is made.)
constB : PropCfg → String → Integer → List (String × Bind)
constB cfg n v = maybe [] (regBind n v) (pcRegAt cfg n)
{-# COMPILE AGDA2HS constB #-}

-- The mode registers the calling convention fixes, on entry and after a call.
modesAtCalls : PropCfg → Env
modesAtCalls cfg =
  fromListNM (concatMap (λ nv → maybe [] (λ r → (regName r , MkBind r (cnst (regW r) (snd nv))) ∷ []) (pcRegAt cfg (fst nv)))
                        (pcModesAtCalls cfg))
{-# COMPILE AGDA2HS modesAtCalls #-}

-- Those after a call: the modes it clobbers. One it keeps (a handler
-- returns with the caller's modes) is as the caller left it.
modesAfter : PropCfg → Conv → Env
modesAfter cfg c = filterWithKeyNM (λ k _ → elem k (pcClobbers cfg c)) (modesAtCalls cfg)
{-# COMPILE AGDA2HS modesAfter #-}

-- ---------------------------------------------------------------------------
-- Constant halves make a constant whole and the other way (C28x: AL = 8
-- and AH = 1 give ACC = 0x10008).

bitsOf : PropCfg → String → Integer
bitsOf cfg n = maybe 0 (λ r → bitsI (regW r)) (pcRegAt cfg n)
{-# COMPILE AGDA2HS bitsOf #-}

constVal : String → Expr → List (String × Integer)
constVal k (Const _ v) = (k , v) ∷ []
constVal _ _           = []
{-# COMPILE AGDA2HS constVal #-}

-- A constant binding, of a register at the width the register model gives
-- it: the parts are put together and taken apart at those widths.
modelW : PropCfg → String → Bind → Bool
modelW cfg k b = maybe False (λ q → eqW (regW (bReg b)) (regW q)) (pcRegAt cfg k)
{-# COMPILE AGDA2HS modelW #-}

constAt : PropCfg → String → Bind → List (String × Integer)
constAt cfg k b = if modelW cfg k b then constVal k (bVal b) else []
{-# COMPILE AGDA2HS constAt #-}

consts : PropCfg → Env → List (String × Integer)
consts cfg env = concatMap (λ kb → constAt cfg (fst kb) (snd kb)) (toListNM env)
{-# COMPILE AGDA2HS consts #-}

-- The halves' values put together, the lowest first: the first, then the
-- rest above its bits (nothing where one is not known).
wholeStep : PropCfg → String → Maybe Integer → Maybe Integer → Maybe Integer
wholeStep cfg h (Just v) (Just rest) = Just (addI (modI v (pow2 (bitsOf cfg h))) (mulI (pow2 (bitsOf cfg h)) rest))
wholeStep _   _ (Just _) Nothing     = Nothing
wholeStep _   _ Nothing  _           = Nothing
{-# COMPILE AGDA2HS wholeStep #-}

wholeVal : PropCfg → List (String × Integer) → List String → Maybe Integer
wholeVal _   _  []       = Just 0
wholeVal cfg cs (h ∷ hs) = wholeStep cfg h (lookup h cs) (wholeVal cfg cs hs)
{-# COMPILE AGDA2HS wholeVal #-}

-- A part that is not one of a split pair is the low bits (C28x ARn of XARn).
lows : PropCfg → Env → List (String × Bind)
lows cfg env =
  concatMap (λ wv → if null (pcSplit cfg (fst wv))
                     then concatMap (λ p → if not (p == fst wv) && not (memberNM p env)
                                            then constB cfg p (modI (snd wv) (pow2 (bitsOf cfg p))) else [])
                                    (pcParts cfg (fst wv))
                     else [])
            (consts cfg env)
{-# COMPILE AGDA2HS lows #-}

wholeOf : PropCfg → Env → String → List (String × Bind)
wholeOf cfg env w =
  if not (null (pcSplit cfg w)) && not (memberNM w env)
  then maybe [] (constB cfg w) (wholeVal cfg (consts cfg env) (pcSplit cfg w))
  else []
{-# COMPILE AGDA2HS wholeOf #-}

wholes : PropCfg → Env → List (String × Bind)
wholes cfg env =
  concatMap (λ h → concatMap (λ w → if not (w == h) then wholeOf cfg env w else []) (pcOverlaps cfg h)) (keysNM env)
{-# COMPILE AGDA2HS wholes #-}

halfOf : PropCfg → Env → Integer → String → List (String × Bind)
halfOf cfg env v h =
  if not (memberNM h env) then constB cfg h (modI v (pow2 (bitsOf cfg h))) else []
{-# COMPILE AGDA2HS halfOf #-}

-- A whole's value taken apart: the lowest half its low bits, the rest from
-- what is above them.
halvesFrom : PropCfg → Env → Integer → List String → List (String × Bind)
halvesFrom _   _   _ []       = []
halvesFrom cfg env v (h ∷ hs) = halfOf cfg env v h ++ halvesFrom cfg env (divI v (pow2 (bitsOf cfg h))) hs
{-# COMPILE AGDA2HS halvesFrom #-}

halves : PropCfg → Env → List (String × Bind)
halves cfg env = concatMap (λ wv → halvesFrom cfg env (snd wv) (pcSplit cfg (fst wv))) (consts cfg env)
{-# COMPILE AGDA2HS halves #-}

withSplits : PropCfg → Env → Env
withSplits cfg env = unionNM env (fromListNM (wholes cfg env ++ halves cfg env ++ lows cfg env))
{-# COMPILE AGDA2HS withSplits #-}

-- ---------------------------------------------------------------------------
-- Flag copies. A flag binding about to be lost (a register it reads
-- changes) is first copied into a variable, which the flag then names: the
-- flag keeps its value. The flags that still read the variable's old value
-- go first; they may do so in a circle (a parallel assignment), and then
-- the value of the one being copied is saved first. The flags being copied
-- (busy) are each a name of the environment, all different, so the
-- environment's size bounds how deep it goes: that is the fuel.

State : Set
State = List Stmt × Env
{-# COMPILE AGDA2HS State #-}

-- A variable written drops the bindings that read it. One of a virtual
-- register dropped is written, which the check after (propagateChecked)
-- refuses, with the whole function: a flag's copy or saved value goes
-- first, so none is dropped; a real register's binding may go, the
-- register holding its value.
dropped : PropCfg → String → String → Env → List Stmt
dropped cfg x except env =
  map (λ kv → Assign (bReg (snd kv)) (bVal (snd kv)))
      (filter (λ kv → not (fst kv == except) && pcVirtual cfg (fst kv) && bindMentions x (snd kv)) (toListNM env))
{-# COMPILE AGDA2HS dropped #-}

-- x := e, the binding of r then x.
writeVar : PropCfg → Reg → Reg → Expr → State → State
writeVar cfg x r e st =
  ( dropped cfg (regName x) (regName r) (snd st) ++ Assign x e ∷ fst st
  , bind r (RegE x) (filterNM (λ w → not (bindMentions (regName x) w)) (snd st)))
{-# COMPILE AGDA2HS writeVar #-}

wasReg : Reg → Reg
wasReg r = MkReg (flagVar (regName r) ++ "_was") (regW r)
{-# COMPILE AGDA2HS wasReg #-}

-- A value worth saving: one known, and not a flag's copy already (whose
-- variable a copy of another flag does not write).
saves : Bind → Bool
saves b = not (alwaysUnk (bVal b)) && not (isFlagCopy (regName (bReg b)) b)
{-# COMPILE AGDA2HS saves #-}

saveAt : PropCfg → State → Maybe Bind → State
saveAt _   st Nothing  = st
saveAt cfg st (Just b) =
  if saves b then writeVar cfg (wasReg (bReg b)) (bReg b) (bVal b) st else st
{-# COMPILE AGDA2HS saveAt #-}

save : PropCfg → State → String → State
save cfg st j = saveAt cfg st (lookupNM j (snd st))
{-# COMPILE AGDA2HS save #-}

-- The flags other than k whose values read the variable.
depsOf : String → Reg → Env → List String
depsOf k var env = map fst (filter (λ jw → not (fst jw == k) && bindMentions (regName var) (snd jw)) (toListNM env))
{-# COMPILE AGDA2HS depsOf #-}

-- (What the flag is bound to now: its copies before may have saved it. A
-- flag no longer bound is read itself, which the check refuses.)
copyDone : PropCfg → Reg → Bind → State → State
copyDone cfg var b st = writeVar cfg var (bReg b) (fromMaybe (RegE (bReg b)) (lookupE (bReg b) (snd st))) st
{-# COMPILE AGDA2HS copyDone #-}

-- (Out of fuel, which the environment's size makes enough, the flag's
-- value is saved: what is given stays right without a bound on the depth.)
mutual
  copyFlagIn : PropCfg → Fuel → List String → State → String → State
  copyFlagIn cfg Done     _ st k = save cfg st k
  copyFlagIn cfg (More f) busy st k = copyFound cfg f busy st k (lookupNM k (snd st))

  copyFound : PropCfg → Fuel → List String → State → String → Maybe Bind → State
  copyFound _ _ _ st _ Nothing  = st
  copyFound cfg f busy st k (Just b) =
    if not (isFlagCopy k b) && not (alwaysUnk (bVal b))
    then copyDone cfg (flagReg (bReg b)) b
           (foldl (before cfg f busy k) st (depsOf k (flagReg (bReg b)) (snd st)))
    else st

  before : PropCfg → Fuel → List String → String → State → String → State
  before cfg f busy k st j = if elem j busy then save cfg st j else copyFlagIn cfg f (k ∷ busy) st j
{-# COMPILE AGDA2HS copyFlagIn #-}
{-# COMPILE AGDA2HS copyFound #-}
{-# COMPILE AGDA2HS before #-}

copyFuel : Env → Fuel
copyFuel env = More (countF (keysNM env))
{-# COMPILE AGDA2HS copyFuel #-}

copyFlag : PropCfg → State → String → State
copyFlag cfg st k = copyFlagIn cfg (copyFuel (snd st)) [] st k
{-# COMPILE AGDA2HS copyFlag #-}

-- The flags of env0 that the environment after a statement (after) does
-- not keep as they are, but r's, copied first.
keepBut : PropCfg → String → List Stmt → Env → Env → State
keepBut cfg rn out env0 after =
  foldl (copyFlag cfg) (out , env0)
    (map fst (filter (λ kv → not (fst kv == rn) && keptFlag cfg (fst kv) && not (isFlagCopy (fst kv) (snd kv))
                            && not (eqMB (lookupNM (fst kv) after) (snd kv)))
                     (toListNM env0)))
{-# COMPILE AGDA2HS keepBut #-}

keep : PropCfg → List Stmt → Env → Env → State
keep cfg out env0 after = keepBut cfg "" out env0 after
{-# COMPILE AGDA2HS keep #-}

keepAll : PropCfg → List Stmt → Env → State
keepAll cfg out env0 =
  foldl (copyFlag cfg) (out , env0)
    (map fst (filter (λ kv → keptFlag cfg (fst kv) && not (isFlagCopy (fst kv) (snd kv))) (toListNM env0)))
{-# COMPILE AGDA2HS keepAll #-}

-- ---------------------------------------------------------------------------
-- One block

small : Expr → Bool
small x = leI (exprSize maxInline x) maxInline
{-# COMPILE AGDA2HS small #-}

-- A register set to itself, once the modes are known, is no read.
selfSet : PropCfg → Reg → Maybe Reg → Bool
selfSet _ _ Nothing     = False
selfSet cfg r (Just r2) =
  regName r2 == regName r && not (pcIO cfg (regName r)) && not (pcVirtual cfg (regName r))
{-# COMPILE AGDA2HS selfSet #-}

-- A value bound: a CPU control register is read each time; a value read
-- from memory, unknown or too big stays in the register (a variable).
okBind : PropCfg → Reg → Expr → Bool
okBind cfg r e =
  not (pcIO cfg (regName r)) && not (any (λ o → mentions o e) (pcOverlaps cfg (regName r)))
  && (pcVirtual cfg (regName r) || (not (hasMem e) && not (hasUnk e) && small e))
{-# COMPILE AGDA2HS okBind #-}

-- A flag read from memory is read here, into its variable, and nowhere
-- else; so is a flag whose value grew past the size a register's may.
-- (A virtual register's write that cannot be bound is kept: the check
-- after (propagateChecked) then refuses the whole function, as it does any
-- write of a virtual register left.)
outSet : PropCfg → Reg → Expr → List Stmt → List Stmt
outSet cfg r e out0 = if pcVirtual cfg (regName r) && okBind cfg r e then out0 else Assign r e ∷ out0
{-# COMPILE AGDA2HS outSet #-}

envSet : PropCfg → Reg → Expr → Env → Env
envSet cfg r e env1 = if okBind cfg r e then bind r e env1 else env1
{-# COMPILE AGDA2HS envSet #-}

setWith : PropCfg → Reg → Expr → List Stmt → Env → State
setWith cfg r e out0 env1 =
  if keptFlag cfg (regName r) && (not (small e) || hasMem e)
  then copyFlag cfg (outSet cfg r e out0 , envSet cfg r e env1) (regName r)
  else (outSet cfg r e out0 , envSet cfg r e env1)
{-# COMPILE AGDA2HS setWith #-}

-- (the flag that is set needs no copy of its old value: where the new one
-- reads it, it is put in)
setAfter : PropCfg → Reg → Expr → State → State
setAfter cfg r e st0 =
  setWith cfg r (subst cfg (withSplits cfg (snd st0)) e) (fst st0) (invalidate cfg (regName r) (snd st0))
{-# COMPILE AGDA2HS setAfter #-}

stepSet : PropCfg → State → Reg → Expr → State
stepSet cfg st r e =
  if selfSet cfg r (regNamed (subst cfg (withSplits cfg (snd st)) e)) then st
  else setAfter cfg r e (keepBut cfg (regName r) (fst st) (snd st) (invalidate cfg (regName r) (snd st)))
{-# COMPILE AGDA2HS stepSet #-}

noMem : Env → Env
noMem env = filterNM (λ b → not (hasMem (bVal b))) env
{-# COMPILE AGDA2HS noMem #-}

storeAfter : PropCfg → Expr → Expr → State → State
storeAfter cfg a e st1 =
  (Store (subst cfg (withSplits cfg (snd st1)) a) (subst cfg (withSplits cfg (snd st1)) e) ∷ fst st1 , noMem (snd st1))
{-# COMPILE AGDA2HS storeAfter #-}

stepStore : PropCfg → State → Expr → Expr → State
stepStore cfg st a e = storeAfter cfg a e (keep cfg (fst st) (snd st) (noMem (snd st)))
{-# COMPILE AGDA2HS stepStore #-}

-- What a call may change.
changedOf : PropCfg → Conv → List Res → List String
changedOf cfg c res = concatMap (pcOverlaps cfg) (callChanges cfg c res)
{-# COMPILE AGDA2HS changedOf #-}

-- A binding a call keeps: of no register it may change, reading none, and
-- no memory.
survive : List String → String → Bind → Bool
survive ch k b =
  not (elem k ch) && not (hasMem (bVal b)) && not (any (λ r → elem (regName r) ch) (regsOf (bVal b)))
{-# COMPILE AGDA2HS survive #-}

substArg : PropCfg → Env → Arg → Arg
substArg cfg env a = MkArg (argReg a) (subst cfg env (argVal a))
{-# COMPILE AGDA2HS substArg #-}

-- Where a flag the call may change is copied to, right after it: what the
-- callee left (ARM's __aeabi_cdcmple returns in the flags). No other
-- statement writes such a name.
retName : String → String
retName k = flagVar k ++ "_ret"
{-# COMPILE AGDA2HS retName #-}

retReg : Reg → Reg
retReg r = MkReg (retName (regName r)) (regW r)
{-# COMPILE AGDA2HS retReg #-}

-- The flags the call may change: copied from the registers after it
-- (where the state given and the code's agree on them), and bound to the
-- copies. Each of them: a block after reads a flag from its variable.
retFlags : PropCfg → List String → List Reg
retFlags cfg ch = nubName [] (concatMap (λ k → maybe [] (λ r → r ∷ []) (pcRegAt cfg k)) (filter (keptFlag cfg) ch))
{-# COMPILE AGDA2HS retFlags #-}

retCopies : PropCfg → List String → State → State
retCopies cfg ch st = foldl (λ s r → writeVar cfg (retReg r) r (RegE r) s) st (retFlags cfg ch)
{-# COMPILE AGDA2HS retCopies #-}

-- What the convention fixes of what the call clobbers holds after it, and what it may change
-- is forgotten; the flags it may change are what the callee left.
callAfter : PropCfg → List String → Expr → Conv → List Arg → List Res → State → State
callAfter cfg ch t c args res st1 =
  retCopies cfg ch
    ( Call (subst cfg (withSplits cfg (snd st1)) t) c (map (substArg cfg (withSplits cfg (snd st1))) args) res ∷ fst st1
    , unionNM (modesAfter cfg c)
              (filterWithKeyNM (survive ch) (snd st1)))
{-# COMPILE AGDA2HS callAfter #-}

stepCallCh : PropCfg → List String → State → Expr → Conv → List Arg → List Res → State
stepCallCh cfg ch st t c args res =
  callAfter cfg ch t c args res (keep cfg (fst st) (snd st) (filterWithKeyNM (survive ch) (snd st)))
{-# COMPILE AGDA2HS stepCallCh #-}

-- Each statement is substituted with the environment left after the flag
-- copies put in front of it: a copy may assign a variable the older
-- bindings read. Unknown effects forget everything, the modes too.
step : PropCfg → State → Stmt → State
step cfg st (Assign r e)     = stepSet cfg st r e
step cfg st (Store a e)      = stepStore cfg st a e
step cfg st (Call t c xs rs) = stepCallCh cfg (changedOf cfg c rs) st t c xs rs
step cfg st (Todo t rd)      = (Todo t rd ∷ fst (keepAll cfg (fst st) (snd st)) , emptyNM)
step _ st Ret              = (Ret ∷ fst st , snd st)
step _ st (Goto g)         = (Goto g ∷ fst st , snd st)
step _ st (IfGoto c g)     = (IfGoto c g ∷ fst st , snd st)
step _ st (Switch e ts)    = (Switch e ts ∷ fst st , snd st)
step _ st (Intrinsic t)    = (Intrinsic t ∷ fst st , snd st)
step _ st (Comment t)      = (Comment t ∷ fst st , snd st)
{-# COMPILE AGDA2HS step #-}

setRegs : Stmt → List Reg
setRegs (Assign r _) = r ∷ []
setRegs _            = []
{-# COMPILE AGDA2HS setRegs #-}

setNames : Stmt → List String
setNames s = map regName (setRegs s)
{-# COMPILE AGDA2HS setNames #-}

-- Flags read before being set come from the previous block's copy.
blockFlags : PropCfg → Block → List Reg
blockFlags cfg b =
  nubName [] (filter (λ r → keptFlag cfg (regName r))
                     (concatMap (λ s → concatMap regsOf (stmtExprs s)) (bStmts b)
                      ++ concatMap regsOf (termExprs (bTerm b)) ++ concatMap setRegs (bStmts b)))
{-# COMPILE AGDA2HS blockFlags #-}

mapTerm : (Expr → Expr) → Term → Term
mapTerm f (TRet xs)      = TRet (map (λ a → MkArg (argReg a) (f (argVal a))) xs)
mapTerm f (TIf c g n)    = TIf (f c) g n
mapTerm f (TSwitch e ts) = TSwitch (f e) ts
mapTerm _ (TFall n)      = TFall n
mapTerm _ (TGoto g)      = TGoto g
mapTerm _ TEnd           = TEnd
{-# COMPILE AGDA2HS mapTerm #-}

-- The flag copies written at the end assign their variables: a binding
-- that reads one is stale for the branch and the blocks after, which get
-- its value after the copies instead. The others (the flags' own
-- expressions) stay, so a branch tests the compare itself.
endOut : State → State → Env
endOut st stEnd =
  unionNM (filterNM (λ v → not (any (λ c → bindMentions c v)
                                     (concatMap setNames (takeI (subI (lengthI (fst stEnd)) (lengthI (fst st))) (fst stEnd)))))
                    (snd st))
          (snd stEnd)
{-# COMPILE AGDA2HS endOut #-}

blockWith : PropCfg → Block → Env → List Stmt → Block × Env
blockWith cfg b envOut outEnd =
  (MkBlock (bStart b) (reverse outEnd) (mapTerm (subst cfg (withSplits cfg envOut)) (bTerm b)) , envOut)
{-# COMPILE AGDA2HS blockWith #-}

blockEnd : PropCfg → Block → State → State → Block × Env
blockEnd cfg b st stEnd = blockWith cfg b (endOut st stEnd) (fst stEnd)
{-# COMPILE AGDA2HS blockEnd #-}

blockFrom : PropCfg → Block → State → Block × Env
blockFrom cfg b st = blockEnd cfg b st (keepAll cfg (fst st) (snd st))
{-# COMPILE AGDA2HS blockFrom #-}

propagateBlock : PropCfg → Env → Block → Block × Env
propagateBlock cfg seed0 b =
  blockFrom cfg b
    (foldl (step cfg) ([] , unionNM seed0 (fromListNM (map (λ k → (regName k , MkBind k (RegE (flagReg k)))) (blockFlags cfg b))))
           (bStmts b))
{-# COMPILE AGDA2HS propagateBlock #-}

-- ---------------------------------------------------------------------------
-- Every block

-- The bindings two environments agree on.
agreeE : Env → Env → Env
agreeE x y = mapMaybeNM id (intersectionWithNM (λ u v → if eqBind u v then Just u else Nothing) x y)
{-# COMPILE AGDA2HS agreeE #-}

agreeAll : Env → List Env → Env
agreeAll e []       = e
agreeAll e (x ∷ xs) = agreeE e (agreeAll x xs)
{-# COMPILE AGDA2HS agreeAll #-}

agreeOf : Env → Maybe (List Env) → Env
agreeOf modes (Just (e ∷ es)) = unionNM modes (agreeAll e es)
agreeOf modes _               = modes
{-# COMPILE AGDA2HS agreeOf #-}

-- A block whose predecessors all lie earlier starts from the bindings
-- their final environments agree on (the state on entry is the state at
-- the end of whichever ran). Other blocks (loop heads, the entry) start
-- from the modes' dataflow only.
seedOf : Integer → AddrMap Env → AddrMap Env → Integer → List Integer → Env
seedOf _ seeds _ a []           = findWithDefaultM emptyNM a seeds
seedOf entry seeds ends a (p ∷ ps) =
  if not (a == entry) && all (λ q → ltI q a) (p ∷ ps)
  then agreeOf (findWithDefaultM emptyNM a seeds) (allJust (map (λ q → lookupM q ends) (p ∷ ps)))
  else findWithDefaultM emptyNM a seeds
{-# COMPILE AGDA2HS seedOf #-}

mutual
  propGo : PropCfg → Integer → AddrMap Env → AddrMap (List Integer) → AddrMap Env → List Block → List Block
  propGo _ _ _ _ _ []                          = []
  propGo cfg entry seeds preds ends (b ∷ rest) =
    propNext cfg entry seeds preds ends rest b
      (propagateBlock cfg (seedOf entry seeds ends (bStart b) (nubI [] (findWithDefaultM [] (bStart b) preds))) b)

  propNext : PropCfg → Integer → AddrMap Env → AddrMap (List Integer) → AddrMap Env → List Block → Block → Block × Env → List Block
  propNext cfg entry seeds preds ends rest b r = fst r ∷ propGo cfg entry seeds preds (insertM (bStart b) (snd r) ends) rest
{-# COMPILE AGDA2HS propGo #-}
{-# COMPILE AGDA2HS propNext #-}

-- Every block, in address order.
propagateAll : PropCfg → Integer → AddrMap Env → List Block → List Block
propagateAll cfg entry seeds bs = propGo cfg entry seeds (predMap bs) emptyM bs
{-# COMPILE AGDA2HS propagateAll #-}

-- ---------------------------------------------------------------------------
-- The modes' dataflow (DP, SXM, ...): the constant each holds on entry to
-- every block, where all predecessors agree. The entry has what the
-- calling convention promises, and nothing else. Its work list is given
-- fuel (Live's visits).

isConstB : Bind → Bool
isConstB b = isConstE (bVal b)
{-# COMPILE AGDA2HS isConstB #-}

pushAt : Env → AddrMap Env → List Integer → Integer → Maybe Env → AddrMap Env × List Integer
pushAt out ins ch s Nothing    = (insertM s out ins , s ∷ ch)
pushAt out ins ch s (Just old) =
  if not (sizeNM (filterWithKeyNM (λ k v → eqMB (lookupNM k out) v) old) == sizeNM old)
  then (insertM s (filterWithKeyNM (λ k v → eqMB (lookupNM k out) v) old) ins , s ∷ ch)
  else (ins , ch)
{-# COMPILE AGDA2HS pushAt #-}

push : Env → AddrMap Env × List Integer → Integer → AddrMap Env × List Integer
push out st s = pushAt out (fst st) (snd st) s (lookupM s (fst st))
{-# COMPILE AGDA2HS push #-}

modeOut : PropCfg → AddrMap Env → Integer → Block → Env
modeOut cfg ins a b =
  filterWithKeyNM (λ k v → elem k (pcModes cfg) && isConstB v) (snd (propagateBlock cfg (findWithDefaultM emptyNM a ins) b))
{-# COMPILE AGDA2HS modeOut #-}

mutual
  modeGo : PropCfg → AddrMap Block → Fuel → AddrMap Env → List Integer → AddrMap Env
  modeGo _ _ Done     ins _          = ins
  modeGo _ _ (More _) ins []         = ins
  modeGo cfg byA (More f) ins (a ∷ work) = modeAt cfg byA f ins work a (lookupM a byA)

  modeAt : PropCfg → AddrMap Block → Fuel → AddrMap Env → List Integer → Integer → Maybe Block → AddrMap Env
  modeAt cfg byA f ins work _ Nothing  = modeGo cfg byA f ins work
  modeAt cfg byA f ins work a (Just b) =
    modeAfter cfg byA f work (foldl (push (modeOut cfg ins a b)) (ins , []) (succsOf (bTerm b)))

  modeAfter : PropCfg → AddrMap Block → Fuel → List Integer → AddrMap Env × List Integer → AddrMap Env
  modeAfter cfg byA f work st = modeGo cfg byA f (fst st) (work ++ snd st)
{-# COMPILE AGDA2HS modeGo #-}
{-# COMPILE AGDA2HS modeAt #-}
{-# COMPILE AGDA2HS modeAfter #-}

modeDataflow : PropCfg → Integer → List Block → AddrMap Env
modeDataflow cfg entry bs = modeGo cfg (byAddr bs) visits (insertM entry (modesAtCalls cfg) emptyM) (entry ∷ [])
{-# COMPILE AGDA2HS modeDataflow #-}

-- ---------------------------------------------------------------------------
-- Where a mode register says which register is meant (the C28x's ARP), the
-- lifted code reads and sets all it could be. The mode's value is put in
-- wherever it is known, so that only the one is left, before anything asks
-- what a function reads, changes or takes. Other code stays as it is.

selHereR : PropCfg → Expr → Expr → Bool
selHereR cfg (RegE m) (Const _ _) = elem (regName m) (pcModes cfg)
selHereR _ _        _           = False
{-# COMPILE AGDA2HS selHereR #-}

selHere : PropCfg → Expr → Bool
selHere cfg (Sel (Rel Eq a k) (RegE _) _) = selHereR cfg a k
selHere _ _                               = False
{-# COMPILE AGDA2HS selHere #-}

selects : PropCfg → Expr → Bool
selects cfg (Const w k)   = selHere cfg (Const w k)
selects cfg (RegE r)      = selHere cfg (RegE r)
selects cfg (MemE _ a)    = selects cfg a
selects cfg (Bin _ a b)   = selects cfg a || selects cfg b
selects cfg (Shift _ a b) = selects cfg a || selects cfg b
selects cfg (Rel _ a b)   = selects cfg a || selects cfg b
selects cfg (Logic _ a b) = selects cfg a || selects cfg b
selects cfg (Not a)       = selects cfg a
selects cfg (Un _ a)      = selects cfg a
selects cfg (ZExt _ a)    = selects cfg a
selects cfg (SExt _ a)    = selects cfg a
selects cfg (Trunc _ a)   = selects cfg a
selects cfg (Sel c a b)   = selHere cfg (Sel c a b) || selects cfg c || selects cfg a || selects cfg b
selects _ (Unk _ _)       = False
{-# COMPILE AGDA2HS selects #-}

mapStmtE : (Expr → Expr) → Stmt → Stmt
mapStmtE f (Assign r e)      = Assign r (f e)
mapStmtE f (Store a e)       = Store (f a) (f e)
mapStmtE f (Call t c xs rs)  = Call (f t) c (map (λ a → MkArg (argReg a) (f (argVal a))) xs) rs
mapStmtE f (IfGoto c g)      = IfGoto (f c) g
mapStmtE f (Switch e ts)     = Switch (f e) ts
mapStmtE _ Ret               = Ret
mapStmtE _ (Goto g)          = Goto g
mapStmtE _ (Intrinsic t)     = Intrinsic t
mapStmtE _ (Comment t)       = Comment t
mapStmtE _ (Todo t rd)       = Todo t rd
{-# COMPILE AGDA2HS mapStmtE #-}

forget : List String → Env → Env
forget ns env = filterWithKeyNM (λ k _ → not (elem k ns)) env
{-# COMPILE AGDA2HS forget #-}

-- A write forgets what it overlaps (a mode is no part of another register
-- in any model, but nothing here asks that); a mode written a constant
-- holds it.
selMode : PropCfg → State → Reg → Expr → State
selMode cfg st r e =
  (Assign r e ∷ fst st ,
   (if elem (regName r) (pcModes cfg) && isConstE e
    then bind r e (forget (regName r ∷ pcOverlaps cfg (regName r)) (snd st))
    else forget (regName r ∷ pcOverlaps cfg (regName r)) (snd st)))
{-# COMPILE AGDA2HS selMode #-}

selAssign : PropCfg → State → Reg → Expr → Maybe Reg → State
selAssign cfg st r e Nothing   = selMode cfg st r e
selAssign cfg st r e (Just r2) =
  if regName r == regName r2 && not (pcIO cfg (regName r)) then st else selMode cfg st r e
{-# COMPILE AGDA2HS selAssign #-}

selWith : PropCfg → State → Stmt → State
selWith cfg st (Assign r e)     = selAssign cfg st r e (regNamed e)
selWith cfg st (Call t c xs rs) =
  (Call t c xs rs ∷ fst st , unionNM (modesAfter cfg c) (forget (changedOf cfg c rs) (snd st)))
selWith _ st (Todo t rd)      = (Todo t rd ∷ fst st , emptyNM)
selWith _ st (Store a e)      = (Store a e ∷ fst st , snd st)
selWith _ st Ret              = (Ret ∷ fst st , snd st)
selWith _ st (Goto g)         = (Goto g ∷ fst st , snd st)
selWith _ st (IfGoto c g)     = (IfGoto c g ∷ fst st , snd st)
selWith _ st (Switch e ts)    = (Switch e ts ∷ fst st , snd st)
selWith _ st (Intrinsic t)    = (Intrinsic t ∷ fst st , snd st)
selWith _ st (Comment t)      = (Comment t ∷ fst st , snd st)
{-# COMPILE AGDA2HS selWith #-}

selStep : PropCfg → State → Stmt → State
selStep cfg st s = selWith cfg st (mapStmtE (subst cfg (snd st)) s)
{-# COMPILE AGDA2HS selStep #-}

selDone : PropCfg → Block → State → Block
selDone cfg b st = MkBlock (bStart b) (reverse (fst st)) (mapTerm (subst cfg (snd st)) (bTerm b))
{-# COMPILE AGDA2HS selDone #-}

selectBlock : PropCfg → AddrMap Env → Block → Block
selectBlock cfg ins b = selDone cfg b (foldl (selStep cfg) ([] , filterNM isConstB (findWithDefaultM emptyNM (bStart b) ins)) (bStmts b))
{-# COMPILE AGDA2HS selectBlock #-}

blockExprs : Block → List Expr
blockExprs b = concatMap stmtExprs (bStmts b) ++ termExprs (bTerm b)
{-# COMPILE AGDA2HS blockExprs #-}

selectRegisters : PropCfg → Integer → List Block → List Block
selectRegisters cfg entry bs =
  if not (any (selects cfg) (concatMap blockExprs bs)) then bs
  else map (selectBlock cfg (modeDataflow cfg entry bs)) bs
{-# COMPILE AGDA2HS selectRegisters #-}

-- ---------------------------------------------------------------------------
-- What is checked as it runs: propagation is proved
-- where these hold, and a function where they do not is left as it was.
--
--  * A flag has one width: the register file's.
--  * What it gives reads no virtual register the function assigns (those
--    are read through their bindings: what it gives assigns none), and
--    assigns none.
--  * The modes' dataflow is a solution: what each block starts from, its
--    successors start from less; and the entry from what the convention
--    fixes. And each block, from what it starts from, reads none either.

-- The registers an expression reads or a statement assigns, every one.
blockRegs : Block → List Reg
blockRegs b = concatMap regsOf (blockExprs b) ++ concatMap setRegs (bStmts b)
{-# COMPILE AGDA2HS blockRegs #-}

oneWidth : PropCfg → Reg → Bool
oneWidth cfg r = not (keptFlag cfg (regName r)) || maybe False (λ r2 → eqW (regW r) (regW r2)) (pcRegAt cfg (regName r))
{-# COMPILE AGDA2HS oneWidth #-}

widthsOK : PropCfg → List Block → Bool
widthsOK cfg bs = all (λ b → all (oneWidth cfg) (blockRegs b)) bs
{-# COMPILE AGDA2HS widthsOK #-}

-- Each name once, the first of each kept.
once : List String → List String → List String
once _    []       = []
once seen (x ∷ xs) = if elem x seen then once seen xs else x ∷ once (x ∷ seen) xs
{-# COMPILE AGDA2HS once #-}

-- The virtual registers the function assigns, each once: every register an
-- expression reads is looked for among them, and a function has far fewer
-- of them than assignments (an image's unused bytes, zeros, are thousands
-- of instructions on x86, each assigning the same few). The proofs ask
-- nothing of the list.
assigned : PropCfg → List Block → List String
assigned cfg bs = once [] (filter (pcVirtual cfg) (concatMap (λ b → concatMap setNames (bStmts b)) bs))
{-# COMPILE AGDA2HS assigned #-}

-- A block given reads none of them, and assigns no virtual register.
-- A flag's copy right after a call (retCopies): it reads the flag.
isRetE : Reg → Expr → Bool
isRetE _ (Const _ _)   = False
isRetE x (RegE k)      = regName x == retName (regName k)
isRetE _ (MemE _ _)    = False
isRetE _ (Bin _ _ _)   = False
isRetE _ (Shift _ _ _) = False
isRetE _ (Rel _ _ _)   = False
isRetE _ (Logic _ _ _) = False
isRetE _ (Not _)       = False
isRetE _ (Un _ _)      = False
isRetE _ (ZExt _ _)    = False
isRetE _ (SExt _ _)    = False
isRetE _ (Trunc _ _)   = False
isRetE _ (Sel _ _ _)   = False
isRetE _ (Unk _ _)     = False
{-# COMPILE AGDA2HS isRetE #-}

isRetCopy : Stmt → Bool
isRetCopy (Assign x e)    = isRetE x e
isRetCopy (Store _ _)     = False
isRetCopy (Call _ _ _ _)  = False
isRetCopy (Todo _ _)      = False
isRetCopy Ret             = False
isRetCopy (Goto _)        = False
isRetCopy (IfGoto _ _)    = False
isRetCopy (Switch _ _)    = False
isRetCopy (Intrinsic _)   = False
isRetCopy (Comment _)     = False
{-# COMPILE AGDA2HS isRetCopy #-}

cleanE : List String → Expr → Bool
cleanE asg e = all (λ r → notElem (regName r) asg) (regsOf e)
{-# COMPILE AGDA2HS cleanE #-}

cleanStmt : PropCfg → List String → Stmt → Bool
cleanStmt cfg asg s =
  isRetCopy s || (all (cleanE asg) (stmtExprs s) && all (λ r → not (pcVirtual cfg (regName r))) (setRegs s))
{-# COMPILE AGDA2HS cleanStmt #-}

cleanOut : PropCfg → List String → Block → Bool
cleanOut cfg asg b = all (cleanStmt cfg asg) (bStmts b) && all (cleanE asg) (termExprs (bTerm b))
{-# COMPILE AGDA2HS cleanOut #-}

-- Each binding of the first, the second has.
subEnv : Env → Env → Bool
subEnv x y = all (λ kv → eqMB (lookupNM (fst kv) y) (snd kv)) (toListNM x)
{-# COMPILE AGDA2HS subEnv #-}

-- A successor: no block of the function, or one that starts from less
-- (where it starts from nothing, nothing is claimed).
succOK : List Block → AddrMap Env → Env → Integer → Bool
succOK bs ins out s = not (memberM s (byAddr bs)) || maybe True (λ es → subEnv es out) (lookupM s ins)
{-# COMPILE AGDA2HS succOK #-}

-- The block at an address, from what it starts from: its successors start
-- from less, and what it gives is clean. A block the dataflow did not
-- reach starts from nothing (its successors may be entered from it).
modeBlockOK : PropCfg → List String → List Block → AddrMap Env → Block → Env → Bool
modeBlockOK cfg asg bs ins b e =
  all (succOK bs ins (modeOut cfg ins (bStart b) b)) (succsOf (bTerm b))
  && cleanOut cfg asg (fst (propagateBlock cfg e b))
{-# COMPILE AGDA2HS modeBlockOK #-}

modeAtOK : PropCfg → List String → List Block → AddrMap Env → Maybe Block → Bool
modeAtOK _ _ _ _ Nothing          = True
modeAtOK cfg asg bs ins (Just b) = modeBlockOK cfg asg bs ins b (findWithDefaultM emptyNM (bStart b) ins)
{-# COMPILE AGDA2HS modeAtOK #-}

modesOK : PropCfg → List String → Integer → List Block → AddrMap Env → Bool
modesOK cfg asg entry bs ins =
  maybe True (λ e → subEnv e (modesAtCalls cfg)) (lookupM entry ins)
  && all (λ b → modeAtOK cfg asg bs ins (lookupM (bStart b) (byAddr bs))) bs
{-# COMPILE AGDA2HS modesOK #-}

-- Propagation from what the modes are on entry to each block (seeds),
-- where what it needs holds; else the function as it was.
propagateChecked : PropCfg → Integer → AddrMap Env → List Block → List Block
propagateChecked cfg entry seeds bs =
  if widthsOK cfg bs && modesOK cfg (assigned cfg bs) entry bs seeds
     && all (cleanOut cfg (assigned cfg bs)) (propagateAll cfg entry seeds bs)
  then propagateAll cfg entry seeds bs
  else bs
{-# COMPILE AGDA2HS propagateChecked #-}

-- The model with its modes real registers: written where they are set, not
-- only bound. Where propagation's checks refuse a function that reads a
-- mode it sets but not on every way there (the C28x's SXM, at one case of a
-- switch, from the caller), it is tried again so: the writes a mode needs
-- stay, the dead ones go with the other dead writes.
modesReal : PropCfg → PropCfg
modesReal cfg =
  MkPropCfg (pcIO cfg) (λ n → pcVirtual cfg n && not (elem n (pcModes cfg))) (pcModes cfg) (pcModesAtCalls cfg)
            (pcOverlaps cfg) (pcParts cfg) (pcSplit cfg) (pcClobbers cfg) (pcRegAt cfg) (pcMachine cfg)
{-# COMPILE AGDA2HS modesReal #-}

propagateModes : PropCfg → Integer → AddrMap Env → List Block → List Block
propagateModes cfg entry seeds bs =
  if widthsOK cfg bs && modesOK cfg (assigned cfg bs) entry bs seeds
     && all (cleanOut cfg (assigned cfg bs)) (propagateAll cfg entry seeds bs)
  then propagateAll cfg entry seeds bs
  else propagateChecked (modesReal cfg) entry seeds bs
{-# COMPILE AGDA2HS propagateModes #-}

-- The registers a mode selects, where what it needs holds.
selectChecked : PropCfg → Integer → List Block → List Block
selectChecked cfg entry bs =
  if widthsOK cfg bs && modesOK cfg (assigned cfg bs) entry bs (modeDataflow cfg entry bs)
  then selectRegisters cfg entry bs
  else bs
{-# COMPILE AGDA2HS selectChecked #-}
