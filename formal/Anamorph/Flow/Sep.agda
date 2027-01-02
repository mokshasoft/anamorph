-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- From overlapping registers to variables:
-- Storage.hs's separate, ported close to it and compiled. On the machine a
-- register and its named parts (the C28x's ACC is AH:AL) are one piece of
-- storage; in C each name is a variable of its own. For every part, at
-- every point, it is known which variable holds the current bits: the
-- part's own, the whole's, or both. A read of a part held by the whole
-- becomes a narrowing of the whole; before a read of the whole, the newer
-- parts are merged into it; where a block goes on to one that expects the
-- bits elsewhere, they are copied there first.
--
-- What the proof (Sep/Sim) needs and the Haskell did not do:
--
--  * At a block's end the bits are put where every successor expects them,
--    whatever it expects (not only where the successor reads them: the
--    liveness is not asked, and dse after this drops the copies nobody
--    reads), so what a block starts from need not be a fixpoint.
--  * A call that changes a whole and not its part leaves the bits in the
--    whole; a part and not its whole, in the part (the Haskell said both:
--    Hexagon's pairs are not among what a call changes, their halves are).
--  * Before a call of a helper with its own convention, which reads the
--    machine's registers, every view's variables are made the same.
module Anamorph.Flow.Sep where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.EvalI using (bitsI; MachineI)
open import Anamorph.IR.Simplify using (simplifyT; cnst; resize)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.Flow.FixCall using (paramRegsRd)
open import Anamorph.Flow.Target using (Sigs)
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (addI; subI; mulI; pow2; eqI; andI; xorI)
open import Anamorph.Prim.Names
open import Haskell.Data.Maybe using (isJust; fromMaybe)
open import Anamorph.Flow.Live using (partRest)
open import Anamorph.Flow.Prop using (substWith; mapTerm; mapStmtE; regsOf; nubI)
open import Anamorph.Flow.Control using (fuelL)

-- ---------------------------------------------------------------------------
-- Who holds a part's bits

-- The order is how much is known to be usable, and what paths that
-- disagree settle on: the part's own variable.
data Holder : Set where
  InPart InWhole InBoth : Holder
{-# COMPILE AGDA2HS Holder deriving (Eq, Show) #-}

isPart : Holder → Bool
isPart InPart  = True
isPart InWhole = False
isPart InBoth  = False
{-# COMPILE AGDA2HS isPart #-}

isWhole : Holder → Bool
isWhole InPart  = False
isWhole InWhole = True
isWhole InBoth  = False
{-# COMPILE AGDA2HS isWhole #-}

minH : Holder → Holder → Holder
minH InPart  _       = InPart
minH InWhole InPart  = InPart
minH InWhole InWhole = InWhole
minH InWhole InBoth  = InWhole
minH InBoth  y       = y
{-# COMPILE AGDA2HS minH #-}

eqH : Holder → Holder → Bool
eqH InPart  InPart  = True
eqH InPart  InWhole = False
eqH InPart  InBoth  = False
eqH InWhole InPart  = False
eqH InWhole InWhole = True
eqH InWhole InBoth  = False
eqH InBoth  InPart  = False
eqH InBoth  InWhole = False
eqH InBoth  InBoth  = True
{-# COMPILE AGDA2HS eqH #-}

-- The holder of each part; a part not listed is InBoth (nothing wrote it
-- yet, so both variables are as they were).
Held : Set
Held = NameMap Holder
{-# COMPILE AGDA2HS Held #-}

heldAt : Held → String → Holder
heldAt h p = findWithDefaultNM InBoth p h
{-# COMPILE AGDA2HS heldAt #-}

insertWithNM : (Holder → Holder → Holder) → String → Holder → Held → Held
insertWithNM f k v m = insertNM k (maybe v (f v) (lookupNM k m)) m
{-# COMPILE AGDA2HS insertWithNM #-}

-- Data.Map's unionWith min.
meetH : Held → Held → Held
meetH l r = foldr (λ kv acc → insertWithNM minH (fst kv) (snd kv) acc) r (toListNM l)
{-# COMPILE AGDA2HS meetH #-}

eqHL : List (String × Holder) → List (String × Holder) → Bool
eqHL []             []             = True
eqHL []             (_ ∷ _)        = False
eqHL (_ ∷ _)        []             = False
eqHL ((k , x) ∷ xs) ((j , y) ∷ ys) = k == j && eqH x y && eqHL xs ys
{-# COMPILE AGDA2HS eqHL #-}

eqHeld : Held → Held → Bool
eqHeld x y = eqHL (toListNM x) (toListNM y)
{-# COMPILE AGDA2HS eqHeld #-}

-- ---------------------------------------------------------------------------
-- The views of the register model

-- What separating asks of the register model.
record SepCfg : Set where
  no-eta-equality
  constructor MkSepCfg
  field
    scRows     : List String          -- ^ the wholes of the views, in order
    scParts    : String → List String -- ^ rmParts: the register, then its parts from the low bits up
    scRegAt    : String → Maybe Reg   -- ^ rmRegs
    scClobbers : Conv → List String   -- ^ callClobbers
    scParams   : List String          -- ^ the variables that hold a value at entry
    scEntry    : Integer
    scMachine  : MachineI             -- ^ the simplifier's
    scSigs     : Sigs   -- ^ each target's parameters (Flow.FixCall)
open SepCfg public
{-# COMPILE AGDA2HS SepCfg #-}

-- A whole and its parts, each with its lowest bit.
record View : Set where
  no-eta-equality
  constructor MkView
  field
    vWhole : Reg
    vParts : List (Integer × Reg)
open View public
{-# COMPILE AGDA2HS View #-}

offsetsOf : List Reg → List Integer
offsetsOf ps = scanl addI 0 (map (λ p → bitsI (regW p)) ps)
{-# COMPILE AGDA2HS offsetsOf #-}

regsAll : SepCfg → List String → Maybe (List Reg)
regsAll _  []       = Just []
regsAll sc (n ∷ ns) = maybe Nothing (λ r → fmap (r ∷_) (regsAll sc ns)) (scRegAt sc n)
{-# COMPILE AGDA2HS regsAll #-}

viewOf : Maybe Reg → Maybe (List Reg) → List View
viewOf (Just w) (Just ps) = MkView w (zip (offsetsOf ps) ps) ∷ []
viewOf (Just _) Nothing   = []
viewOf Nothing  (Just _)  = []
viewOf Nothing  Nothing   = []
{-# COMPILE AGDA2HS viewOf #-}

viewsOf : SepCfg → List View
viewsOf sc = concatMap (λ n → viewOf (scRegAt sc n) (regsAll sc (drop 1 (scParts sc n)))) (scRows sc)
{-# COMPILE AGDA2HS viewsOf #-}

partNames : View → List String
partNames v = map (λ op → regName (snd op)) (vParts v)
{-# COMPILE AGDA2HS partNames #-}

lookupWhole : List View → String → Maybe View
lookupWhole []       _ = Nothing
lookupWhole (v ∷ vs) r = if regName (vWhole v) == r then Just v else lookupWhole vs r
{-# COMPILE AGDA2HS lookupWhole #-}

lookupOffIn : List (Integer × Reg) → String → Maybe (Integer × Reg)
lookupOffIn []        _ = Nothing
lookupOffIn (op ∷ os) r = if regName (snd op) == r then Just op else lookupOffIn os r
{-# COMPILE AGDA2HS lookupOffIn #-}

partIn : View → Maybe (Integer × Reg) → List View → String → Maybe (View × (Integer × Reg))
lookupPart : List View → String → Maybe (View × (Integer × Reg))
partIn v (Just op) _  _ = Just (v , op)
partIn _ Nothing   vs r = lookupPart vs r
lookupPart []       _ = Nothing
lookupPart (v ∷ vs) r = partIn v (lookupOffIn (vParts v) r) vs r
{-# COMPILE AGDA2HS partIn #-}
{-# COMPILE AGDA2HS lookupPart #-}

setAll : Holder → List String → Held → Held
setAll x ps h = foldr (λ p k → insertNM p x k) h ps
{-# COMPILE AGDA2HS setAll #-}

wroteBy : Maybe View → Maybe (View × (Integer × Reg)) → String → Held → Held
wroteBy (Just v) _        _ h = setAll InWhole (partNames v) h
wroteBy Nothing  (Just _) r h = insertNM r InPart h
wroteBy Nothing  Nothing  _ h = h
{-# COMPILE AGDA2HS wroteBy #-}

-- What a write of r leaves: a whole, its parts held by it; a part, by itself.
wrote : List View → Held → String → Held
wrote vs h r = wroteBy (lookupWhole vs r) (lookupPart vs r) r h
{-# COMPILE AGDA2HS wrote #-}

-- ---------------------------------------------------------------------------
-- The expressions that move bits

-- The parts whose bits are in their own variable.
ownParts : Held → View → List (Integer × Reg)
ownParts h v = filter (λ op → not (isWhole (heldAt h (regName (snd op))))) (vParts v)
{-# COMPILE AGDA2HS ownParts #-}

-- The bits of a part, in place.
rangeOf : Integer × Reg → Integer
rangeOf op = mulI (subI (pow2 (bitsI (regW (snd op)))) 1) (pow2 (fst op))
{-# COMPILE AGDA2HS rangeOf #-}

-- The whole's bits no part held by itself names (Storage.hs's full - mask,
-- the same value for parts that do not overlap: the bits are cleared one
-- part at a time).
keepOf : Integer → List (Integer × Reg) → Integer
keepOf full os = foldr (λ op acc → andI acc (xorI full (rangeOf op))) full os
{-# COMPILE AGDA2HS keepOf #-}

shl : Integer → Expr → Expr
shl sh e = if eqI sh 0 then e else Shift Shl e (cnst W8 sh)
{-# COMPILE AGDA2HS shl #-}

placed : Reg → Integer × Reg → Expr
placed w op = shl (fst op) (resize (regW w) (RegE (snd op)))
{-# COMPILE AGDA2HS placed #-}

-- foldr1 (Bin Or); never empty (see joined).
orAll : List Expr → Expr
orAll []           = Const W8 0
orAll (x ∷ [])     = x
orAll (x ∷ y ∷ xs) = Bin Or x (orAll (y ∷ xs))
{-# COMPILE AGDA2HS orAll #-}

restOf : Reg → Integer → List Expr
restOf w keep = if eqI keep 0 then [] else Bin And (RegE w) (cnst (regW w) keep) ∷ []
{-# COMPILE AGDA2HS restOf #-}

-- The whole's value: each part from a variable that holds it.
joined : MachineI → Held → View → Expr
joined mi h v =
  simplifyT mi (orAll (restOf (vWhole v) (keepOf (subI (pow2 (bitsI (regW (vWhole v)))) 1) (ownParts h v))
                       ++ map (placed (vWhole v)) (reverse (ownParts h v))))
{-# COMPILE AGDA2HS joined #-}

-- A part's value, taken from the whole.
narrow : MachineI → View → Integer → Reg → Expr
narrow mi v sh p = simplifyT mi (partRest (regW p) sh (RegE (vWhole v)))
{-# COMPILE AGDA2HS narrow #-}

viewBy : MachineI → Maybe (View × (Integer × Reg)) → Bool → Reg → Maybe Expr
viewBy mi (Just vo) True  r = Just (narrow mi (fst vo) (fst (snd vo)) r)
viewBy _  (Just _)  False _ = Nothing
viewBy _  Nothing   _     _ = Nothing
{-# COMPILE AGDA2HS viewBy #-}

viewFor : MachineI → List View → Held → Reg → Maybe Expr
viewFor mi vs h r = viewBy mi (lookupPart vs (regName r)) (isWhole (heldAt h (regName r))) r
{-# COMPILE AGDA2HS viewFor #-}

stale : List View → Held → String → Bool
stale vs h r = isJust (lookupPart vs r) && isWhole (heldAt h r)
{-# COMPILE AGDA2HS stale #-}

readsIn : MachineI → List View → Held → Expr → Expr
readsIn mi vs h e = if any (λ q → stale vs h (regName q)) (regsOf e) then simplifyT mi (substWith (viewFor mi vs h) e) else e
{-# COMPILE AGDA2HS readsIn #-}

-- ---------------------------------------------------------------------------
-- Statements

merge : MachineI → List Stmt × Held → View → List Stmt × Held
merge mi acc v = (fst acc ++ (Assign (vWhole v) (joined mi (snd acc) v) ∷ []) , setAll InWhole (partNames v) (snd acc))
{-# COMPILE AGDA2HS merge #-}

needMerge : Held → Maybe View → List View
needMerge h (Just v) = if any (λ p → isPart (heldAt h p)) (partNames v) then v ∷ [] else []
needMerge _ Nothing  = []
{-# COMPILE AGDA2HS needMerge #-}

nubS : List String → List String → List String
nubS _    []       = []
nubS seen (x ∷ xs) = if elem x seen then nubS seen xs else x ∷ nubS (x ∷ seen) xs
{-# COMPILE AGDA2HS nubS #-}

-- Merge the newer parts into each whole these expressions read.
syncFor : MachineI → List View → Held → List Expr → List Stmt × Held
syncFor mi vs h es =
  foldl (merge mi) ([] , h) (concatMap (λ r → needMerge h (lookupWhole vs r)) (nubS [] (concatMap (λ e → map regName (regsOf e)) es)))
{-# COMPILE AGDA2HS syncFor #-}

copiesOf : MachineI → List View → Held → List Stmt
copiesOf mi vs h = concatMap (λ v → map (λ op → Assign (snd op) (narrow mi v (fst op) (snd op)))
                                     (filter (λ op → isWhole (heldAt h (regName (snd op)))) (vParts v))) vs
{-# COMPILE AGDA2HS copiesOf #-}

syncAllWith : MachineI → List View → List Stmt × Held → List Stmt × Held
syncAllWith mi vs p = (fst p ++ copiesOf mi vs (snd p) , foldr deleteNM (snd p) (concatMap partNames vs))
{-# COMPILE AGDA2HS syncAllWith #-}

-- Every view's two variables made the same.
syncAll : MachineI → List View → Held → List Stmt × Held
syncAll mi vs h = syncAllWith mi vs (foldl (merge mi) ([] , h) (filter (λ v → any (λ p → isPart (heldAt h p)) (partNames v)) vs))
{-# COMPILE AGDA2HS syncAll #-}

clobPart : Bool → Bool → String → Held → Held
clobPart True  True  p h = deleteNM p h
clobPart True  False p h = insertNM p InWhole h
clobPart False True  p h = insertNM p InPart h
clobPart False False _ h = h
{-# COMPILE AGDA2HS clobPart #-}

-- What a call leaves: where it changes the whole and the part, both hold
-- the new bits; the whole alone, the whole; the part alone, the part.
clobbered : List View → List String → Held → Held
clobbered vs ks h =
  foldr (λ v k → foldr (λ op k2 → clobPart (elem (regName (vWhole v)) ks) (elem (regName (snd op)) ks) (regName (snd op)) k2) k (vParts v)) h vs
{-# COMPILE AGDA2HS clobbered #-}

afterStmt : SepCfg → List View → Held → Stmt → Held
afterStmt _  vs h (Assign r _)     = wrote vs h (regName r)
afterStmt sc vs h (Call _ c _ rs)  = foldl (wrote vs) (clobbered vs (scClobbers sc c) h) (map (λ x → regName (resVar x)) rs)
afterStmt _  _  h (Store _ _)      = h
afterStmt _  _  h Ret              = h
afterStmt _  _  h (Goto _)         = h
afterStmt _  _  h (IfGoto _ _)     = h
afterStmt _  _  h (Switch _ _)     = h
afterStmt _  _  h (Intrinsic _)    = h
afterStmt _  _  h (Comment _)      = h
afterStmt _  _  h (Todo _ _)       = h
{-# COMPILE AGDA2HS afterStmt #-}

isOwn : Stmt → Bool
isOwn (Call _ (Own _) _ _) = True
isOwn (Call _ (Std _) _ _) = False
isOwn (Assign _ _)         = False
isOwn (Store _ _)          = False
isOwn Ret                  = False
isOwn (Goto _)             = False
isOwn (IfGoto _ _)         = False
isOwn (Switch _ _)         = False
isOwn (Intrinsic _)        = False
isOwn (Comment _)          = False
isOwn (Todo _ _)           = False
{-# COMPILE AGDA2HS isOwn #-}

-- What a statement reads besides its expressions: a call, its parameters
-- the annotation does not give (each its register, Flow.FixCall).
moreReads : Sigs → Stmt → List Expr
moreReads sigs (Call t _ args _) = map RegE (paramRegsRd sigs t args)
moreReads _    _                 = []
{-# COMPILE AGDA2HS moreReads #-}

-- A register read as the variable of its own, stale (its whole newer):
-- one a call gives its callee (a parameter its annotation does not give)
-- is read so, so every view is made the same first.
staleRead : List View → Held → List Expr → Bool
staleRead vs h es = any (λ e → any (λ q → stale vs h (regName q)) (regsOf e)) es
{-# COMPILE AGDA2HS staleRead #-}

syncsWith : MachineI → Sigs → List View → Held → Stmt → List Stmt × Held → List Stmt × Held
syncsWith mi sigs vs h s p = if staleRead vs (snd p) (moreReads sigs s) then syncAll mi vs h else p
{-# COMPILE AGDA2HS syncsWith #-}

syncsOf : MachineI → Sigs → List View → Held → Stmt → List Stmt × Held
syncsOf mi sigs vs h s =
  if isOwn s then syncAll mi vs h else syncsWith mi sigs vs h s (syncFor mi vs h (stmtExprs s ++ moreReads sigs s))
{-# COMPILE AGDA2HS syncsOf #-}

stmtWith : SepCfg → List View → Stmt → List Stmt × Held → List Stmt × Held
stmtWith sc vs s p = (fst p ++ (mapStmtE (readsIn (scMachine sc) vs (snd p)) s ∷ []) , afterStmt sc vs (snd p) s)
{-# COMPILE AGDA2HS stmtWith #-}

stmtS : SepCfg → List View → Held → Stmt → List Stmt × Held
stmtS sc vs h s = stmtWith sc vs s (syncsOf (scMachine sc) (scSigs sc) vs h s)
{-# COMPILE AGDA2HS stmtS #-}

prependS : List Stmt → List Stmt × Held → List Stmt × Held
prependS xs q = (xs ++ fst q , snd q)
{-# COMPILE AGDA2HS prependS #-}

mutual
  bodyS : SepCfg → List View → Held → List Stmt → List Stmt × Held
  bodyS _  _  h []       = ([] , h)
  bodyS sc vs h (s ∷ ss) = bodyCons sc vs ss (stmtS sc vs h s)

  bodyCons : SepCfg → List View → List Stmt → List Stmt × Held → List Stmt × Held
  bodyCons sc vs ss p = prependS (fst p) (bodyS sc vs (snd p) ss)
{-# COMPILE AGDA2HS bodyS #-}
{-# COMPILE AGDA2HS bodyCons #-}

appendSync : List Stmt → List Stmt × Held → List Stmt × Held
appendSync out q = (out ++ fst q , snd q)
{-# COMPILE AGDA2HS appendSync #-}

termSync : MachineI → List View → Term → List Stmt × Held → List Stmt × Held
termSync mi vs t p = appendSync (fst p) (syncFor mi vs (snd p) (termExprs t))
{-# COMPILE AGDA2HS termSync #-}

-- The statements, and the wholes the end reads merged.
body : SepCfg → List View → Held → List Stmt → Term → List Stmt × Held
body sc vs h ss t = termSync (scMachine sc) vs t (bodyS sc vs h ss)
{-# COMPILE AGDA2HS body #-}

-- ---------------------------------------------------------------------------
-- What each block starts from

-- A parameter's value is in the variable the signature names.
atEntry : SepCfg → List View → Held
atEntry sc vs = foldl (wrote vs) emptyNM (scParams sc)
{-# COMPILE AGDA2HS atEntry #-}

start : SepCfg → List View → Integer → Held → Held
start sc vs a h = if eqI a (scEntry sc) then unionNM (atEntry sc vs) h else h
{-# COMPILE AGDA2HS start #-}

-- What each block starts from, by its address, in the order of the blocks
-- (Nothing: not reached yet).
Ins : Set
Ins = List (Integer × Maybe Held)
{-# COMPILE AGDA2HS Ins #-}

insAt : Ins → Integer → Maybe Held
insAt []        _ = Nothing
insAt (kv ∷ m) a = if eqI (fst kv) a then snd kv else insAt m a
{-# COMPILE AGDA2HS insAt #-}

outsTo : List Integer → Held → List (Integer × Held)
outsTo ss h = map (λ s → (s , h)) ss
{-# COMPILE AGDA2HS outsTo #-}

outsOf : SepCfg → List View → Block → Maybe Held → List (Integer × Held)
outsOf sc vs b (Just h0) = outsTo (succsOf (bTerm b)) (snd (body sc vs h0 (bStmts b) (bTerm b)))
outsOf _  _  _ Nothing   = []
{-# COMPILE AGDA2HS outsOf #-}

meetAll : Maybe Held → List Held → Maybe Held
meetAll m        []       = m
meetAll Nothing  (h ∷ hs) = meetAll (Just h) hs
meetAll (Just g) (h ∷ hs) = meetAll (Just (meetH g h)) hs
{-# COMPILE AGDA2HS meetAll #-}

into : Integer → List (Integer × Held) → List Held
into a os = map snd (filter (λ o → eqI (fst o) a) os)
{-# COMPILE AGDA2HS into #-}

stepWith : SepCfg → List View → List Block → Ins → List (Integer × Held) → Ins
stepWith sc vs bs m os = map (λ b → (bStart b , fmap (start sc vs (bStart b)) (meetAll (insAt m (bStart b)) (into (bStart b) os)))) bs
{-# COMPILE AGDA2HS stepWith #-}

stepIns : SepCfg → List View → List Block → Ins → Ins
stepIns sc vs bs m = stepWith sc vs bs m (concatMap (λ b → outsOf sc vs b (insAt m (bStart b))) bs)
{-# COMPILE AGDA2HS stepIns #-}

eqMH : Maybe Held → Maybe Held → Bool
eqMH Nothing  Nothing  = True
eqMH Nothing  (Just _) = False
eqMH (Just _) Nothing  = False
eqMH (Just x) (Just y) = eqHeld x y
{-# COMPILE AGDA2HS eqMH #-}

eqIns : Ins → Ins → Bool
eqIns []        []        = True
eqIns []        (_ ∷ _)   = False
eqIns (_ ∷ _)   []        = False
eqIns (x ∷ xs)  (y ∷ ys)  = eqI (fst x) (fst y) && eqMH (snd x) (snd y) && eqIns xs ys
{-# COMPILE AGDA2HS eqIns #-}

-- Holders only ever sink while this runs (each round meets the last one),
-- so it ends within the fuel; what it gives need not be a fixpoint (what a
-- block ends with is put where its successors expect it).
mutual
  settle : SepCfg → List View → List Block → Fuel → Ins → Ins
  settle _  _  _  Done     m = m
  settle sc vs bs (More n) m = settleBy sc vs bs n m (stepIns sc vs bs m)

  settleBy : SepCfg → List View → List Block → Fuel → Ins → Ins → Ins
  settleBy sc vs bs n m m2 = if eqIns m2 m then m else settle sc vs bs n m2
{-# COMPILE AGDA2HS settle #-}
{-# COMPILE AGDA2HS settleBy #-}

insOf : SepCfg → List View → List Block → Ins
insOf sc vs bs =
  settle sc vs bs (fuelL (concatMap (λ b → b ∷ concatMap (λ v → b ∷ b ∷ map (λ _ → b) (vParts v)) vs) bs) (More Done))
         (map (λ b → (bStart b , (if eqI (bStart b) (scEntry sc) then Just (start sc vs (bStart b) emptyNM) else Nothing))) bs)
{-# COMPILE AGDA2HS insOf #-}

-- ---------------------------------------------------------------------------
-- Blocks

-- Merge where a successor expects the whole and the part is newer.
liftFor : List Held → Held → View → Bool
liftFor nexts h v = any (λ hs → any (λ p → not (isPart (heldAt hs p)) && isPart (heldAt h p)) (partNames v)) nexts
{-# COMPILE AGDA2HS liftFor #-}

-- Copy where a successor expects the part and the whole holds it.
copiesFor : MachineI → List View → List Held → Held → List Stmt
copiesFor mi vs nexts h =
  concatMap (λ v → map (λ op → Assign (snd op) (narrow mi v (fst op) (snd op)))
                       (filter (λ op → isWhole (heldAt h (regName (snd op))) && any (λ hs → not (isWhole (heldAt hs (regName (snd op))))) nexts) (vParts v))) vs
{-# COMPILE AGDA2HS copiesFor #-}

endSync : MachineI → List View → List Held → List Stmt × Held → List Stmt
endSync mi vs nexts p = fst p ++ copiesFor mi vs nexts (snd p)
{-# COMPILE AGDA2HS endSync #-}

nextsOf : Ins → Term → List Held
nextsOf ins t = map (λ s → fromMaybe emptyNM (insAt ins s)) (nubI [] (succsOf t))
{-# COMPILE AGDA2HS nextsOf #-}

rewriteWith : MachineI → List View → Ins → Block → List Stmt × Held → Block
rewriteWith mi vs ins b p =
  MkBlock (bStart b)
    (fst p ++ endSync mi vs (nextsOf ins (bTerm b)) (foldl (merge mi) ([] , snd p) (filter (liftFor (nextsOf ins (bTerm b)) (snd p)) vs)))
    (mapTerm (readsIn mi vs (snd p)) (bTerm b))
{-# COMPILE AGDA2HS rewriteWith #-}

rewriteB : SepCfg → List View → Ins → Block → Block
rewriteB sc vs ins b =
  rewriteWith (scMachine sc) vs ins b (body sc vs (fromMaybe (start sc vs (bStart b) emptyNM) (insAt ins (bStart b))) (bStmts b) (bTerm b))
{-# COMPILE AGDA2HS rewriteB #-}

-- Rewrite a function so that no read depends on a write to an overlapping
-- register.
separate : SepCfg → List Block → List Block
separate sc bs = if null (viewsOf sc) then bs else map (rewriteB sc (viewsOf sc) (insOf sc (viewsOf sc) bs)) bs
{-# COMPILE AGDA2HS separate #-}
