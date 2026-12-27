-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- fixCall keeps each call's meaning (plan 0.16, section 3, item 4): a
-- call to a constant target with a signature, its annotation written by
-- the signature (`fixArgs`), gives the callee the same registers and the
-- same values (`callRegs`, `callVals`), so each run of a statement, and
-- each run cut inside one, is one of the statement fixCall makes, in the
-- same world: the blocks' runs are the same (`runs-fix`).
module Anamorph.Flow.FixCall.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Maybe.Properties using (just-injective)
import Data.List.Base as L
import Data.Bool.Base as DB
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (mod2)
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; &&-T; &&-I)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; keyed; fmapM; lookup-keyed; lookup-keyed-just)
open import Anamorph.Flow.Live using (LiveCfg; lcSigs; byAddr)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Fold.Sub using (eqW-refl)
open import Anamorph.Flow.FixCall
open import Anamorph.Flow.Sem using (Floats; RegFile; module RegFile; World; done; cut; St; regs; module Run; valOf; paramVal; slotRegs; slotVals; callRegs; callVals; callGs; callGv; sigAt)
open import Anamorph.Flow.Sem.Graph using (module Graph)
open import Anamorph.Flow.Sem.Params using (param-noslot; suc-inj)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

-- ---------------------------------------------------------------------------
-- Registers alike: the name and the width (what valOf and paramVal read).

RegLike : Reg → Reg → Set
RegLike q p = (regName q ≡ regName p) × (regW q ≡ regW p)

T≢F′ : True ≡ False → ⊥
T≢F′ ()

sameReg-refl : ∀ p → sameReg p p ≡ True
sameReg-refl p = &&-I (eqS-refl (regName p)) (eqW-refl (regW p))

sameReg-sound : ∀ q p → sameReg q p ≡ True → RegLike q p
sameReg-sound q p h = eqS (regName q) (regName p) (HT.fst (&&-T h)) , eqW-sound (regW q) (regW p) (HT.snd (&&-T h))

sameReg-like : ∀ g q p → RegLike q p → sameReg g q ≡ sameReg g p
sameReg-like g q p (hn , hw) = cong₂ (λ n w → (regName g == n) && eqW (regW g) w) hn hw

valOf-like : ∀ q p (gs : List Reg) (vs : List ℕ) → RegLike q p → valOf q gs vs ≡ valOf p gs vs
valOf-like q p (g ∷ gs) (v ∷ vs) L = cong₂ (λ b r → DB.if b then HM.Just v else r) (sameReg-like g q p L) (valOf-like q p gs vs L)
valOf-like q p (g ∷ gs) []       L = refl
valOf-like q p []       vs       L = refl

pv-like : ∀ (ρ : String → ℤ) gs vs q p → RegLike q p → paramVal ρ gs vs q ≡ paramVal ρ gs vs p
pv-like ρ gs vs q p (hn , hw) =
  cong₂ (λ d m → HM.maybe d (λ v → v) m) (cong₂ (λ w n → mod2 (bits w) (ρ n)) hw hn) (valOf-like q p gs vs (hn , hw))

-- ---------------------------------------------------------------------------
-- The annotation fixArgs writes: its registers.

argFor-reg-if : ∀ p a rest (b : Bool) → argReg (argFor p rest) ≡ p
              → argReg (if b then MkArg p (argVal a) else argFor p rest) ≡ p
argFor-reg-if p a rest True  ih = refl
argFor-reg-if p a rest False ih = ih

argFor-reg : ∀ p args → argReg (argFor p args) ≡ p
argFor-reg p []         = refl
argFor-reg p (a ∷ rest) = argFor-reg-if p a rest (sameReg (argReg a) p) (argFor-reg p rest)

argFor-regs : ∀ (qs : List Reg) args → map argReg (map (λ p → argFor p args) qs) ≡ qs
argFor-regs []       args = refl
argFor-regs (q ∷ qs) args = cong₂ _∷_ (argFor-reg q args) (argFor-regs qs args)

map-++ : ∀ {A B : Set} (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

len-map : ∀ {A B : Set} (f : A → B) (xs : List A) → L.length (map f xs) ≡ L.length xs
len-map f []       = refl
len-map f (x ∷ xs) = cong ℕ.suc (len-map f xs)

isSlotA : Arg → Bool
isSlotA a = isSlot (regName (argReg a))

-- The registers fixArgs annotates: the parameters, then the slots.
fix-regs-eq : ∀ ps args → map argReg (fixArgs ps args) ≡ params ps ++ map argReg (filter isSlotA args)
fix-regs-eq ps args =
  trans (map-++ argReg (map (λ p → argFor p args) (params ps)) (filter isSlotA args))
        (cong (_++ map argReg (filter isSlotA args)) (argFor-regs (params ps) args))

-- slotRegs and slotVals skip a prefix of parameters (no slot).
slotRegs-skip : ∀ (qs xs : List Reg) (us ys : List ℕ) → (∀ q → In q qs → isSlot (regName q) ≡ False) → L.length us ≡ L.length qs
              → slotRegs (qs ++ xs) (us L.++ ys) ≡ slotRegs xs ys
slotRegs-skip []       xs []       ys h e = refl
slotRegs-skip (q ∷ qs) xs (u ∷ us) ys h e =
  trans (cong (λ z → DB.if z then q ∷ slotRegs (qs ++ xs) (us L.++ ys) else slotRegs (qs ++ xs) (us L.++ ys)) (h q in-here))
        (slotRegs-skip qs xs us ys (λ q′ i → h q′ (in-there i)) (suc-inj e))
slotRegs-skip []       xs (u ∷ us) ys h ()
slotRegs-skip (q ∷ qs) xs []       ys h ()

slotVals-skip : ∀ (qs xs : List Reg) (us ys : List ℕ) → (∀ q → In q qs → isSlot (regName q) ≡ False) → L.length us ≡ L.length qs
              → slotVals (qs ++ xs) (us L.++ ys) ≡ slotVals xs ys
slotVals-skip []       xs []       ys h e = refl
slotVals-skip (q ∷ qs) xs (u ∷ us) ys h e =
  trans (cong (λ z → DB.if z then u ∷ slotVals (qs ++ xs) (us L.++ ys) else slotVals (qs ++ xs) (us L.++ ys)) (h q in-here))
        (slotVals-skip qs xs us ys (λ q′ i → h q′ (in-there i)) (suc-inj e))
slotVals-skip []       xs (u ∷ us) ys h ()
slotVals-skip (q ∷ qs) xs []       ys h ()

-- The slots' filter: what slotRegs and slotVals pick.
slotRegs-filter-if : ∀ a (rest : List Arg) v vs (b : Bool) → isSlotA a ≡ b
                   → slotRegs (map argReg (filter isSlotA rest)) (slotVals (map argReg rest) vs) ≡ slotRegs (map argReg rest) vs
                   → slotRegs (map argReg (if b then a ∷ filter isSlotA rest else filter isSlotA rest))
                              (DB.if b then v ∷ slotVals (map argReg rest) vs else slotVals (map argReg rest) vs)
                     ≡ (DB.if b then argReg a ∷ slotRegs (map argReg rest) vs else slotRegs (map argReg rest) vs)
slotRegs-filter-if a rest v vs True  e ih =
  trans (cong (λ z → DB.if z then argReg a ∷ slotRegs (map argReg (filter isSlotA rest)) (slotVals (map argReg rest) vs)
                              else slotRegs (map argReg (filter isSlotA rest)) (slotVals (map argReg rest) vs)) e)
        (cong (argReg a ∷_) ih)
slotRegs-filter-if a rest v vs False e ih = ih

slotRegs-filter : ∀ (args : List Arg) (vs : List ℕ) → L.length vs ≡ L.length args
                → slotRegs (map argReg (filter isSlotA args)) (slotVals (map argReg args) vs) ≡ slotRegs (map argReg args) vs
slotRegs-filter []         []       e = refl
slotRegs-filter (a ∷ rest) (v ∷ vs) e = slotRegs-filter-if a rest v vs (isSlotA a) refl (slotRegs-filter rest vs (suc-inj e))
slotRegs-filter []         (v ∷ vs) ()
slotRegs-filter (a ∷ rest) []       ()

slotVals-filter-if : ∀ a (rest : List Arg) v vs (b : Bool) → isSlotA a ≡ b
                   → slotVals (map argReg (filter isSlotA rest)) (slotVals (map argReg rest) vs) ≡ slotVals (map argReg rest) vs
                   → slotVals (map argReg (if b then a ∷ filter isSlotA rest else filter isSlotA rest))
                              (DB.if b then v ∷ slotVals (map argReg rest) vs else slotVals (map argReg rest) vs)
                     ≡ (DB.if b then v ∷ slotVals (map argReg rest) vs else slotVals (map argReg rest) vs)
slotVals-filter-if a rest v vs True  e ih =
  trans (cong (λ z → DB.if z then v ∷ slotVals (map argReg (filter isSlotA rest)) (slotVals (map argReg rest) vs)
                              else slotVals (map argReg (filter isSlotA rest)) (slotVals (map argReg rest) vs)) e)
        (cong (v ∷_) ih)
slotVals-filter-if a rest v vs False e ih = ih

slotVals-filter : ∀ (args : List Arg) (vs : List ℕ) → L.length vs ≡ L.length args
                → slotVals (map argReg (filter isSlotA args)) (slotVals (map argReg args) vs) ≡ slotVals (map argReg args) vs
slotVals-filter []         []       e = refl
slotVals-filter (a ∷ rest) (v ∷ vs) e = slotVals-filter-if a rest v vs (isSlotA a) refl (slotVals-filter rest vs (suc-inj e))
slotVals-filter []         (v ∷ vs) ()
slotVals-filter (a ∷ rest) []       ()

-- A parameter, read from the annotation fixArgs writes: the first of the
-- parameters alike, so its value.
valOf-pre-if : ∀ (f : Reg → ℕ) → (∀ q p → RegLike q p → f q ≡ f p) → ∀ p q (qs xs : List Reg) (ys : List ℕ) (b : Bool) → sameReg q p ≡ b
             → In p (q ∷ qs) → (In p qs → valOf p (qs ++ xs) (map f qs L.++ ys) ≡ HM.Just (f p))
             → (DB.if b then HM.Just (f q) else valOf p (qs ++ xs) (map f qs L.++ ys)) ≡ HM.Just (f p)
valOf-pre-if f fl p q qs xs ys True  e i            ih = cong HM.Just (fl q p (sameReg-sound q p e))
valOf-pre-if f fl p p qs xs ys False e in-here      ih = ⊥-elim (T≢F′ (trans (sym (sameReg-refl p)) e))
valOf-pre-if f fl p q qs xs ys False e (in-there i) ih = ih i

valOf-pre : ∀ (f : Reg → ℕ) → (∀ q p → RegLike q p → f q ≡ f p) → ∀ p (qs xs : List Reg) (ys : List ℕ) → In p qs
          → valOf p (qs ++ xs) (map f qs L.++ ys) ≡ HM.Just (f p)
valOf-pre f fl p (q ∷ qs) xs ys i = valOf-pre-if f fl p q qs xs ys (sameReg q p) refl i (valOf-pre f fl p qs xs ys)

map-pt : ∀ {A B : Set} (g h : A → B) (xs : List A) → (∀ x → In x xs → g x ≡ h x) → map g xs ≡ map h xs
map-pt g h []       e = refl
map-pt g h (x ∷ xs) e = cong₂ _∷_ (e x in-here) (map-pt g h xs (λ y i → e y (in-there i)))

-- What fixArgs's call gives: the same registers and values as the
-- call it replaces.
module Same (ρ : String → ℤ) (ps : List Reg) (args : List Arg) (avs : List ℕ) (len : L.length avs ≡ L.length args) where
  gs = map argReg args
  pv = paramVal ρ gs avs
  avs′ = callVals (HM.Just ps) ρ gs avs
  sl = map argReg (filter isSlotA args)

  lenA : L.length avs ≡ L.length gs
  lenA = trans len (sym (len-map argReg args))

  regs-pre : callRegs (HM.Just ps) (params ps ++ sl) avs′ ≡ callRegs (HM.Just ps) gs avs
  regs-pre = cong (params ps L.++_)
    (trans (slotRegs-skip (params ps) sl (map pv (params ps)) (slotVals gs avs) (param-noslot ps) (len-map pv (params ps)))
           (slotRegs-filter args avs len))

  vals-pre : callVals (HM.Just ps) ρ (params ps ++ sl) avs′ ≡ avs′
  vals-pre = cong₂ L._++_
    (map-pt (paramVal ρ (params ps ++ sl) avs′) pv (params ps)
       (λ p i → cong (HM.maybe (mod2 (bits (regW p)) (ρ (regName p))) (λ v → v)) (valOf-pre pv (pv-like ρ gs avs) p (params ps) sl (slotVals gs avs) i)))
    (trans (slotVals-skip (params ps) sl (map pv (params ps)) (slotVals gs avs) (param-noslot ps) (len-map pv (params ps)))
           (slotVals-filter args avs len))

  regs-same : callRegs (HM.Just ps) (map argReg (fixArgs ps args)) avs′ ≡ callRegs (HM.Just ps) gs avs
  regs-same = trans (cong (λ z → callRegs (HM.Just ps) z avs′) (fix-regs-eq ps args)) regs-pre

  vals-same : callVals (HM.Just ps) ρ (map argReg (fixArgs ps args)) avs′ ≡ avs′
  vals-same = trans (cong (λ z → callVals (HM.Just ps) ρ z avs′) (fix-regs-eq ps args)) vals-pre

-- ---------------------------------------------------------------------------
-- In a world: the arguments evaluated, and each run of a statement.

module Fix (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (sigs : Sigs) (sg : lcSigs cfg ≡ sigs) where
  open Run cfg F RF Wd
  open RegFile RF using (Fits)

  inv1 : ∀ (m : Maybe ℕ) (r : Maybe (List ℕ)) {avs} → (m >>= λ v → r >>= λ vs → just (v ∷ vs)) ≡ just avs
       → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (m ≡ just v) × ((r ≡ just vs) × (avs ≡ v ∷ vs))))
  inv1 (just v) (just vs) refl = v , vs , refl , refl , refl
  inv1 (just v) nothing   ()
  inv1 nothing  r         ()

  bind2 : ∀ (m : Maybe ℕ) (r : Maybe (List ℕ)) {v vs} → m ≡ just v → r ≡ just vs → (m >>= λ v → r >>= λ vs → just (v ∷ vs)) ≡ just (v ∷ vs)
  bind2 (just v) (just vs) refl refl = refl

  EvInv : St → Arg → List Arg → List ℕ → Set
  EvInv σ a rest avs = Σ ℕ (λ v → Σ (List ℕ) (λ vs → (evalS σ (argVal a) ≡ just v) × ((evalAll σ (map argVal rest) ≡ just vs) × (avs ≡ v ∷ vs))))

  argFor-if : ∀ σ p a rest v vs (b : Bool) → evalS σ (argVal a) ≡ just v
            → evalS σ (argVal (argFor p rest)) ≡ just (paramVal (regs σ) (map argReg rest) vs p)
            → evalS σ (argVal (if b then MkArg p (argVal a) else argFor p rest))
              ≡ just (HM.maybe (mod2 (bits (regW p)) (regs σ (regName p))) (λ x → x) (DB.if b then HM.Just v else valOf p (map argReg rest) vs))
  argFor-if σ p a rest v vs True  ha ih = ha
  argFor-if σ p a rest v vs False ha ih = ih

  argFor-cons : ∀ σ p a rest avs → (∀ vs → evalAll σ (map argVal rest) ≡ just vs → evalS σ (argVal (argFor p rest)) ≡ just (paramVal (regs σ) (map argReg rest) vs p))
              → EvInv σ a rest avs → evalS σ (argVal (argFor p (a ∷ rest))) ≡ just (paramVal (regs σ) (map argReg (a ∷ rest)) avs p)
  argFor-cons σ p a rest avs ih (v , vs , ha , hr , refl) = argFor-if σ p a rest v vs (sameReg (argReg a) p) ha (ih vs hr)

  argFor-eval : ∀ σ p args avs → evalAll σ (map argVal args) ≡ just avs → evalS σ (argVal (argFor p args)) ≡ just (paramVal (regs σ) (map argReg args) avs p)
  argFor-eval σ p []         avs refl = refl
  argFor-eval σ p (a ∷ rest) avs h    =
    argFor-cons σ p a rest avs (λ vs hr → argFor-eval σ p rest vs hr) (inv1 (evalS σ (argVal a)) (evalAll σ (map argVal rest)) h)

  evalAll-params : ∀ σ (qs : List Reg) args avs → evalAll σ (map argVal args) ≡ just avs
                 → evalAll σ (map argVal (map (λ p → argFor p args) qs)) ≡ just (map (paramVal (regs σ) (map argReg args) avs) qs)
  evalAll-params σ []       args avs h = refl
  evalAll-params σ (q ∷ qs) args avs h =
    bind2 (evalS σ (argVal (argFor q args))) (evalAll σ (map argVal (map (λ p → argFor p args) qs))) (argFor-eval σ q args avs h) (evalAll-params σ qs args avs h)

  slots-if : ∀ σ a rest v vs (b : Bool) → evalS σ (argVal a) ≡ just v
           → evalAll σ (map argVal (filter isSlotA rest)) ≡ just (slotVals (map argReg rest) vs)
           → evalAll σ (map argVal (if b then a ∷ filter isSlotA rest else filter isSlotA rest))
             ≡ just (DB.if b then v ∷ slotVals (map argReg rest) vs else slotVals (map argReg rest) vs)
  slots-if σ a rest v vs True  ha ih = bind2 (evalS σ (argVal a)) (evalAll σ (map argVal (filter isSlotA rest))) ha ih
  slots-if σ a rest v vs False ha ih = ih

  slots-cons : ∀ σ a rest avs → (∀ vs → evalAll σ (map argVal rest) ≡ just vs → evalAll σ (map argVal (filter isSlotA rest)) ≡ just (slotVals (map argReg rest) vs))
             → EvInv σ a rest avs → evalAll σ (map argVal (filter isSlotA (a ∷ rest))) ≡ just (slotVals (map argReg (a ∷ rest)) avs)
  slots-cons σ a rest avs ih (v , vs , ha , hr , refl) = slots-if σ a rest v vs (isSlotA a) ha (ih vs hr)

  evalAll-slots : ∀ σ args avs → evalAll σ (map argVal args) ≡ just avs → evalAll σ (map argVal (filter isSlotA args)) ≡ just (slotVals (map argReg args) avs)
  evalAll-slots σ []         avs refl = refl
  evalAll-slots σ (a ∷ rest) avs h    =
    slots-cons σ a rest avs (λ vs hr → evalAll-slots σ rest vs hr) (inv1 (evalS σ (argVal a)) (evalAll σ (map argVal rest)) h)

  app-cons : ∀ σ x xs ys vs ws → (∀ us → evalAll σ (map argVal xs) ≡ just us → evalAll σ (map argVal (xs ++ ys)) ≡ just (us L.++ ws))
           → EvInv σ x xs vs → evalAll σ (map argVal ((x ∷ xs) ++ ys)) ≡ just (vs L.++ ws)
  app-cons σ x xs ys vs ws ih (v , us , hv , hu , refl) = bind2 (evalS σ (argVal x)) (evalAll σ (map argVal (xs ++ ys))) hv (ih us hu)

  evalAll-app : ∀ σ (xs ys : List Arg) vs ws → evalAll σ (map argVal xs) ≡ just vs → evalAll σ (map argVal ys) ≡ just ws
              → evalAll σ (map argVal (xs ++ ys)) ≡ just (vs L.++ ws)
  evalAll-app σ []       ys vs ws refl hy = hy
  evalAll-app σ (x ∷ xs) ys vs ws hx   hy =
    app-cons σ x xs ys vs ws (λ us hu → evalAll-app σ xs ys us ws hu hy) (inv1 (evalS σ (argVal x)) (evalAll σ (map argVal xs)) hx)

  -- The arguments fixArgs writes: what the call gave.
  fix-vals : ∀ σ ps args avs → evalAll σ (map argVal args) ≡ just avs
           → evalAll σ (map argVal (fixArgs ps args)) ≡ just (callVals (HM.Just ps) (regs σ) (map argReg args) avs)
  fix-vals σ ps args avs h =
    evalAll-app σ (map (λ p → argFor p args) (params ps)) (filter isSlotA args) _ _ (evalAll-params σ (params ps) args avs h) (evalAll-slots σ args avs h)

  -- A constant target's signature, at its value.
  sig-at : ∀ w g tv ps → just (mod2 (bits w) g) ≡ just tv → sigOfConst sigs w g ≡ HM.Just ps → sigAt (lcSigs cfg) tv ≡ HM.Just ps
  sig-at w g tv ps ht e =
    trans (cong₂ sigLookup (cong +_ (sym (just-injective ht))) sg)
          (trans (cong (λ k → sigLookup k sigs) (sym (mod2I-okW w g))) e)

  -- What the fixed call gives the callee: what the call gave.
  len-of : ∀ σ args avs → evalAll σ (map argVal args) ≡ just avs → L.length avs ≡ L.length args
  len-of σ args avs ha = trans (evalAll-len (map argVal args) ha) (len-map argVal args)

  gs-same : ∀ σ w g tv ps args avs → just (mod2 (bits w) g) ≡ just tv → sigOfConst sigs w g ≡ HM.Just ps → evalAll σ (map argVal args) ≡ just avs
          → callGs cfg tv (fixArgs ps args) (callVals (HM.Just ps) (regs σ) (map argReg args) avs) ≡ callGs cfg tv args avs
  gs-same σ w g tv ps args avs ht e ha =
    trans (cong (λ S → callRegs S (map argReg (fixArgs ps args)) (callVals (HM.Just ps) (regs σ) (map argReg args) avs)) (sig-at w g tv ps ht e))
          (trans (Same.regs-same (regs σ) ps args avs (len-of σ args avs ha))
                 (cong (λ S → callRegs S (map argReg args) avs) (sym (sig-at w g tv ps ht e))))

  gv-same : ∀ σ w g tv ps args avs → just (mod2 (bits w) g) ≡ just tv → sigOfConst sigs w g ≡ HM.Just ps → evalAll σ (map argVal args) ≡ just avs
          → callGv cfg (regs σ) tv (fixArgs ps args) (callVals (HM.Just ps) (regs σ) (map argReg args) avs) ≡ callGv cfg (regs σ) tv args avs
  gv-same σ w g tv ps args avs ht e ha =
    trans (cong (λ S → callVals S (regs σ) (map argReg (fixArgs ps args)) (callVals (HM.Just ps) (regs σ) (map argReg args) avs)) (sig-at w g tv ps ht e))
          (trans (Same.vals-same (regs σ) ps args avs (len-of σ args avs ha))
                 (cong (λ S → callVals S (regs σ) (map argReg args) avs) (sym (sig-at w g tv ps ht e))))

  -- A call that returns.
  xcall-just : ∀ {σ σ′ w g c args rs tv avs ev} ps (b : Bool) → sigOfConst sigs w g ≡ HM.Just ps → just (mod2 (bits w) g) ≡ just tv
             → evalAll σ (map argVal args) ≡ just avs → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev
             → (∀ x → In x rs → Fits (resVar x))
             → Exec1 σ (if b then Call (Const w g) c (fixArgs ps args) rs else Call (Const w g) c args rs) (afterCall rs σ′) ev
  xcall-just {σ} {σ′} {w} {g} {c} {args} {rs} {tv} {avs} {ev} ps True e ht ha d f =
    xCall ht (fix-vals σ ps args avs ha)
          (subst₂ (λ G V → done Wd tv G V c σ σ′ ev) (sym (gs-same σ w g tv ps args avs ht e ha)) (sym (gv-same σ w g tv ps args avs ht e ha)) d) f
  xcall-just ps False e ht ha d f = xCall ht ha d f

  xcall-const : ∀ {σ σ′ w g c args rs tv avs ev} (m : HM.Maybe (List Reg)) → sigOfConst sigs w g ≡ m → just (mod2 (bits w) g) ≡ just tv
              → evalAll σ (map argVal args) ≡ just avs → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev
              → (∀ x → In x rs → Fits (resVar x))
              → Exec1 σ (maybe (Call (Const w g) c args rs)
                               (λ ps → if needsFix ps args then Call (Const w g) c (fixArgs ps args) rs else Call (Const w g) c args rs) m)
                      (afterCall rs σ′) ev
  xcall-const {args = args} HM.Nothing    e ht ha d f = xCall ht ha d f
  xcall-const {args = args} (HM.Just ps) e ht ha d f = xcall-just ps (needsFix ps args) e ht ha d f

  xcall : ∀ t {σ σ′ c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
        → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev → (∀ x → In x rs → Fits (resVar x))
        → Exec1 σ (fixStmt sigs (Call t c args rs)) (afterCall rs σ′) ev
  xcall (Const w g)     ht ha d f = xcall-const (sigOfConst sigs w g) refl ht ha d f
  xcall (RegE r)        ht ha d f = xCall ht ha d f
  xcall (MemE w e)      ht ha d f = xCall ht ha d f
  xcall (Bin o a b)     ht ha d f = xCall ht ha d f
  xcall (Shift o a b)   ht ha d f = xCall ht ha d f
  xcall (Rel o a b)     ht ha d f = xCall ht ha d f
  xcall (Logic o a b)   ht ha d f = xCall ht ha d f
  xcall (Not a)         ht ha d f = xCall ht ha d f
  xcall (Un o a)        ht ha d f = xCall ht ha d f
  xcall (ZExt w a)      ht ha d f = xCall ht ha d f
  xcall (SExt w a)      ht ha d f = xCall ht ha d f
  xcall (Trunc w a)     ht ha d f = xCall ht ha d f
  xcall (Sel a b e)     ht ha d f = xCall ht ha d f
  xcall (Unk w x)       ht ha d f = xCall ht ha d f

  -- A call cut inside its callee.
  ccall-just : ∀ {σ w g c args rs tv avs ev} ps (b : Bool) → sigOfConst sigs w g ≡ HM.Just ps → just (mod2 (bits w) g) ≡ just tv
             → evalAll σ (map argVal args) ≡ just avs → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ ev
             → Cut1 σ (if b then Call (Const w g) c (fixArgs ps args) rs else Call (Const w g) c args rs) ev
  ccall-just {σ} {w} {g} {c} {args} {rs} {tv} {avs} {ev} ps True e ht ha d =
    xCallCut ht (fix-vals σ ps args avs ha)
             (subst₂ (λ G V → cut Wd tv G V c σ ev) (sym (gs-same σ w g tv ps args avs ht e ha)) (sym (gv-same σ w g tv ps args avs ht e ha)) d)
  ccall-just ps False e ht ha d = xCallCut ht ha d

  ccall-const : ∀ {σ w g c args rs tv avs ev} (m : HM.Maybe (List Reg)) → sigOfConst sigs w g ≡ m → just (mod2 (bits w) g) ≡ just tv
              → evalAll σ (map argVal args) ≡ just avs → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ ev
              → Cut1 σ (maybe (Call (Const w g) c args rs)
                              (λ ps → if needsFix ps args then Call (Const w g) c (fixArgs ps args) rs else Call (Const w g) c args rs) m) ev
  ccall-const {args = args} HM.Nothing    e ht ha d = xCallCut ht ha d
  ccall-const {args = args} (HM.Just ps) e ht ha d = ccall-just ps (needsFix ps args) e ht ha d

  ccall : ∀ t {σ c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
        → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ ev
        → Cut1 σ (fixStmt sigs (Call t c args rs)) ev
  ccall (Const w g)     ht ha d = ccall-const (sigOfConst sigs w g) refl ht ha d
  ccall (RegE r)        ht ha d = xCallCut ht ha d
  ccall (MemE w e)      ht ha d = xCallCut ht ha d
  ccall (Bin o a b)     ht ha d = xCallCut ht ha d
  ccall (Shift o a b)   ht ha d = xCallCut ht ha d
  ccall (Rel o a b)     ht ha d = xCallCut ht ha d
  ccall (Logic o a b)   ht ha d = xCallCut ht ha d
  ccall (Not a)         ht ha d = xCallCut ht ha d
  ccall (Un o a)        ht ha d = xCallCut ht ha d
  ccall (ZExt w a)      ht ha d = xCallCut ht ha d
  ccall (SExt w a)      ht ha d = xCallCut ht ha d
  ccall (Trunc w a)     ht ha d = xCallCut ht ha d
  ccall (Sel a b e)     ht ha d = xCallCut ht ha d
  ccall (Unk w x)       ht ha d = xCallCut ht ha d

  -- Each statement's run, and the statements'.
  exec1-fix : ∀ {σ s σ′ ev} → Exec1 σ s σ′ ev → Exec1 σ (fixStmt sigs s) σ′ ev
  exec1-fix (xAssign h f)            = xAssign h f
  exec1-fix (xStore h1 h2)           = xStore h1 h2
  exec1-fix (xCall {t = t} ht ha d f) = xcall t ht ha d f
  exec1-fix xComment                 = xComment
  exec1-fix xIntrinsic               = xIntrinsic

  exec-fix : ∀ {σ ss σ′ ev} → Exec σ ss σ′ ev → Exec σ (map (fixStmt sigs) ss) σ′ ev
  exec-fix xNil        = xNil
  exec-fix (xCons x r) = xCons (exec1-fix x) (exec-fix r)

  cut1-fix : ∀ {σ s ev} → Cut1 σ s ev → Cut1 σ (fixStmt sigs s) ev
  cut1-fix (xCallCut {t = t} ht ha d) = ccall t ht ha d

  execcut-fix : ∀ {σ ss ev} → ExecCut σ ss ev → ExecCut σ (map (fixStmt sigs) ss) ev
  execcut-fix (cHere c)    = cHere (cut1-fix c)
  execcut-fix (cThere x r) = cThere (exec1-fix x) (execcut-fix r)

-- ---------------------------------------------------------------------------
-- The blocks' runs.

fixB : Sigs → Block → Block
fixB sigs b = MkBlock (bStart b) (map (fixStmt sigs) (bStmts b)) (bTerm b)

byAddr-fix : ∀ sigs bs → byAddr (fixBlocks sigs bs) ≡ keyed bStart (fixB sigs) bs
byAddr-fix sigs bs = cong fromListM (map-map _ (fixB sigs) bs)

found-fix : ∀ sigs a b bs → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr (fixBlocks sigs bs)) ≡ HM.Just (fixB sigs b)
found-fix sigs a b bs h = trans (cong (lookupM a) (byAddr-fix sigs bs)) (lookup-keyed-just bStart (fixB sigs) a bs b h)

none-fix : ∀ sigs a bs → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr (fixBlocks sigs bs)) ≡ HM.Nothing
none-fix sigs a bs h = trans (cong (lookupM a) (byAddr-fix sigs bs)) (trans (lookup-keyed bStart (fixB sigs) a bs) (cong (fmapM (fixB sigs)) h))

module FixGraph (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (sigs : Sigs) (sg : lcSigs cfg ≡ sigs) where
  open Graph cfg F RF Wd
  open Fix cfg F RF Wd sigs sg

  runs-fix : ∀ {bs a σ e fin} → Runs bs a σ e fin → Runs (fixBlocks sigs bs) a σ e fin
  then-fix : ∀ {bs nx σ e fin} → Then bs nx σ e fin → Then (fixBlocks sigs bs) nx σ e fin

  runs-fix rCut                                    = rCut
  runs-fix {bs} (rStop {a = a} {b = b} h x)          = rStop (found-fix sigs a b bs h) (exec-fix x)
  runs-fix {bs} (rStopIn {a = a} {b = b} h c)        = rStopIn (found-fix sigs a b bs h) (execcut-fix c)
  runs-fix {bs} (rOut {a = a} h)                     = rOut (none-fix sigs a bs h)
  runs-fix {bs} (rBlock {a = a} {b = b} h x g t)     = rBlock (found-fix sigs a b bs h) (exec-fix x) g (then-fix t)

  then-fix (tTo r) = tTo (runs-fix r)
  then-fix tRet    = tRet
  then-fix tEnd    = tEnd
