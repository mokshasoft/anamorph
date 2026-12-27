-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- framePass's step 3 linked (Link.agda): a call's arguments with slot
-- arguments put after them. The registers and values a call gives keep
-- their depth (the `@sp` argument's value): no slot argument is `@sp`.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC

module Anamorph.Flow.Frame.Slots.Link.Args (cp : ℕ) where

open import Haskell.Prelude hiding (Eq; ⊥; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Bool.Base as DB
import Data.List.Base as L
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (eqS)
open import Anamorph.Flow.FixCall using (isSlot; nameOff; offOf; params)
open import Anamorph.Flow.Sem using (slotRegs; slotVals; callRegs; callVals; paramVal)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Sem.Params using (sl-if; slot-in)
open import Anamorph.Flow.Sem.Prog using (depthOf; realArgs)
open import Anamorph.Flow.Sem using (valOf)
open import Anamorph.Flow.FixCall using (sameReg)
import Haskell.Prim.Maybe as HMb
open import Anamorph.Word using (mod2)
open import Anamorph.IR.Typing using (bits)

-- none of the registers is the depth's
NoSpL : List Reg → Set
NoSpL hs = ∀ h → In h hs → (regName h == "@sp") ≡ False

ifapp : ∀ {A : Set} (b : Bool) (g : A) (P Q : List A) → (DB.if b then g ∷ (P ++ Q) else (P ++ Q)) ≡ (DB.if b then g ∷ P else P) ++ Q
ifapp True  g P Q = refl
ifapp False g P Q = refl

slotRegs-app : ∀ gs vs hs ws → SameLen gs vs → slotRegs (gs ++ hs) (vs ++ ws) ≡ slotRegs gs vs ++ slotRegs hs ws
slotRegs-app []       []       hs ws sl-nil      = refl
slotRegs-app (g ∷ gs) (v ∷ vs) hs ws (sl-cons l) =
  trans (cong (λ X → DB.if isSlot (regName g) then g ∷ X else X) (slotRegs-app gs vs hs ws l))
        (ifapp (isSlot (regName g)) g (slotRegs gs vs) (slotRegs hs ws))

slotVals-app : ∀ gs vs hs ws → SameLen gs vs → slotVals (gs ++ hs) (vs ++ ws) ≡ slotVals gs vs ++ slotVals hs ws
slotVals-app []       []       hs ws sl-nil      = refl
slotVals-app (g ∷ gs) (v ∷ vs) hs ws (sl-cons l) =
  trans (cong (λ X → DB.if isSlot (regName g) then v ∷ X else X) (slotVals-app gs vs hs ws l))
        (ifapp (isSlot (regName g)) v (slotVals gs vs) (slotVals hs ws))

slot-len : ∀ gs vs → SameLen gs vs → SameLen (slotRegs gs vs) (slotVals gs vs)
slot-len []       []       sl-nil      = sl-nil
slot-len (g ∷ gs) (v ∷ vs) (sl-cons l) = sl-if (isSlot (regName g)) g v (slot-len gs vs l)

sl-map : ∀ {A B : Set} (f : A → B) (xs : List A) → SameLen xs (map f xs)
sl-map f []       = sl-nil
sl-map f (x ∷ xs) = sl-cons (sl-map f xs)

depth-none′ : ∀ hs ws → NoSpL hs → depthOf hs ws ≡ Nothing
depth-none′ []       ws       h = refl
depth-none′ (g ∷ hs) []       h = refl
depth-none′ (g ∷ hs) (w ∷ ws) h =
  trans (cong (λ c → if c then Just w else depthOf hs ws) (h g in-here)) (depth-none′ hs ws (λ x i → h x (in-there i)))

-- registers after those holding the depth, or none of them the depth's
depth-app : ∀ gs vs hs ws → SameLen gs vs → NoSpL hs → depthOf (gs ++ hs) (vs ++ ws) ≡ depthOf gs vs
depth-app []       []       hs ws sl-nil      h = depth-none′ hs ws h
depth-app (g ∷ gs) (v ∷ vs) hs ws (sl-cons l) h =
  cong (λ X → if regName g == "@sp" then Just v else X) (depth-app gs vs hs ws l h)

-- registers before, none of them the depth's
depth-skip : ∀ ps vs hs ws → SameLen ps vs → NoSpL ps → depthOf (ps L.++ hs) (vs L.++ ws) ≡ depthOf hs ws
depth-skip []       []       hs ws sl-nil      h = refl
depth-skip (p ∷ ps) (v ∷ vs) hs ws (sl-cons l) h =
  trans (cong (λ c → if c then Just v else depthOf (ps L.++ hs) (vs L.++ ws)) (h p in-here))
        (depth-skip ps vs hs ws l (λ x i → h x (in-there i)))

nosp-slot : ∀ hs ws → NoSpL hs → NoSpL (slotRegs hs ws)
nosp-slot hs ws h x i = h x (slot-in x hs ws i)

-- a call's depth, with slot arguments after its own
depth-call : ∀ (sig : Maybe (List Reg)) (ρ : String → Integer) gs vs hs ws → SameLen gs vs → NoSpL hs
           → (∀ ps → sig ≡ Just ps → NoSpL (params ps))
           → depthOf (callRegs sig (gs ++ hs) (vs ++ ws)) (callVals sig ρ (gs ++ hs) (vs ++ ws)) ≡ depthOf (callRegs sig gs vs) (callVals sig ρ gs vs)
depth-call Nothing   ρ gs vs hs ws l h hp = depth-app gs vs hs ws l h
depth-call (Just ps) ρ gs vs hs ws l h hp =
  trans (depth-skip (params ps) (map (paramVal ρ (gs ++ hs) (vs ++ ws)) (params ps)) _ _ (sl-map _ (params ps)) (hp ps refl))
        (trans (cong₂ depthOf (slotRegs-app gs vs hs ws l) (slotVals-app gs vs hs ws l))
               (trans (depth-app (slotRegs gs vs) (slotVals gs vs) (slotRegs hs ws) (slotVals hs ws) (slot-len gs vs l) (nosp-slot hs ws h))
                      (sym (depth-skip (params ps) (map (paramVal ρ gs vs) (params ps)) _ _ (sl-map _ (params ps)) (hp ps refl)))))

-- a register named as a slot is not the depth's
nj : ∀ {o : Integer} → Nothing ≡ Just o → ⊥
nj ()

noff-b : ∀ n o (b : Bool) → (n == "@sp") ≡ b → nameOff n ≡ Just o → b ≡ False
noff-b n o False e h = refl
noff-b n o True  e h = ⊥-elim (nj (trans (sym (cong nameOff (eqS n "@sp" e))) h))

noff-nsp : ∀ n o → nameOff n ≡ Just o → (n == "@sp") ≡ False
noff-nsp n o h = noff-b n o (n == "@sp") refl h

-- nor is one of no slot's name
or-lF : ∀ (a b : Bool) → (a || b) ≡ False → a ≡ False
or-lF False b _ = refl

nslot-nsp : ∀ n → isSlot n ≡ False → (n == "@sp") ≡ False
nslot-nsp n h = or-lF (n == "@sp") _ h

-- ---------------------------------------------------------------------------
-- A name with an offset is a slot's; one of no slot's has none

or-T : ∀ (a : Bool) → (a || True) ≡ True
or-T True  = refl
or-T False = refl

or-rF : ∀ (a b : Bool) → (a || b) ≡ False → b ≡ False
or-rF False b h = h

ns-b : ∀ n o (b : Bool) → (take 4 n == "stk.") ≡ b → (if b then offOf (drop 4 n) else Nothing) ≡ Just o → isSlot n ≡ True
ns-b n o True  e h = trans (cong (λ z → (n == "@sp") || z) e) (or-T (n == "@sp"))
ns-b n o False e h = ⊥-elim (nj h)

noff-slot : ∀ n o → nameOff n ≡ Just o → isSlot n ≡ True
noff-slot n o h = ns-b n o (take 4 n == "stk.") refl h

nn-b : ∀ n (b : Bool) → b ≡ False → (if b then offOf (drop 4 n) else Nothing) ≡ Nothing
nn-b n False refl = refl

nslot-noff : ∀ n → isSlot n ≡ False → nameOff n ≡ Nothing
nslot-noff n h = nn-b n (take 4 n == "stk.") (or-rF (n == "@sp") _ h)

-- ---------------------------------------------------------------------------
-- The depth of a call's slot arguments alone (`@sp` is a slot's name)

ds-b : ∀ g gs v vs (b : Bool) → isSlot (regName g) ≡ b
     → depthOf (DB.if b then g ∷ slotRegs gs vs else slotRegs gs vs) (DB.if b then v ∷ slotVals gs vs else slotVals gs vs) ≡ depthOf (g ∷ gs) (v ∷ vs)
depth-slot : ∀ gs vs → depthOf (slotRegs gs vs) (slotVals gs vs) ≡ depthOf gs vs
ds-b g gs v vs True  e = cong (λ X → if regName g == "@sp" then Just v else X) (depth-slot gs vs)
ds-b g gs v vs False e = trans (depth-slot gs vs) (sym (cong (λ c → if c then Just v else depthOf gs vs) (nslot-nsp (regName g) e)))
depth-slot []       vs       = refl
depth-slot (g ∷ gs) []       = refl
depth-slot (g ∷ gs) (v ∷ vs) = ds-b g gs v vs (isSlot (regName g)) refl

-- registers all of slot names: kept whole
sr-all : ∀ hs ws → SameLen hs ws → (∀ h → In h hs → isSlot (regName h) ≡ True) → slotRegs hs ws ≡ hs
sr-all []       []       sl-nil      h = refl
sr-all (g ∷ hs) (w ∷ ws) (sl-cons l) h =
  trans (cong (λ b → DB.if b then g ∷ slotRegs hs ws else slotRegs hs ws) (h g in-here)) (cong (g ∷_) (sr-all hs ws l (λ q i → h q (in-there i))))

sv-all : ∀ hs ws → SameLen hs ws → (∀ h → In h hs → isSlot (regName h) ≡ True) → slotVals hs ws ≡ ws
sv-all []       []       sl-nil      h = refl
sv-all (g ∷ hs) (w ∷ ws) (sl-cons l) h =
  trans (cong (λ b → DB.if b then w ∷ slotVals hs ws else slotVals hs ws) (h g in-here)) (cong (w ∷_) (sv-all hs ws l (λ q i → h q (in-there i))))

-- the two appends
hl-app : ∀ {A : Set} (xs ys : List A) → (xs ++ ys) ≡ (xs L.++ ys)
hl-app []       ys = refl
hl-app (x ∷ xs) ys = cong (x ∷_) (hl-app xs ys)

-- ---------------------------------------------------------------------------
-- What an external callee is given: no slot argument

ra-ifapp : ∀ (b : Bool) (P Q R : List ℕ) v → P ≡ Q L.++ R → (if b then P else v ∷ P) ≡ (if b then Q else v ∷ Q) L.++ R
ra-ifapp True  P Q R v e = e
ra-ifapp False P Q R v e = cong (v ∷_) e

ra-app : ∀ gs vs hs ws → SameLen gs vs → realArgs (gs ++ hs) (vs ++ ws) ≡ realArgs gs vs L.++ realArgs hs ws
ra-app []       []       hs ws sl-nil      = refl
ra-app (g ∷ gs) (v ∷ vs) hs ws (sl-cons l) = ra-ifapp (isSlot (regName g)) _ _ _ v (ra-app gs vs hs ws l)

ra-appL : ∀ gs vs hs ws → SameLen gs vs → realArgs (gs L.++ hs) (vs L.++ ws) ≡ realArgs gs vs L.++ realArgs hs ws
ra-appL []       []       hs ws sl-nil      = refl
ra-appL (g ∷ gs) (v ∷ vs) hs ws (sl-cons l) = ra-ifapp (isSlot (regName g)) _ _ _ v (ra-appL gs vs hs ws l)

ra-ifT : ∀ (b : Bool) (P : List ℕ) v → b ≡ True → (if b then P else v ∷ P) ≡ P
ra-ifT True P v e = refl

ra-slot : ∀ hs ws → (∀ h → In h hs → isSlot (regName h) ≡ True) → realArgs hs ws ≡ []
ra-slot []       ws       h = refl
ra-slot (g ∷ hs) []       h = refl
ra-slot (g ∷ hs) (w ∷ ws) h = trans (ra-ifT (isSlot (regName g)) _ w (h g in-here)) (ra-slot hs ws (λ q i → h q (in-there i)))

ra-sr-b : ∀ g gs v vs (b : Bool) → isSlot (regName g) ≡ b → realArgs (slotRegs gs vs) (slotVals gs vs) ≡ []
        → realArgs (DB.if b then g ∷ slotRegs gs vs else slotRegs gs vs) (DB.if b then v ∷ slotVals gs vs else slotVals gs vs) ≡ []
ra-sr-b g gs v vs True  e ih = trans (ra-ifT (isSlot (regName g)) _ v e) ih
ra-sr-b g gs v vs False e ih = ih

ra-sr : ∀ gs vs → realArgs (slotRegs gs vs) (slotVals gs vs) ≡ []
ra-sr []       vs       = refl
ra-sr (g ∷ gs) []       = refl
ra-sr (g ∷ gs) (v ∷ vs) = ra-sr-b g gs v vs (isSlot (regName g)) refl (ra-sr gs vs)

-- a parameter's value: none of the slot arguments after the call's own
tf′ : True ≡ False → ⊥
tf′ ()

sr-F2 : ∀ h p (b : Bool) → (regName h == regName p) ≡ b → isSlot (regName h) ≡ True → isSlot (regName p) ≡ False → sameReg h p ≡ False
sr-F2 h p True  e hs hp = ⊥-elim (tf′ (trans (sym hs) (trans (cong isSlot (eqS (regName h) (regName p) e)) hp)))
sr-F2 h p False e hs hp = cong (_&& eqW (regW h) (regW p)) e

sr-F : ∀ h p → isSlot (regName h) ≡ True → isSlot (regName p) ≡ False → sameReg h p ≡ False
sr-F h p = sr-F2 h p (regName h == regName p) refl

vo-none : ∀ p hs ws → (∀ h → In h hs → sameReg h p ≡ False) → valOf p hs ws ≡ HMb.Nothing
vo-none p []       ws       h = refl
vo-none p (g ∷ hs) []       h = refl
vo-none p (g ∷ hs) (w ∷ ws) h =
  trans (cong (λ b → DB.if b then HMb.Just w else valOf p hs ws) (h g in-here)) (vo-none p hs ws (λ q i → h q (in-there i)))

vo-app : ∀ p gs vs hs ws → SameLen gs vs → (∀ h → In h hs → sameReg h p ≡ False) → valOf p (gs ++ hs) (vs ++ ws) ≡ valOf p gs vs
vo-app p []       []       hs ws sl-nil      h = vo-none p hs ws h
vo-app p (g ∷ gs) (v ∷ vs) hs ws (sl-cons l) h = cong (λ X → DB.if sameReg g p then HMb.Just v else X) (vo-app p gs vs hs ws l h)

pv-app : ∀ (ρ : String → Integer) gs vs hs ws → SameLen gs vs → (∀ h → In h hs → isSlot (regName h) ≡ True)
       → ∀ p → isSlot (regName p) ≡ False → paramVal ρ (gs ++ hs) (vs ++ ws) p ≡ paramVal ρ gs vs p
pv-app ρ gs vs hs ws sl hs-s p ps =
  cong (HMb.maybe (mod2 (bits (regW p)) (ρ (regName p))) (λ v → v)) (vo-app p gs vs hs ws sl (λ h i → sr-F h p (hs-s h i) ps))

map-pv : ∀ (ρ : String → Integer) gs vs hs ws → SameLen gs vs → (∀ h → In h hs → isSlot (regName h) ≡ True)
       → ∀ ps → (∀ p → In p ps → isSlot (regName p) ≡ False) → map (paramVal ρ (gs ++ hs) (vs ++ ws)) ps ≡ map (paramVal ρ gs vs) ps
map-pv ρ gs vs hs ws sl hs-s []       h = refl
map-pv ρ gs vs hs ws sl hs-s (p ∷ ps) h = cong₂ _∷_ (pv-app ρ gs vs hs ws sl hs-s p (h p in-here)) (map-pv ρ gs vs hs ws sl hs-s ps (λ q i → h q (in-there i)))

