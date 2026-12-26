-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- framePass's step 3 linked (Link.agda): a call's arguments with slot
-- arguments put after them. The registers and values a call gives keep
-- their depth (the `@sp` argument's value): no slot argument is `@sp`.
module Anamorph.Flow.Frame.Slots.Link.Args where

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
open import Anamorph.Flow.FixCall using (isSlot; nameOff; params)
open import Anamorph.Flow.Sem using (slotRegs; slotVals; callRegs; callVals; paramVal)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Sem.Params using (sl-if; slot-in)
open import Anamorph.Flow.Sem.Prog using (depthOf)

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
