-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The statement printer's soundness (plan 0.16, section 4, C6c, step 4),
-- under PrintE's premises (Anamorph.C.PrintE.Sound.Top's: the C variables
-- hold the registers' values, C's load is the machine's, the names'
-- addresses): an assignment's printed value, converted to the variable's
-- type as C converts it, is the IR's value.
module Anamorph.C.PrintS.Sound where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_; _^_)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ^-monoʳ-≤; <-≤-trans; <⇒≤)
import Data.Integer.Properties as ℤP
open import Data.Bool.Base using (T)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM

open import Anamorph.Prim using (eqI; ltI)
open import Anamorph.IR.Expr using (Expr; Reg; regName; regW; widthOf)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.IR.Range using (range)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.C.Syntax using (CE; CTy; AtS) renaming (bits to tbits)
open import Anamorph.C.Int using (CEnv; var; load; addr; conv; num; module Sem)
open import Anamorph.C.PrintE using (P; Flt; Ix; MkIx; IxB; PCfg; prE; pe; pt; exactP; wBits)
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (wBits-ok)
open import Anamorph.C.PrintE.Sound.Top using (module Top)
open import Anamorph.C.PrintE.Sound.TopBase using (module TopB)
open import Anamorph.C.PrintS

-- (the tests' meaning)
eqI-nat : ∀ a b → eqI a b ≡ true → a ≡ b
eqI-nat (+ m) (+ n) e = cong +_ (≡ᵇ⇒≡ m n (subst T (sym e) tt))
eqI-nat ℤ.-[1+ m ] ℤ.-[1+ n ] e = cong ℤ.-[1+_] (≡ᵇ⇒≡ m n (subst T (sym e) tt))
eqI-nat (+ m) ℤ.-[1+ n ] ()
eqI-nat ℤ.-[1+ m ] (+ n) ()

ltI-ok : ∀ a b → ltI a b ≡ true → a ℤ.< b
ltI-ok a b e = ℤP.<ᵇ⇒< (subst T (sym e) tt)

ltNat : ∀ {m n} → + m ℤ.< + n → m < n
ltNat (ℤ.+<+ p) = p

module SetOk (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool) (sy : ℤ → ℤ → HM.Maybe HP.String) (isPtr : HP.String → Bool)
           (sa : HP.String → ℤ → ℤ → HM.Maybe AtS) (sas : HP.String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : HP.String → HP.String → Bool) (elm : HP.String → HM.Maybe ℤ) (pty : HP.String → HP.String)
           (vw : HP.String → ℤ)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (regs : ∀ r → wBits (regW r) ≡ vw (regName r) → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r)))
           (mem : ∀ w2 x → mod2 w2 (+ load ρ w2 x) ≡ mod2 w2 (IMeaning.load M w2 x))
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → addr ρ nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + addr ρ nm ℤ.+ o ≡ k)
           (fl : Expr → HM.Maybe Flt)
           (flts : ∀ e s b x → fl e ≡ HM.Just (Anamorph.C.PrintE.MkFlt s b) → IMeaning.eval M e ≡ just x → var ρ s ≡ x)
           (ixb : ℤ → ℤ → HM.Maybe IxB) where
  open Top M j ρ sg sy isPtr sa sas si sis same elm pty vw j6 j31 regs mem syms ixs fl flts ixb using (prE-ok)
  open TopB M j ρ sg sy isPtr sa sas si sis same elm pty vw j6 j31 regs mem syms ixs fl flts ixb using (c; exAt)
  open Meaning j ρ using (Ok; module CS)
  module IM = IMeaning M

  -- (the two tests of setVal, by their values)
  setValB : ∀ {e w} → e ∶ w → ∀ x p ce vb vt → IM.eval e ≡ just x → prE c e ≡ HM.Just p → tbits vt ≡ + vb
          → ∀ b1 b2 → eqI (wBits w) (+ vb) ≡ b1 → ltI (wBits w) (+ vb) ≡ b2
          → (HP.if b1 then HM.Just (pe p) else (HP.if b2 then HM.Just (pe (exactP (+ suc j) (wBits w) p)) else HM.Nothing)) ≡ HM.Just ce
          → Σ ℕ (λ y → CS.eval ce ≡ just y ⊗ conv vt (num (CS.tyOf ce) y) ≡ x)
  setValB {e} {w} h x p ce vb vt ev hp tv true b2 e1 e2 refl =
    let o = prE-ok h x p ev hp
        vbw : vb ≡ bits w
        vbw = cong ℤ.∣_∣ (trans (sym (eqI-nat (wBits w) (+ vb) e1)) (wBits-ok w))
    in Ok.okX o , Ok.okEv o ,
       trans (cong₂ (λ n t → mod2 n (num t (Ok.okX o))) (trans (cong ℤ.∣_∣ tv) vbw) (Ok.okTy o)) (Ok.okLow o)
  setValB {e} {w} h x p ce vb vt ev hp tv false true e1 e2 refl =
    let ex = exAt w x p (prE-ok h x p ev hp)
        o = proj₁ ex
        lt : bits w < vb
        lt = ltNat (subst (λ z → z ℤ.< + vb) (wBits-ok w) (ltI-ok (wBits w) (+ vb) e2))
    in Ok.okX o , Ok.okEv o ,
       trans (cong₂ (λ n t → mod2 n (num t (Ok.okX o))) (cong ℤ.∣_∣ tv) (Ok.okTy o))
         (trans (cong (mod2 vb) (proj₂ ex)) (mod2-id vb (<-≤-trans (range M h ev) (^-monoʳ-≤ 2 (<⇒≤ lt)))))
  setValB h x p ce vb vt ev hp tv false false e1 e2 ()

  -- An assignment's value: the pattern the variable (of vb bits, its type
  -- vt) is given is the IR's value.
  setVal-ok : ∀ {e w} → e ∶ w → ∀ x p ce vb vt → IM.eval e ≡ just x → prE c e ≡ HM.Just p → tbits vt ≡ + vb
            → setVal (+ suc j) (+ vb) (wBits w) p ≡ HM.Just ce
            → Σ ℕ (λ y → CS.eval ce ≡ just y ⊗ conv vt (num (CS.tyOf ce) y) ≡ x)
  setVal-ok {e} {w} h x p ce vb vt ev hp tv hs =
    setValB h x p ce vb vt ev hp tv (eqI (wBits w) (+ vb)) (ltI (wBits w) (+ vb)) refl refl hs
