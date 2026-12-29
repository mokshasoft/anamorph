-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- An operator computed in an unsigned type of 32 or 64 bits (plan 0.16,
-- section 4, C6b): PrintE's inW, the operands as they are where their
-- common type is such, else widened; its low n bits right.
module Anamorph.C.PrintE.Sound.InW where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Unit.Base using (tt)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Properties using (≤-trans; ≤ᵇ⇒≤)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty; COp; EBin; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (prom; CEnv)
open import Anamorph.C.IntLaws using (le-T)
open import Anamorph.Prim using (leI; eqI)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; commonTy; wideTy; wideOk; wideAt; widenTo; isLitE; inW2; inW; fix64; modP; u64)
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.PrintE.Sound.Nat using (module NatM)
open import Anamorph.C.PrintE.Sound.Widen using (module WU; hand-l; handR)

-- (the demand within the wide type's bits)
wtySel : ∀ n → n ℕ.≤ 64 → ∀ c b → (n ℕ.≤ᵇ 32) ≡ b →
         leI (tbits (HP.if b then Ty false (+ 32) else u64)) (+ c) ≡ true → n ℕ.≤ c
wtySel n le c true  e h = ≤-trans (≤ᵇ⇒≤ n 32 (subst T (sym e) tt)) (le-T 32 c h)
wtySel n le c false e h = ≤-trans le (le-T 64 c h)

wtyLe : ∀ n → n ℕ.≤ 64 → ∀ c → leI (tbits (wideTy (+ n))) (+ c) ≡ true → n ℕ.≤ c
wtyLe n le c h = wtySel n le c (n ℕ.≤ᵇ 32) refl h

module InWM (j : ℕ) (ρ : CEnv)
            (pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32))
            (pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)) where
  open Meaning j ρ
  open NatM j ρ
  open WU j ρ
  open Wd pT32 pT64

  -- An operator, its value R n va vb, in any unsigned common type of the
  -- demand's bits or more (wideGen, wideBit).
  Gen : COp → (ℕ → ℕ → ℕ → ℕ) → Set
  Gen cop R = ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) k → TC a b ≡ Ty false (+ suc k) → n ℕ.≤ suc k →
              Ok n (R n va vb) (MkP (EBin cop (pe a) (pe b)) (commonTy (pt a) (pt b)) false (+ suc k))

  -- The fallback, both operands converted to the wide type (modP).
  Fall : COp → (ℕ → ℕ → ℕ → ℕ) → Set
  Fall cop R = ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (R n va vb) (modP cop (+ n) a b)

  wAtS : ∀ cop R → Gen cop R → ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
         ∀ s m → TC a b ≡ Ty s (+ suc m) →
         (HP.not (sgn (Ty s (+ suc m))) HP.&& leI (tbits (wideTy (+ n))) (+ suc m)) ≡ true →
         Ok n (R n va vb) (MkP (EBin cop (pe a) (pe b)) (commonTy (pt a) (pt b)) false (tbits (Ty s (+ suc m))))
  wAtS cop R G n va vb a b oa ob le false m eq h = G n va vb a b oa ob m eq (wtyLe n le (suc m) h)
  wAtS cop R G n va vb a b oa ob le true  m eq ()

  wAtSh : ∀ cop R → Gen cop R → ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
          ∀ s m → TC a b ≡ Ty s (+ suc m) → wideOk (+ n) a b ≡ true → Ok n (R n va vb) (wideAt cop a b)
  wAtSh cop R G n va vb a b oa ob le s m eq h =
    subst (λ U → Ok n (R n va vb) (MkP (EBin cop (pe a) (pe b)) (commonTy (pt a) (pt b)) false (tbits U))) (sym (trans (sym (tcEq a b oa ob)) eq))
      (wAtS cop R G n va vb a b oa ob le s m eq
        (subst (λ U → (HP.not (sgn U) HP.&& leI (tbits (wideTy (+ n))) (tbits U)) ≡ true) (trans (sym (tcEq a b oa ob)) eq) h))

  -- (by the common type's shape)
  wideAt-ok : ∀ cop R → Gen cop R → ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
              wideOk (+ n) a b ≡ true → Ok n (R n va vb) (wideAt cop a b)
  wideAt-ok cop R G n va vb a b oa ob le h =
    wAtSh cop R G n va vb a b oa ob le (proj₁ (tcSh a b oa ob)) (proj₁ (proj₂ (tcSh a b oa ob))) (proj₂ (proj₂ (tcSh a b oa ob))) h

  -- inW2, its tests one by one.
  module Br (cop : COp) (R : ℕ → ℕ → ℕ → ℕ) (G : Gen cop R) (M : Fall cop R) (n va vb : ℕ) (a b : P)
            (oa : Ok n va a) (ob : Ok n vb b) (le : n ℕ.≤ 64) where
    wa : Ok n va (widenTo (+ n) a)
    wa = widenTo-ok a oa le
    wb : Ok n vb (widenTo (+ n) b)
    wb = widenTo-ok b ob le

    s4 : ∀ c → wideOk (+ n) (widenTo (+ n) a) (widenTo (+ n) b) ≡ c →
         Ok n (R n va vb) (HP.if c then wideAt cop (widenTo (+ n) a) (widenTo (+ n) b) else modP cop (+ n) a b)
    s4 true  e = wideAt-ok cop R G n va vb _ _ wa wb le e
    s4 false e = M n va vb a b oa ob le

    s3 : ∀ c → wideOk (+ n) (widenTo (+ n) a) b ≡ c →
         Ok n (R n va vb) (HP.if c then wideAt cop (widenTo (+ n) a) b
                           else (HP.if wideOk (+ n) (widenTo (+ n) a) (widenTo (+ n) b) then wideAt cop (widenTo (+ n) a) (widenTo (+ n) b) else modP cop (+ n) a b))
    s3 true  e = wideAt-ok cop R G n va vb _ _ wa ob le e
    s3 false e = s4 _ refl

    s2 : ∀ c → (isLitE (pe a) HP.&& wideOk (+ n) a (widenTo (+ n) b)) ≡ c →
         Ok n (R n va vb) (HP.if c then wideAt cop a (widenTo (+ n) b)
                           else (HP.if wideOk (+ n) (widenTo (+ n) a) b then wideAt cop (widenTo (+ n) a) b
                           else (HP.if wideOk (+ n) (widenTo (+ n) a) (widenTo (+ n) b) then wideAt cop (widenTo (+ n) a) (widenTo (+ n) b) else modP cop (+ n) a b)))
    s2 true  e = wideAt-ok cop R G n va vb _ _ oa wb le (handR (isLitE (pe a)) _ e)
    s2 false e = s3 _ refl

    s1 : ∀ c → wideOk (+ n) a b ≡ c →
         Ok n (R n va vb) (HP.if c then wideAt cop a b
                           else (HP.if isLitE (pe a) HP.&& wideOk (+ n) a (widenTo (+ n) b) then wideAt cop a (widenTo (+ n) b)
                           else (HP.if wideOk (+ n) (widenTo (+ n) a) b then wideAt cop (widenTo (+ n) a) b
                           else (HP.if wideOk (+ n) (widenTo (+ n) a) (widenTo (+ n) b) then wideAt cop (widenTo (+ n) a) (widenTo (+ n) b) else modP cop (+ n) a b))))
    s1 true  e = wideAt-ok cop R G n va vb a b oa ob le e
    s1 false e = s2 _ refl

  inW2-ok : ∀ cop R → Gen cop R → Fall cop R → ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
            Ok n (R n va vb) (inW2 (+ n) cop a b)
  inW2-ok cop R G M n va vb a b oa ob le = Br.s1 cop R G M n va vb a b oa ob le _ refl

  -- (a signed 64-bit operand converted first)
  fix64-sel : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 64 → ∀ c → Ok n v (HP.if c then widenTo (+ n) p else p)
  fix64-sel p o le true  = widenTo-ok p o le
  fix64-sel p o le false = o

  fix64-ok : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 64 → Ok n v (fix64 (+ n) p)
  fix64-ok p o le = fix64-sel p o le (sgn (pt p) HP.&& eqI (tbits (pt p)) (+ 64))

  inW-ok : ∀ cop R → Gen cop R → Fall cop R → ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
           Ok n (R n va vb) (inW (+ n) cop a b)
  inW-ok cop R G M n va vb a b oa ob le = inW2-ok cop R G M n va vb _ _ (fix64-ok a oa le) (fix64-ok b ob le) le
