-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The operators the C prints by a helper of fwdec.h (plan 0.16, section 4,
-- C6b): Sat32 (fw_sat32) and the high halves of products (fw_umulhi,
-- fw_smulhi) and the shifts by a count not known below the width (fw_shl,
-- fw_shr, fw_sar), at each width, of the operands' exact values.
module Anamorph.C.PrintE.Sound.Helpers where

open import Data.Bool.Base using (Bool)
open import Data.Unit.Base using (tt)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; _^_)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Relation.Binary.PropositionalEquality using (refl; _≡_; subst; sym)
open import Data.Product.Base using (proj₁)
open import Data.Integer.Base using (+_)

open import Anamorph.Word using (sat32; mod2; sar)
open import Anamorph.C.Int using (shvOf)
open import Anamorph.C.Syntax using (CSh)
open import Anamorph.C.Int using (CEnv)
open import Anamorph.C.PrintE using (satP; hiP; shvP; shvQ; shK; wBits; exactP)
open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64; ShOp; Shl; Shr; Sar)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.C.PrintE.Sound using (module Meaning)

module HelpersM (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ using (Ok; Exact; exact-ok; sat-ok; hiOf; hi-ok; shv-ok)

  satW : 1 ≤ j → ∀ w va pa → Ok (bits w) va pa → Ok (bits w) (sat32 (bits w) va) (satP (+ suc j) (wBits w) pa)
  satW j1 W1  va pa oa = sat-ok (+ 1) 1 va _ refl (≤ᵇ⇒≤ 1 64 tt) (exact-ok j1 0 va pa oa)
  satW j1 W8  va pa oa = sat-ok (+ 8) 8 va _ refl (≤ᵇ⇒≤ 8 64 tt) (exact-ok j1 7 va pa oa)
  satW j1 W16 va pa oa = sat-ok (+ 16) 16 va _ refl (≤ᵇ⇒≤ 16 64 tt) (exact-ok j1 15 va pa oa)
  satW j1 W32 va pa oa = sat-ok (+ 32) 32 va _ refl (≤ᵇ⇒≤ 32 64 tt) (exact-ok j1 31 va pa oa)
  satW j1 W64 va pa oa = sat-ok (+ 64) 64 va _ refl (≤ᵇ⇒≤ 64 64 tt) (exact-ok j1 63 va pa oa)

  hiW : 1 ≤ j → ∀ s w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
        Ok (bits w) (hiOf s (bits w) va vb) (hiP (+ suc j) s (wBits w) pa pb)
  hiW j1 s W1  va vb pa pb oa ob = hi-ok s (+ 1) 1 va vb _ _ refl (≤ᵇ⇒≤ 1 64 tt) (exact-ok j1 0 va pa oa) (exact-ok j1 0 vb pb ob)
  hiW j1 s W8  va vb pa pb oa ob = hi-ok s (+ 8) 8 va vb _ _ refl (≤ᵇ⇒≤ 8 64 tt) (exact-ok j1 7 va pa oa) (exact-ok j1 7 vb pb ob)
  hiW j1 s W16 va vb pa pb oa ob = hi-ok s (+ 16) 16 va vb _ _ refl (≤ᵇ⇒≤ 16 64 tt) (exact-ok j1 15 va pa oa) (exact-ok j1 15 vb pb ob)
  hiW j1 s W32 va vb pa pb oa ob = hi-ok s (+ 32) 32 va vb _ _ refl (≤ᵇ⇒≤ 32 64 tt) (exact-ok j1 31 va pa oa) (exact-ok j1 31 vb pb ob)
  hiW j1 s W64 va vb pa pb oa ob = hi-ok s (+ 64) 64 va vb _ _ refl (≤ᵇ⇒≤ 64 64 tt) (exact-ok j1 63 va pa oa) (exact-ok j1 63 vb pb ob)

  -- (an exact value of a width; the widths are of 64 bits or fewer)
  exW : 1 ≤ j → ∀ w va pa → Ok (bits w) va pa → Exact (bits w) va (exactP (+ suc j) (wBits w) pa)
  exW j1 W1  va pa oa = exact-ok j1 0 va pa oa
  exW j1 W8  va pa oa = exact-ok j1 7 va pa oa
  exW j1 W16 va pa oa = exact-ok j1 15 va pa oa
  exW j1 W32 va pa oa = exact-ok j1 31 va pa oa
  exW j1 W64 va pa oa = exact-ok j1 63 va pa oa

  le64 : ∀ w → bits w ≤ 64
  le64 W1  = ≤ᵇ⇒≤ 1 64 tt
  le64 W8  = ≤ᵇ⇒≤ 8 64 tt
  le64 W16 = ≤ᵇ⇒≤ 16 64 tt
  le64 W32 = ≤ᵇ⇒≤ 32 64 tt
  le64 W64 = ≤ᵇ⇒≤ 64 64 tt

  shvW : 1 ≤ j → ∀ o w u va vc pa pc → Ok (bits w) va pa → Ok (bits u) vc pc →
         Ok (bits w) (mod2 (bits w) (+ shvOf (shK o) (bits w) va vc)) (shvP (+ suc j) o (wBits w) (wBits u) pa pc)
  shvW j1 o W1  u va vc pa pc oa oc = shv-ok (shK o) (+ 1) 1 (bits u) va vc _ _ refl (le64 W1 ) (le64 u) (exW j1 W1  va pa oa) (exW j1 u vc pc oc)
  shvW j1 o W8  u va vc pa pc oa oc = shv-ok (shK o) (+ 8) 8 (bits u) va vc _ _ refl (le64 W8 ) (le64 u) (exW j1 W8  va pa oa) (exW j1 u vc pc oc)
  shvW j1 o W16 u va vc pa pc oa oc = shv-ok (shK o) (+ 16) 16 (bits u) va vc _ _ refl (le64 W16) (le64 u) (exW j1 W16 va pa oa) (exW j1 u vc pc oc)
  shvW j1 o W32 u va vc pa pc oa oc = shv-ok (shK o) (+ 32) 32 (bits u) va vc _ _ refl (le64 W32) (le64 u) (exW j1 W32 va pa oa) (exW j1 u vc pc oc)
  shvW j1 o W64 u va vc pa pc oa oc = shv-ok (shK o) (+ 64) 64 (bits u) va vc _ _ refl (le64 W64) (le64 u) (exW j1 W64 va pa oa) (exW j1 u vc pc oc)

  -- (an arithmetic shift of a bit: the bit)
  sar1 : ∀ v k → v < 2 → mod2 1 (+ sar 1 v k) ≡ v
  sar1 zero zero l = refl
  sar1 zero (suc k) l = refl
  sar1 (suc zero) zero l = refl
  sar1 (suc zero) (suc k) l = refl
  sar1 (suc (suc v)) k (s≤s (s≤s ()))

  shvQW : 1 ≤ j → ∀ o w u va vc pa pc → Ok (bits w) va pa → Ok (bits u) vc pc → va < 2 ^ bits w →
          Ok (bits w) (mod2 (bits w) (+ shvOf (shK o) (bits w) va vc)) (shvQ (+ suc j) o (wBits w) (wBits u) pa pc)
  shvQW j1 Shl w u va vc pa pc oa oc lt = shvW j1 Shl w u va vc pa pc oa oc
  shvQW j1 Shr w u va vc pa pc oa oc lt = shvW j1 Shr w u va vc pa pc oa oc
  shvQW j1 Sar W1 u va vc pa pc oa oc lt = subst (λ v → Ok 1 v _) (sym (sar1 va vc lt)) (proj₁ (exW j1 W1 va pa oa))
  shvQW j1 Sar W8 u va vc pa pc oa oc lt = shvW j1 Sar W8 u va vc pa pc oa oc
  shvQW j1 Sar W16 u va vc pa pc oa oc lt = shvW j1 Sar W16 u va vc pa pc oa oc
  shvQW j1 Sar W32 u va vc pa pc oa oc lt = shvW j1 Sar W32 u va vc pa pc oa oc
  shvQW j1 Sar W64 u va vc pa pc oa oc lt = shvW j1 Sar W64 u va vc pa pc oa oc
