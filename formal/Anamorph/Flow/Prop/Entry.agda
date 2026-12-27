-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Propagation's start (plan 0.16, section 3, the whole program): its
-- output reads a kept flag's copy (flagVar) where the input reads the
-- flag, so a run of the output starts from a state whose copies hold the
-- flags (Theorem's InvF). A callee's entry leaves every name but its
-- interface any value (Prog's Enter, TailEnter), so the output's run may
-- start from the input's state with the copies written: that changes no
-- other name (a copy's name overlaps no other, FreshOK's fresh-own),
-- keeps a state that can be (a register file's write), and makes each
-- copy hold its flag (no two kept flags share a copy, flag-inj).
module Anamorph.Flow.Prop.Entry where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2; modulus)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Prop using (PropCfg; pcRegAt; keptFlag; flagVar)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; eqS; eqS-refl; bool)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names using (memberN)

T≢F′ : True ≡ False → ⊥
T≢F′ ()

module EntryCopies (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg)
  -- the kept flags, listed (the model's registers are finitely many)
  (flags    : List String)
  (flagsAll : ∀ k → keptFlag pc k ≡ True → In k flags)
  -- FreshOK's laws of the names propagation makes
  (freshOwn : ∀ n m → Rels.Fresh cfg pc F RF m → n ∈N lcOverlaps cfg m → n ≡ m)
  (flagInj  : ∀ a b → keptFlag pc a ≡ True → flagVar a ≡ flagVar b → a ≡ b)
  -- a flag's copy fits, as its register does
  (flagFit  : ∀ k q → pcRegAt pc k ≡ HM.Just q → RegFile.Fits RF (MkReg (flagVar k) (regW q))) where
  open RegFile RF
  open Rels cfg pc F RF using (Fresh; InVar)

  -- The copy of flag k written, from the start state's registers ρ0.
  copyAt : (Name → ℤ) → (Name → ℤ) → String → HM.Maybe Reg → (Name → ℤ)
  copyAt ρ0 ρ k HM.Nothing  = ρ
  copyAt ρ0 ρ k (HM.Just q) = write (MkReg (flagVar k) (regW q)) (mod2 (bits (regW q)) (ρ0 k)) ρ

  copiesIn : (Name → ℤ) → List String → (Name → ℤ)
  copiesIn ρ0 []       = ρ0
  copiesIn ρ0 (k ∷ ks) = copyAt ρ0 (copiesIn ρ0 ks) k (pcRegAt pc k)

  -- The state with every kept flag's copy holding it.
  copies : St → St
  copies σ = st (copiesIn (regs σ) flags) (bytes σ)

  -- -------------------------------------------------------------------------
  -- It can be.

  copyAt-ok : ∀ ρ0 ρ k m → Ok ρ → Ok (copyAt ρ0 ρ k m)
  copyAt-ok ρ0 ρ k HM.Nothing  o = o
  copyAt-ok ρ0 ρ k (HM.Just q) o = write-ok (MkReg (flagVar k) (regW q)) (mod2 (bits (regW q)) (ρ0 k)) ρ o

  copiesIn-ok : ∀ ρ0 ks → Ok ρ0 → Ok (copiesIn ρ0 ks)
  copiesIn-ok ρ0 []       o = o
  copiesIn-ok ρ0 (k ∷ ks) o = copyAt-ok ρ0 (copiesIn ρ0 ks) k (pcRegAt pc k) (copiesIn-ok ρ0 ks o)

  copies-ok : ∀ σ → Ok (regs σ) → Ok (regs (copies σ))
  copies-ok σ o = copiesIn-ok (regs σ) flags o

  -- -------------------------------------------------------------------------
  -- Every other name, as it was.

  -- A name a copy's write reaches is the copy.
  off-b : ∀ n k → (n ≡ flagVar k → ⊥) → (b : Bool) → memberN n (lcOverlaps cfg (flagVar k)) ≡ b
        → n ∉N lcOverlaps cfg (flagVar k)
  off-b n k ne False e = e
  off-b n k ne True  e = magic (ne (freshOwn n (flagVar k) (k , inj₁ refl) e))

  off-copy : ∀ n k → (n ≡ flagVar k → ⊥) → n ∉N lcOverlaps cfg (flagVar k)
  off-copy n k ne = off-b n k ne (memberN n (lcOverlaps cfg (flagVar k))) refl

  copyAt-other : ∀ ρ0 ρ k m n → (n ≡ flagVar k → ⊥) → copyAt ρ0 ρ k m n ≡ ρ n
  copyAt-other ρ0 ρ k HM.Nothing  n ne = refl
  copyAt-other ρ0 ρ k (HM.Just q) n ne = frame (MkReg (flagVar k) (regW q)) (mod2 (bits (regW q)) (ρ0 k)) ρ n (off-copy n k ne)

  copiesIn-nf : ∀ ρ0 ks n → (Fresh n → ⊥) → copiesIn ρ0 ks n ≡ ρ0 n
  copiesIn-nf ρ0 []       n nf = refl
  copiesIn-nf ρ0 (k ∷ ks) n nf =
    trans (copyAt-other ρ0 (copiesIn ρ0 ks) k (pcRegAt pc k) n (λ e → nf (k , inj₁ e))) (copiesIn-nf ρ0 ks n nf)

  copies-nf : ∀ σ n → (Fresh n → ⊥) → regs (copies σ) n ≡ regs σ n
  copies-nf σ n nf = copiesIn-nf (regs σ) flags n nf

  -- -------------------------------------------------------------------------
  -- Each kept flag's copy holds it.

  copyAt-here : ∀ ρ0 ρ k q → Ok ρ → pcRegAt pc k ≡ HM.Just q
              → mod2 (bits (regW q)) (copyAt ρ0 ρ k (pcRegAt pc k) (flagVar k)) ≡ mod2 (bits (regW q)) (ρ0 k)
  copyAt-here ρ0 ρ k q o e =
    subst (λ m → mod2 (bits (regW q)) (copyAt ρ0 ρ k m (flagVar k)) ≡ mod2 (bits (regW q)) (ρ0 k)) (sym e)
          (write-read (MkReg (flagVar k) (regW q)) (mod2 (bits (regW q)) (ρ0 k)) ρ o (flagFit k q e) (mod2-< (bits (regW q)) (ρ0 k)))

  -- (another flag's copy is not k's: no two kept flags share one)
  other-copy : ∀ k j → keptFlag pc k ≡ True → (j ≡ k → ⊥) → flagVar k ≡ flagVar j → ⊥
  other-copy k j kf ne e = ne (sym (flagInj k j kf e))

  ne-F′ : ∀ (a b : String) → (a == b) ≡ False → a ≡ b → ⊥
  ne-F′ a .a f refl = T≢F′ (trans (sym (eqS-refl a)) f)

  mutual
    copiesIn-inv : ∀ ρ0 ks k q → Ok ρ0 → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → In k ks
                 → mod2 (bits (regW q)) (copiesIn ρ0 ks (flagVar k)) ≡ mod2 (bits (regW q)) (ρ0 k)
    copiesIn-inv ρ0 (j ∷ ks) k q o kf e i = inv-at ρ0 j ks k q o kf e (j == k) refl i

    inv-at : ∀ ρ0 j ks k q → Ok ρ0 → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → (b : Bool) → (j == k) ≡ b → In k (j ∷ ks)
           → mod2 (bits (regW q)) (copiesIn ρ0 (j ∷ ks) (flagVar k)) ≡ mod2 (bits (regW q)) (ρ0 k)
    inv-at ρ0 j ks k q o kf e True  t _ =
      subst (λ z → mod2 (bits (regW q)) (copyAt ρ0 (copiesIn ρ0 ks) z (pcRegAt pc z) (flagVar k)) ≡ mod2 (bits (regW q)) (ρ0 k))
            (sym (eqS j k t)) (copyAt-here ρ0 (copiesIn ρ0 ks) k q (copiesIn-ok ρ0 ks o) e)
    inv-at ρ0 j ks .j q o kf e False f in-here = magic (ne-F′ j j f refl)
    inv-at ρ0 j ks k q o kf e False f (in-there i′) =
      trans (cong (mod2 (bits (regW q))) (copyAt-other ρ0 (copiesIn ρ0 ks) j (pcRegAt pc j) (flagVar k) (other-copy k j kf (ne-F′ j k f))))
            (copiesIn-inv ρ0 ks k q o kf e i′)

  copies-inv : ∀ σ → Ok (regs σ) → ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → InVar σ (copies σ) k q
  copies-inv σ o k q kf e = copiesIn-inv (regs σ) flags k q o kf e (flagsAll k kf)
