-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- A write (plan 0.16, section 3): the machine writes a register, the
-- variables the one of its name, and the holders say which variable has
-- the bits after (Sep.wrote).
module Anamorph.Flow.Sep.Assign where

open import Haskell.Prelude using (Bool; True; False; not; _==_; String)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _^_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Held
open import Anamorph.Flow.Sep.Read using (module Reads)
open import Anamorph.Flow.Sep.Step using (module Merges; ne-F; in-mapH)
open import Anamorph.Flow.Sem
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; T≢F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Bits using (bitAt)

module Assigns (sc : SepCfg) (F : Floats) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F SW
  open Reads sc F SW using (WOK; w-part; w-whole)
  open Merges sc F SW using (part-of; not-mine)
  module RO = Run cfgO F RFo Wo
  module RF = Run cfgF F RFf Wf

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) (r : Reg) (x : ℕ) (lt : x < 2 ^ bits (regW r)) (wk : WOK r) where

    σ′ : St
    σ′ = RO.setReg r x σ

    τ′ : St
    τ′ = RF.setReg r x τ

    okO′ : OkO (regs σ′)
    okO′ = RegFile.write-ok RFo r x (regs σ) (r-okO R)

    okF′ : OkF (regs τ′)
    okF′ = RegFile.write-ok RFf r x (regs τ) (r-okF R)

    fr : ∀ n → ¬ (n ≡ regName r) → regs τ′ n ≡ regs τ n
    fr n ne = f-frame r x (regs τ) n ne

    rdO : mod2 (bits (regW r)) (regs σ′ (regName r)) ≡ x
    rdO = RegFile.write-read RFo r x (regs σ) (r-okO R) lt

    rdF : mod2 (bits (regW r)) (regs τ′ (regName r)) ≡ x
    rdF = RegFile.write-read RFf r x (regs τ) (r-okF R) lt

    -- -------------------------------------------------------------------
    -- A whole written: its parts held by it

    module AW {u : View} (e : lookupWhole VS (regName r) ≡ HM.Just u) where

      iu : u ∈V VS
      iu = proj₁ (lookupWhole-in VS (regName r) e)

      nm : wn u ≡ regName r
      nm = proj₂ (lookupWhole-in VS (regName r) e)

      ww : regW r ≡ regW (vWhole u)
      ww = w-whole wk e

      hW : Held
      hW = setAll InWhole (partNames u) h

      rdO-u : mod2 (WW u) (regs σ′ (wn u)) ≡ x
      rdO-u = trans (cong₂ (λ w n → mod2 (bits w) (regs σ′ n)) (sym ww) nm) rdO

      rdF-u : mod2 (WW u) (regs τ′ (wn u)) ≡ x
      rdF-u = trans (cong₂ (λ w n → mod2 (bits w) (regs τ′ n)) (sym ww) nm) rdF

      oframe : ∀ n → ¬ (n ≡ wn u) → (∀ {o p} → In (+ o HT., p) (vParts u) → ¬ (n ≡ regName p)) → regs σ′ n ≡ regs σ n
      oframe n a b = o-wframe r iu (sym nm) x (regs σ) n a b

      ne-r : ∀ {n} → ¬ (n ≡ wn u) → ¬ (n ≡ regName r)
      ne-r a q = a (trans q (sym nm))

      -- A part held otherwise than by this whole is not one of its parts.
      not-in : ∀ {p} → ¬ (isWhole (heldAt hW (regName p)) ≡ True) → ∀ {o′ p′} → In (+ o′ HT., p′) (vParts u) → ¬ (regName p ≡ regName p′)
      not-in {p} a {o′} {p′} t q =
        a (cong isWhole (set-in InWhole (partNames u) h (regName p)
                          (subst (λ z → In z (partNames u)) (sym q) (in-mapH (λ op → regName (HT.snd op)) (vParts u) t))))

      not-W : ∀ {p} → isWhole (heldAt hW (regName p)) ≡ False → ¬ (isWhole (heldAt hW (regName p)) ≡ True)
      not-W nw q = magic (T≢F q nw)

      held-same-by : ∀ {p} → (∀ {o′ p′} → In (+ o′ HT., p′) (vParts u) → ¬ (regName p ≡ regName p′))
                   → (heldAt hW (regName p) ≡ InWhole × In (regName p) (partNames u)) ⊎ heldAt hW (regName p) ≡ heldAt h (regName p)
                   → heldAt hW (regName p) ≡ heldAt h (regName p)
      held-same-by ni (inj₁ q) = ⊥-elim (ni (proj₁ (proj₂ (proj₂ (part-of iu (proj₂ q))))) (sym (proj₂ (proj₂ (proj₂ (part-of iu (proj₂ q)))))))
      held-same-by ni (inj₂ q) = q

      held-same : ∀ {p} → (∀ {o′ p′} → In (+ o′ HT., p′) (vParts u) → ¬ (regName p ≡ regName p′)) → heldAt hW (regName p) ≡ heldAt h (regName p)
      held-same {p} ni = held-same-by {p} ni (set-or InWhole (partNames u) h (regName p))

      -- Of another view, not of this one.
      other-view : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → ¬ (wn u′ ≡ wn u)
                 → ∀ {o′ p′} → In (+ o′ HT., p′) (vParts u) → ¬ (regName p ≡ regName p′)
      other-view iu′ t ne t′ q = ne (cong wn (proj₁ (part-uniq iu′ iu t t′ q)))

      nwu-of : ∀ n → lookupWhole VS n ≡ HM.Nothing → ¬ (n ≡ wn u)
      nwu-of n nw q = magic (lookupWhole-some VS iu (subst (λ z → lookupWhole VS z ≡ HM.Nothing) q nw))

      w-oth : ∀ n → lookupWhole VS n ≡ HM.Nothing → lookupPart VS n ≡ HM.Nothing → regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ′ n
      w-oth n nw np eq =
        trans (oframe n (nwu-of n nw) (λ t q → magic (lookupPart-some VS iu t (subst (λ z → lookupPart VS z ≡ HM.Nothing) q np))))
              (trans eq (sym (fr n (ne-r (nwu-of n nw)))))
