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
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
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
open import Anamorph.Prim.Names using (insertNM)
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

module Assigns (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Reads sc F (SepWorld.model SW) using (WOK; w-part; w-whole)
  open Merges sc F SW using (part-of; not-mine)
  module RO = Run cfgO F RFo Wo
  module RF = Run cfgF F RFf Wf

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) (r : Reg) (x : ℕ) (lt : x < 2 ^ bits (regW r)) (wk : WOK r) (fo : RegFile.Fits RFo r) where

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
    rdO = RegFile.write-read RFo r x (regs σ) (r-okO R) fo lt

    rdF : mod2 (bits (regW r)) (regs τ′ (regName r)) ≡ x
    rdF = RegFile.write-read RFf r x (regs τ) (r-okF R) (f-fit r fo) lt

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

      w-prt : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → isWhole (heldAt hW (regName p)) ≡ False
             → mod2 (bits (regW p)) (regs τ′ (regName p)) ≡ mod2 (bits (regW p)) (regs σ′ (regName p))
      w-prt {u′} {o} {p} iu′ t nw =
        trans (cong (mod2 (bits (regW p))) (fr (regName p) (λ q → part-whole iu′ iu t (trans q (sym nm)))))
          (trans (r-part R iu′ t (trans (cong isWhole (sym (held-same {p} (not-in {p} (not-W {p} nw))))) nw))
                 (cong (mod2 (bits (regW p))) (sym (oframe (regName p) (part-whole iu′ iu t) (not-in {p} (not-W {p} nw))))))

      w-whole-same : ∀ {u′ o p} → u′ ≡ u → u′ ∈V VS → In (+ o HT., p) (vParts u′)
                   → slice o (bits (regW p)) (mod2 (WW u′) (regs τ′ (wn u′))) ≡ mod2 (bits (regW p)) (regs σ′ (regName p))
      w-whole-same {o = o} {p = p} refl iu′ t =
        trans (cong (slice o (bits (regW p))) rdF-u)
              (sym (trans (view-read (regs σ′) iu t okO′) (cong (slice o (bits (regW p))) rdO-u)))

      w-np : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → ¬ (wn u′ ≡ wn u) → isPart (heldAt hW (regName p)) ≡ False
           → isPart (heldAt h (regName p)) ≡ False
      w-np {p = p} iu′ t ne np = trans (cong isPart (sym (held-same {p} (other-view iu′ t ne)))) np

      w-whole-by : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → isPart (heldAt hW (regName p)) ≡ False → (b : Bool) → (wn u′ == wn u) ≡ b
                 → slice o (bits (regW p)) (mod2 (WW u′) (regs τ′ (wn u′))) ≡ mod2 (bits (regW p)) (regs σ′ (regName p))
      w-whole-by iu′ t np True  b = w-whole-same (whole-uniq iu′ iu (eqS _ _ b)) iu′ t
      w-whole-by {u′} {o} {p} iu′ t np False b =
        trans (cong (λ z → slice o (bits (regW p)) (mod2 (WW u′) z)) (fr (wn u′) (ne-r (ne-F (wn u′) (wn u) b))))
          (trans (r-whole R iu′ t (w-np iu′ t (ne-F (wn u′) (wn u) b) np))
                 (cong (mod2 (bits (regW p))) (sym (oframe (regName p) (part-whole iu′ iu t) (other-view iu′ t (ne-F (wn u′) (wn u) b))))))

      w-rest-same : ∀ {u′} → u′ ≡ u → ∀ i → bitAt (mod2 (WW u′) (regs τ′ (wn u′))) i ≡ bitAt (mod2 (WW u′) (regs σ′ (wn u′))) i
      w-rest-same refl i = cong (λ z → bitAt z i) (trans rdF-u (sym rdO-u))

      w-rest-by : ∀ {u′} → u′ ∈V VS → ∀ i → i < WW u′ → Outside (vParts u′) i → (b : Bool) → (wn u′ == wn u) ≡ b
                → bitAt (mod2 (WW u′) (regs τ′ (wn u′))) i ≡ bitAt (mod2 (WW u′) (regs σ′ (wn u′))) i
      w-rest-by iu′ i lt′ f True  b = w-rest-same (whole-uniq iu′ iu (eqS _ _ b)) i
      w-rest-by {u′} iu′ i lt′ f False b =
        trans (cong (λ z → bitAt (mod2 (WW u′) z) i) (fr (wn u′) (ne-r (ne-F (wn u′) (wn u) b))))
          (trans (r-rest R iu′ i lt′ f)
                 (cong (λ z → bitAt (mod2 (WW u′) z) i) (sym (oframe (wn u′) (ne-F (wn u′) (wn u) b) (λ t q → part-whole iu iu′ t (sym q))))))

      rel : SRel hW σ′ τ′
      rel = record
        { r-mem   = r-mem R
        ; r-oth   = λ n nw np → w-oth n nw np (r-oth R n nw np)
        ; r-part  = w-prt
        ; r-whole = λ {u′} iu′ t np → w-whole-by iu′ t np (wn u′ == wn u) refl
        ; r-rest  = λ {u′} iu′ i lt′ f → w-rest-by iu′ i lt′ f (wn u′ == wn u) refl
        ; r-okO   = okO′
        ; r-okF   = okF′ }

    -- -------------------------------------------------------------------
    -- A part written: held by itself

    module AP {u : View} {o0 : ℕ} {p0 : Reg} (e0 : lookupWhole VS (regName r) ≡ HM.Nothing) (iu : u ∈V VS)
              (t0 : In (+ o0 HT., p0) (vParts u)) (nm0 : regName p0 ≡ regName r) (wp : regW r ≡ regW p0) where

      hP : Held
      hP = insertNM (regName r) InPart h

      rdO-p : mod2 (bits (regW p0)) (regs σ′ (regName p0)) ≡ x
      rdO-p = trans (cong₂ (λ w n → mod2 (bits w) (regs σ′ n)) (sym wp) nm0) rdO

      rdF-p : mod2 (bits (regW p0)) (regs τ′ (regName p0)) ≡ x
      rdF-p = trans (cong₂ (λ w n → mod2 (bits w) (regs τ′ n)) (sym wp) nm0) rdF

      oframe : ∀ n → ¬ (n ≡ regName p0) → ¬ (n ≡ wn u) → regs σ′ n ≡ regs σ n
      oframe n a b = o-pframe r iu t0 (sym nm0) x (regs σ) n a b

      ne-p : ∀ {n} → ¬ (n ≡ regName r) → ¬ (n ≡ regName p0)
      ne-p a q = a (trans q nm0)

      wn-r : ∀ {u′} → u′ ∈V VS → ¬ (wn u′ ≡ regName r)
      wn-r iu′ q = part-whole iu iu′ t0 (trans nm0 (sym q))

      nr-of : ∀ n → lookupPart VS n ≡ HM.Nothing → ¬ (n ≡ regName r)
      nr-of n np q = magic (lookupPart-some VS iu t0 (subst (λ z → lookupPart VS z ≡ HM.Nothing) (trans q (sym nm0)) np))

      p-oth : ∀ n → lookupWhole VS n ≡ HM.Nothing → lookupPart VS n ≡ HM.Nothing → regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ′ n
      p-oth n nw np eq =
        trans (oframe n (ne-p (nr-of n np)) (λ q → magic (lookupWhole-some VS iu (subst (λ z → lookupWhole VS z ≡ HM.Nothing) q nw))))
              (trans eq (sym (fr n (nr-of n np))))

      p-prt-same : ∀ {p} → p ≡ p0 → mod2 (bits (regW p)) (regs τ′ (regName p)) ≡ mod2 (bits (regW p)) (regs σ′ (regName p))
      p-prt-same refl = trans rdF-p (sym rdO-p)

      p-prt-by : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → isWhole (heldAt hP (regName p)) ≡ False
               → (b : Bool) → (regName p == regName r) ≡ b
               → mod2 (bits (regW p)) (regs τ′ (regName p)) ≡ mod2 (bits (regW p)) (regs σ′ (regName p))
      p-prt-by iu′ t nw True  b = p-prt-same (proj₂ (proj₂ (part-uniq iu′ iu t t0 (trans (eqS _ _ b) (sym nm0)))))
      p-prt-by {u′} {o} {p} iu′ t nw False b =
        trans (cong (mod2 (bits (regW p))) (fr (regName p) (ne-F _ _ b)))
          (trans (r-part R iu′ t (trans (cong isWhole (sym (held-ins-other (regName p) (regName r) InPart h b))) nw))
                 (cong (mod2 (bits (regW p))) (sym (oframe (regName p) (ne-p (ne-F _ _ b)) (part-whole iu′ iu t)))))

      p-whl-by : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → isPart (heldAt hP (regName p)) ≡ False
               → (b : Bool) → (regName p == regName r) ≡ b
               → slice o (bits (regW p)) (mod2 (WW u′) (regs τ′ (wn u′))) ≡ mod2 (bits (regW p)) (regs σ′ (regName p))
      p-whl-by {p = p} iu′ t np True  b =
        magic (T≢F (cong isPart (trans (cong (heldAt hP) (eqS _ _ b)) (held-ins-same (regName r) InPart h))) np)
      p-whl-by {u′} {o} {p} iu′ t np False b =
        trans (cong (λ z → slice o (bits (regW p)) (mod2 (WW u′) z)) (fr (wn u′) (wn-r iu′)))
          (trans (r-whole R iu′ t (trans (cong isPart (sym (held-ins-other (regName p) (regName r) InPart h b))) np))
                 (cong (mod2 (bits (regW p))) (sym (oframe (regName p) (ne-p (ne-F _ _ b)) (part-whole iu′ iu t)))))

      p-rst-same : ∀ {u′} → u′ ≡ u → u′ ∈V VS → ∀ i → i < WW u′ → Outside (vParts u′) i
                 → bitAt (mod2 (WW u′) (regs τ′ (wn u′))) i ≡ bitAt (mod2 (WW u′) (regs σ′ (wn u′))) i
      p-rst-same refl iu′ i lt′ f =
        trans (cong (λ z → bitAt (mod2 (WW u) z) i) (fr (wn u) (wn-r iu)))
          (trans (r-rest R iu i lt′ f) (sym (part-set r iu t0 (sym nm0) x (regs σ) (r-okO R) i (f t0))))

      p-rst-by : ∀ {u′} → u′ ∈V VS → ∀ i → i < WW u′ → Outside (vParts u′) i → (b : Bool) → (wn u′ == wn u) ≡ b
               → bitAt (mod2 (WW u′) (regs τ′ (wn u′))) i ≡ bitAt (mod2 (WW u′) (regs σ′ (wn u′))) i
      p-rst-by iu′ i lt′ f True  b = p-rst-same (whole-uniq iu′ iu (eqS _ _ b)) iu′ i lt′ f
      p-rst-by {u′} iu′ i lt′ f False b =
        trans (cong (λ z → bitAt (mod2 (WW u′) z) i) (fr (wn u′) (wn-r iu′)))
          (trans (r-rest R iu′ i lt′ f)
                 (cong (λ z → bitAt (mod2 (WW u′) z) i) (sym (oframe (wn u′) (λ q → part-whole iu iu′ t0 (sym q)) (ne-F _ _ b)))))

      rel : SRel hP σ′ τ′
      rel = record
        { r-mem   = r-mem R
        ; r-oth   = λ n nw np → p-oth n nw np (r-oth R n nw np)
        ; r-part  = λ {u′} {o} {p} iu′ t nw → p-prt-by iu′ t nw (regName p == regName r) refl
        ; r-whole = λ {u′} {o} {p} iu′ t np → p-whl-by iu′ t np (regName p == regName r) refl
        ; r-rest  = λ {u′} iu′ i lt′ f → p-rst-by iu′ i lt′ f (wn u′ == wn u) refl
        ; r-okO   = okO′
        ; r-okF   = okF′ }

    -- -------------------------------------------------------------------
    -- A register no view names

    module AO (e0 : lookupWhole VS (regName r) ≡ HM.Nothing) (e1 : lookupPart VS (regName r) ≡ HM.Nothing) where

      oframe : ∀ n → ¬ (n ≡ regName r) → regs σ′ n ≡ regs σ n
      oframe n a = o-oframe r e0 e1 x (regs σ) n a

      o-oth-same : ∀ n → n ≡ regName r → regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ′ n
      o-oth-same .(regName r) refl eq = trans (own-write r e0 e1 x (regs σ)) (RegFile.local RFf r x (regs σ) (regs τ) (regName r) eq)

      o-oth-by : ∀ n → regs σ n ≡ regs τ n → (b : Bool) → (n == regName r) ≡ b → regs σ′ n ≡ regs τ′ n
      o-oth-by n eq True  b = o-oth-same n (eqS _ _ b) eq
      o-oth-by n eq False b = trans (oframe n (ne-F _ _ b)) (trans eq (sym (fr n (ne-F _ _ b))))

      nr-part : ∀ {u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → ¬ (regName p ≡ regName r)
      nr-part iu′ t q = magic (lookupPart-some VS iu′ t (subst (λ z → lookupPart VS z ≡ HM.Nothing) (sym q) e1))

      nr-whole : ∀ {u′} → u′ ∈V VS → ¬ (wn u′ ≡ regName r)
      nr-whole iu′ q = magic (lookupWhole-some VS iu′ (subst (λ z → lookupWhole VS z ≡ HM.Nothing) (sym q) e0))

      rel : SRel h σ′ τ′
      rel = record
        { r-mem   = r-mem R
        ; r-oth   = λ n nw np → o-oth-by n (r-oth R n nw np) (n == regName r) refl
        ; r-part  = λ {u′} {o} {p} iu′ t nw →
            trans (cong (mod2 (bits (regW p))) (fr (regName p) (nr-part iu′ t)))
              (trans (r-part R iu′ t nw) (cong (mod2 (bits (regW p))) (sym (oframe (regName p) (nr-part iu′ t)))))
        ; r-whole = λ {u′} {o} {p} iu′ t np →
            trans (cong (λ z → slice o (bits (regW p)) (mod2 (WW u′) z)) (fr (wn u′) (nr-whole iu′)))
              (trans (r-whole R iu′ t np) (cong (mod2 (bits (regW p))) (sym (oframe (regName p) (nr-part iu′ t)))))
        ; r-rest  = λ {u′} iu′ i lt′ f →
            trans (cong (λ z → bitAt (mod2 (WW u′) z) i) (fr (wn u′) (nr-whole iu′)))
              (trans (r-rest R iu′ i lt′ f) (cong (λ z → bitAt (mod2 (WW u′) z) i) (sym (oframe (wn u′) (nr-whole iu′)))))
        ; r-okO   = okO′
        ; r-okF   = okF′ }

    -- -------------------------------------------------------------------
    -- Which of the three

    p-nat : ∀ {u x0 p0} → lookupWhole VS (regName r) ≡ HM.Nothing → lookupPart VS (regName r) ≡ HM.Just (u HT., (x0 HT., p0))
          → u ∈V VS × In (x0 HT., p0) (vParts u) × regName p0 ≡ regName r → ∃[ o0 ] (x0 ≡ + o0)
          → SRel (insertNM (regName r) InPart h) σ′ τ′
    p-nat ew ep (iu , t0 , nm0) (o0 , refl) = AP.rel ew iu t0 nm0 (w-part wk ep)

    asg-by : ∀ mw → lookupWhole VS (regName r) ≡ mw → ∀ mp → lookupPart VS (regName r) ≡ mp → SRel (wroteBy mw mp (regName r) h) σ′ τ′
    asg-by (HM.Just u) ew mp ep = AW.rel ew
    asg-by HM.Nothing  ew (HM.Just (u HT., (x0 HT., p0))) ep =
      p-nat ew ep (lookupPart-in VS (regName r) ep) (off-nat sc (proj₁ (lookupPart-in VS (regName r) ep)) (proj₁ (proj₂ (lookupPart-in VS (regName r) ep))))
    asg-by HM.Nothing  ew HM.Nothing ep = AO.rel ew ep

    -- A write keeps the relation, with the holders Sep.wrote gives.
    asg-rel : SRel (wrote VS h (regName r)) σ′ τ′
    asg-rel = asg-by _ refl _ refl
