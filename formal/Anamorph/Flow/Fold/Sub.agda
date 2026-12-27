-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Fold, which agda2hs compiles.)
--
-- The use, folded (plan 0.16, section 3): where r holds in the first state
-- what e has in the second, and every other register the use reads is the
-- same in both, the expression with e for r, simplified and the reads of e
-- first, has in the second state the value it had in the first.
module Anamorph.Flow.Fold.Sub where

open import Haskell.Prelude using (Bool; True; False; _&&_; _==_; _≡_; refl; String; ⊥)
import Haskell.Prim.Maybe as HM
open import Haskell.Data.Maybe using (fromMaybe)

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; simplifyT-t)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value as V
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; floats-closed)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl; fa)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Prop using (substWith; regsOf; hasMem)
open import Anamorph.Flow.Prop.Subst using (_∈R_; here; there; val; subst-t; module Values)
open import Anamorph.Flow.Fold
open import Anamorph.Flow.Fold.Value using (module FirstV; firstRead-w; firstRead-t)
open import Anamorph.Prim.Names.Laws using (&&-T; &&-I; if-T; if-F; eqS; eqS-refl; T≢F) renaming (bool to boolV)

eqW-refl : ∀ w → eqW w w ≡ True
eqW-refl W1  = refl
eqW-refl W8  = refl
eqW-refl W16 = refl
eqW-refl W32 = refl
eqW-refl W64 = refl

-- What substReg gives a register.
fsub : Reg → Expr → Reg → HM.Maybe Expr
fsub r e x = Haskell.Prelude.if_then_else_ (regName x == regName r && eqW (regW x) (regW r)) (HM.Just e) HM.Nothing

hit-T : ∀ r q → (regName q ≡ regName r → regW q ≡ regW r) → regName q ≡ regName r
      → (regName q == regName r && eqW (regW q) (regW r)) ≡ True
hit-T r q wk n =
  &&-I (subst (λ z → (z == regName r) ≡ True) (sym n) (eqS-refl (regName r)))
       (subst (λ z → eqW z (regW r) ≡ True) (sym (wk n)) (eqW-refl (regW r)))

-- A register r is given e for, or one it is not, which is not r.
data At (r : Reg) (e : Expr) (q : Reg) : Set where
  atHit  : fsub r e q ≡ HM.Just e → regName q ≡ regName r → regW q ≡ regW r → At r e q
  atMiss : fsub r e q ≡ HM.Nothing → (regName q ≡ regName r → ⊥) → At r e q

at′ : ∀ r e q → (regName q ≡ regName r → regW q ≡ regW r) → (c : Bool)
    → (regName q == regName r && eqW (regW q) (regW r)) ≡ c → c ≡ True ⊎ c ≡ False → At r e q
at′ r e q wk c h (inj₁ t) =
  atHit (if-T (trans h t)) (eqS (regName q) (regName r) (HT.fst (&&-T (trans h t))))
        (eqW-sound (regW q) (regW r) (HT.snd (&&-T (trans h t))))
at′ r e q wk c h (inj₂ f) = atMiss (if-F (trans h f)) (λ n → T≢F (hit-T r q wk n) (trans h f))

atOf : ∀ r e q → (regName q ≡ regName r → regW q ≡ regW r) → At r e q
atOf r e q wk = at′ r e q wk _ refl (boolV _)

val-hit : ∀ r e q → fsub r e q ≡ HM.Just e → val (fsub r e) q ≡ e
val-hit r e q h = cong (fromMaybe (RegE q)) h

val-miss : ∀ r e q → fsub r e q ≡ HM.Nothing → val (fsub r e) q ≡ RegE q
val-miss r e q h = cong (fromMaybe (RegE q)) h

hw-at : ∀ r e q → e ∶ regW r → At r e q → widthOf (val (fsub r e) q) ≡ regW q
hw-at r e q te (atHit h nq wq) = trans (cong widthOf (val-hit r e q h)) (trans (widthOf-sound te) (sym wq))
hw-at r e q te (atMiss h ne)   = cong widthOf (val-miss r e q h)

ty-at : ∀ r e q → e ∶ regW r → At r e q → val (fsub r e) q ∶ regW q
ty-at r e q te (atHit h nq wq) = subst (λ z → z ∶ regW q) (sym (val-hit r e q h)) (subst (e ∶_) (sym wq) te)
ty-at r e q te (atMiss h ne)   = subst (λ z → z ∶ regW q) (sym (val-miss r e q h)) tReg

module Sub (fc : FoldCfg) {cp : ℕ} (F : Floats cp) (FO : FloatsOK (fcLive fc) F) where
  E : St → Expr → Maybe ℕ
  E σ x = Meaning.eval (mach F σ) x

  CA : ∀ σ → ClosedAgree (mach F σ) (lcMachine (fcLive fc))
  CA σ = floats-closed (mach F σ) (lcMachine (fcLive fc)) (fa FO σ)

  hv-at : ∀ (σ τ : St) r e q v → E τ e ≡ just v → mod2 (bits (regW r)) (regs σ (regName r)) ≡ v
        → ((regName q ≡ regName r → ⊥) → regs σ (regName q) ≡ regs τ (regName q))
        → At r e q → E τ (val (fsub r e) q) ≡ E σ (RegE q)
  hv-at σ τ r e q v hev hr ag (atHit h nq wq) =
    trans (cong (E τ) (val-hit r e q h)) (trans hev (cong just (sym (trans (cong₂ (λ u n → mod2 (bits u) (regs σ n)) wq nq) hr))))
  hv-at σ τ r e q v hev hr ag (atMiss h ne) =
    trans (cong (E τ) (val-miss r e q h)) (cong (λ z → just (mod2 (bits (regW q)) z)) (sym (ag ne)))

  mem-case : ∀ τ r e x y → E τ (simplifyT (lcMachine (fcLive fc)) (substReg r e x)) ≡ just y
           → hasMem e ≡ True ⊎ hasMem e ≡ False → E τ (subF fc r e x) ≡ just y
  mem-case τ r e x y h (inj₁ t) =
    trans (cong (E τ) (if-T t))
          (trans (FirstV.firstRead-v (mach F τ) e (simplifyT (lcMachine (fcLive fc)) (substReg r e x))) h)
  mem-case τ r e x y h (inj₂ f) = trans (cong (E τ) (if-F f)) h

  sub-v : ∀ {σ τ : St} (r : Reg) (e x : Expr) {w v y}
        → e ∶ regW r → x ∶ w → E τ e ≡ just v
        → mod2 (bits (regW r)) (regs σ (regName r)) ≡ v
        → (∀ q → q ∈R regsOf x → regName q ≡ regName r → regW q ≡ regW r)
        → (∀ q → q ∈R regsOf x → (regName q ≡ regName r → ⊥) → regs σ (regName q) ≡ regs τ (regName q))
        → SameMem σ τ
        → E σ x ≡ just y → E τ (subF fc r e x) ≡ just y
  sub-v {σ} {τ} r e x {w} {v} {y} te tx hev hr wk ag hm h =
    mem-case τ r e x y
      (run (V.simplifyT-ok (mach F τ) (fl FO τ) (lcMachine (fcLive fc)) (CA τ) (substWith (fsub r e) x)
                (subst-t (fsub r e) x tx (λ q t → ty-at r e q te (atOf r e q (wk q t)))))
           (trans (Values.eval-subst (fsub r e) F σ τ hm x
                     (λ q t → hw-at r e q te (atOf r e q (wk q t)))
                     (λ q t → hv-at σ τ r e q v hev hr (ag q t) (atOf r e q (wk q t))))
                  h))
      (boolV (hasMem e))

  -- And its width.
  sub-ts : ∀ (σ : St) (r : Reg) (e x : Expr) {w}
         → e ∶ regW r → x ∶ w
         → (∀ q → q ∈R regsOf x → regName q ≡ regName r → regW q ≡ regW r)
         → simplifyT (lcMachine (fcLive fc)) (substReg r e x) ∶ w
  sub-ts σ r e x te tx wk =
    simplifyT-t (mach F σ) (lcMachine (fcLive fc)) (CA σ) (substWith (fsub r e) x)
      (subst-t (fsub r e) x tx (λ q t → ty-at r e q te (atOf r e q (wk q t))))

  mem-w : ∀ (r : Reg) (e x : Expr) {w} → simplifyT (lcMachine (fcLive fc)) (substReg r e x) ∶ w → x ∶ w
        → hasMem e ≡ True ⊎ hasMem e ≡ False → widthOf (subF fc r e x) ≡ widthOf x
  mem-w r e x ts tx (inj₁ t) =
    trans (cong widthOf (if-T t)) (trans (firstRead-w e (simplifyT (lcMachine (fcLive fc)) (substReg r e x))) (trans (widthOf-sound ts) (sym (widthOf-sound tx))))
  mem-w r e x ts tx (inj₂ f) = trans (cong widthOf (if-F f)) (trans (widthOf-sound ts) (sym (widthOf-sound tx)))

  sub-w : ∀ (σ : St) (r : Reg) (e x : Expr) {w}
        → e ∶ regW r → x ∶ w
        → (∀ q → q ∈R regsOf x → regName q ≡ regName r → regW q ≡ regW r)
        → widthOf (subF fc r e x) ≡ widthOf x
  sub-w σ r e x te tx wk = mem-w r e x (sub-ts σ r e x te tx wk) tx (boolV (hasMem e))

  -- And its type.
  mem-t : ∀ (r : Reg) (e x : Expr) {w} → simplifyT (lcMachine (fcLive fc)) (substReg r e x) ∶ w
        → hasMem e ≡ True ⊎ hasMem e ≡ False → subF fc r e x ∶ w
  mem-t r e x ts (inj₁ t) = subst (λ y → y ∶ _) (sym (if-T t)) (firstRead-t e (simplifyT (lcMachine (fcLive fc)) (substReg r e x)) ts)
  mem-t r e x ts (inj₂ f) = subst (λ y → y ∶ _) (sym (if-F f)) ts

  sub-t : ∀ (σ : St) (r : Reg) (e x : Expr) {w}
        → e ∶ regW r → x ∶ w
        → (∀ q → q ∈R regsOf x → regName q ≡ regName r → regW q ≡ regW r)
        → subF fc r e x ∶ w
  sub-t σ r e x te tx wk = mem-t r e x (sub-ts σ r e x te tx wk) (boolV (hasMem e))
