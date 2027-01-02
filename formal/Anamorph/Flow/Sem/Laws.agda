-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Facts of Flow.Sem's runs: what a call gives from register files that are
-- alike, runs one after another, and a store on memories that agree.
module Anamorph.Flow.Sem.Laws where

open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; _++_; upTo; foldr)
open import Haskell.Prim.List using (map)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _≡ᵇ_)
open import Data.Nat.DivMod using (_/_; _%_)
open import Data.Nat.Properties using (m^n≢0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst; sym)
import Haskell.Prim.Maybe as HMb

open import Anamorph.Flow.Sem
open import Anamorph.Flow.Target using (lcSigs; LiveCfg; params)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Word using (mod2)

-- What a call gives is the same from two register files alike on each
-- parameter the annotation does not give.
pv-at : ∀ (ρ ρ′ : Name → ℤ) (p : Reg) (m : HMb.Maybe ℕ)
      → (m ≡ HMb.Nothing → mod2 (bits (regW p)) (ρ (regName p)) ≡ mod2 (bits (regW p)) (ρ′ (regName p)))
      → HMb.maybe (mod2 (bits (regW p)) (ρ (regName p))) (λ v → v) m ≡ HMb.maybe (mod2 (bits (regW p)) (ρ′ (regName p))) (λ v → v) m
pv-at ρ ρ′ p HMb.Nothing  h = h refl
pv-at ρ ρ′ p (HMb.Just v) h = refl

-- Alike at a parameter: its register's values, at its width.
ParamAt : (Name → ℤ) → (Name → ℤ) → Reg → Set
ParamAt ρ ρ′ p = mod2 (bits (regW p)) (ρ (regName p)) ≡ mod2 (bits (regW p)) (ρ′ (regName p))

pvs-at : ∀ (ρ ρ′ : Name → ℤ) gs vs (ps : List Reg) → (∀ p → In p ps → valOf p gs vs ≡ HMb.Nothing → ParamAt ρ ρ′ p)
       → map (paramVal ρ gs vs) ps ≡ map (paramVal ρ′ gs vs) ps
pvs-at ρ ρ′ gs vs []       h = refl
pvs-at ρ ρ′ gs vs (p ∷ ps) h =
  cong₂ _∷_ (pv-at ρ ρ′ p (valOf p gs vs) (h p in-here)) (pvs-at ρ ρ′ gs vs ps (λ q i → h q (in-there i)))

callVals-cong : ∀ sig (ρ ρ′ : Name → ℤ) gs vs → (∀ ps → sig ≡ HMb.Just ps → ∀ p → In p (params ps) → valOf p gs vs ≡ HMb.Nothing → ParamAt ρ ρ′ p)
              → callVals sig ρ gs vs ≡ callVals sig ρ′ gs vs
callVals-cong HMb.Nothing   ρ ρ′ gs vs h = refl
callVals-cong (HMb.Just ps) ρ ρ′ gs vs h = cong (_++ slotVals gs vs) (pvs-at ρ ρ′ gs vs (params ps) (h ps refl))

-- From register files the same at every name, a call gives the same.
callGv-same : ∀ cfg (ρ ρ′ : Name → ℤ) tv args avs → (∀ n → ρ n ≡ ρ′ n) → callGv cfg ρ tv args avs ≡ callGv cfg ρ′ tv args avs
callGv-same cfg ρ ρ′ tv args avs h = callVals-cong (sigAt (lcSigs cfg) tv) ρ ρ′ (map argReg args) avs (λ _ _ p _ _ → cong (mod2 (bits (regW p))) (h (regName p)))

in-appˡ : ∀ {A : Set} (x : A) (xs ys : List A) → In x xs → In x (xs ++ ys)
in-appˡ x (y ∷ xs) ys in-here     = in-here
in-appˡ x (y ∷ xs) ys (in-there i) = in-there (in-appˡ x xs ys i)

-- Each register a call gives (of a target value its target can have) P
-- holds of.
CallP : (Name → Set) → LiveCfg → Expr → List Arg → Set
CallP P cfg t args = ∀ tv avs → TgtVal t tv → ∀ r → In r (callGs cfg tv args avs) → P (regName r)

-- From register files the same where P holds, such a call gives the same.
callGv-P : ∀ (P : Name → Set) cfg t args tv avs (ρ ρ′ : Name → ℤ) → CallP P cfg t args → TgtVal t tv
         → (∀ n → P n → ρ n ≡ ρ′ n) → callGv cfg ρ tv args avs ≡ callGv cfg ρ′ tv args avs
callGv-P P cfg t args tv avs ρ ρ′ cp tg h =
  callVals-cong (sigAt (lcSigs cfg) tv) ρ ρ′ (map argReg args) avs
    (λ ps e p i _ → cong (mod2 (bits (regW p))) (h (regName p) (cp tv avs tg p (subst (λ s → In p (callRegs s (map argReg args) avs)) (sym e)
                                                     (in-appˡ p (params ps) (slotRegs (map argReg args) avs) i)))))

-- Runs one after another, in any world.
module RunL (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) where
  open import Relation.Binary.PropositionalEquality using (subst; sym)
  open import Data.List.Properties using (++-assoc)

  exec-++ : ∀ {W σ σ′ σ″ a b e e′} → Run.Exec cfg F RF W σ a σ′ e → Run.Exec cfg F RF W σ′ b σ″ e′
          → Run.Exec cfg F RF W σ (a ++ b) σ″ (e ++ e′)
  exec-++ (RunCore.xNil) y = y
  exec-++ {W} {σ″ = σ″} {e′ = e′} (RunCore.xCons {s = s} {ss = ss} {e = e₁} {e′ = e₂} x xs) y =
    subst (Run.Exec cfg F RF W _ (s ∷ (ss ++ _)) σ″) (sym (++-assoc e₁ e₂ e′)) (RunCore.xCons x (exec-++ xs y))

  -- A run cut inside statements is one cut inside more after them, and
  -- after a run.
  cut-++ʳ : ∀ {W σ a b e} → Run.ExecCut cfg F RF W σ a e → Run.ExecCut cfg F RF W σ (a ++ b) e
  cut-++ʳ (RunCore.cHere k) = RunCore.cHere k
  cut-++ʳ (RunCore.cThere x xs) = RunCore.cThere x (cut-++ʳ xs)

  exec-cut-++ : ∀ {W σ σ′ a b e e′} → Run.Exec cfg F RF W σ a σ′ e → Run.ExecCut cfg F RF W σ′ b e′
              → Run.ExecCut cfg F RF W σ (a ++ b) (e ++ e′)
  exec-cut-++ (RunCore.xNil) y = y
  exec-cut-++ {W} {e′ = e′} (RunCore.xCons {s = s} {ss = ss} {e = e₁} {e′ = e₂} x xs) y =
    subst (Run.ExecCut cfg F RF W _ (s ∷ (ss ++ _))) (sym (++-assoc e₁ e₂ e′)) (RunCore.cThere x (exec-cut-++ xs y))

-- A store on memories that agree gives memories that agree.
putByte-cong : ∀ cp a v i (m₁ m₂ : ℕ → ℤ) x → m₁ x ≡ m₂ x → putByte cp a v i m₁ x ≡ putByte cp a v i m₂ x
putByte-cong cp a v i m₁ m₂ x h =
  cong (λ z → if x ≡ᵇ mod2 64 (+ a ℤ.+ + i) then + ((((v / 2 ^ (suc cp ℕ.* i)) ⦃ m^n≢0 2 (suc cp ℕ.* i) ⦄) % 2 ^ suc cp) ⦃ m^n≢0 2 (suc cp) ⦄) else z) h

puts-same : ∀ cp a v (μ₁ μ₂ : ℕ → ℤ) → (∀ x → μ₁ x ≡ μ₂ x) → ∀ is x → foldr (putByte cp a v) μ₁ is x ≡ foldr (putByte cp a v) μ₂ is x
puts-same cp a v μ₁ μ₂ h []       x = h x
puts-same cp a v μ₁ μ₂ h (i ∷ is) x = putByte-cong cp a v i (foldr (putByte cp a v) μ₁ is) (foldr (putByte cp a v) μ₂ is) x (puts-same cp a v μ₁ μ₂ h is x)

storeAt-same : ∀ cp (μ₁ μ₂ : ℕ → ℤ) → (∀ x → μ₁ x ≡ μ₂ x) → ∀ w a v x → storeAt cp w a v μ₁ x ≡ storeAt cp w a v μ₂ x
storeAt-same cp μ₁ μ₂ h w a v x = puts-same cp a v μ₁ μ₂ h (upTo (ℕ._⊔_ 1 (w / suc cp))) x
