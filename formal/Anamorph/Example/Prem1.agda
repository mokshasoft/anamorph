-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What framePass's first two steps ask of a program (Pipeline.Frame's
-- Prem1), of Anamorph.Example.Lifted's: all of it holds. What it asks of
-- each statement is by the check that runs (Sem.FactsB).
module Anamorph.Example.Prem1 where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Haskell.Prim.Maybe as HM

open import Anamorph.Example.Dse
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Flow.Frame.Sp.Sound using (module SpRels)
open import Anamorph.Flow.Target using (lcClobbers; LiveCfg)
open import Anamorph.Flow.Model.Conv using (module Kept)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Pipeline.Dse using (module DseStage)
open import Anamorph.Flow.Pipeline.Frame using (module FrameSound; Prem1R)
open import Anamorph.Flow.Sem using (St; RegFile; regs)
open import Anamorph.Flow.Sem.CfgTr using (names-refl)
open import Anamorph.Flow.Sem.Ends using (Good)
open import Anamorph.Flow.Sem.FactsB
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (memberN; lookupM)
open import Anamorph.Prim.Names.Laws using (eqS; ∈-here; ∈-unionˡ)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there; keyed)
open import Anamorph.Word using (mod2)

open FrameSound F Pr E True cfg RFof FO refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg)
  using (g2; prog1; prog2; prog3; Prem1)
open SpRels cfg (RFof 0) sc using (spPoints; InFrame)

-- a name among one
one-name : ∀ m x → elem m (x ∷ []) ≡ True → m ≡ x
one-nameB : ∀ m x (b : Bool) → (m == x) ≡ b → (b || False) ≡ True → m ≡ x
one-name m x h = one-nameB m x (m == x) refl h
one-nameB m x True  e h = eqS m x e
one-nameB m x False e ()

-- what a program's table finds is one of its functions
fn-of : ∀ (prog : List Func) tv f → lookupM (+ tv) (keyed fEntry (λ f → f) prog) ≡ HM.Just f → In f prog
fn-of prog tv f h = lookup-in fEntry (+ tv) prog f h

-- every body returns r0
r0-in : ∀ (m : String) → m ≡ "r0" → ∀ (mf : HM.Maybe Func) → (∀ f → mf ≡ HM.Just f → fRets f ≡ "r0" ∷ [])
      → elem m (HM.maybe (lcClobbers cfg (Std [])) fRets mf) ≡ True
r0-in .("r0") refl HM.Nothing  h = refl
r0-in .("r0") refl (HM.Just f) h = subst (λ l → elem "r0" l ≡ True) (sym (h f refl)) refl

rets0 : ∀ f → In f prog0 → fRets f ≡ "r0" ∷ []
rets0 .main in-here                       = refl
rets0 .inc  (in-there in-here)            = refl
rets0 f     (in-there (in-there ()))

rets1 : ∀ f → In f prog1 → fRets f ≡ "r0" ∷ []
rets1 ._ in-here                       = refl
rets1 ._ (in-there in-here)            = refl
rets1 f  (in-there (in-there ()))

-- no address the frame is read at through a widening
points : ∀ f → In f prog1 → spPoints (offsOf f) (fBlocks f) ≡ []
points ._ in-here            = refl
points ._ (in-there in-here) = refl
points f  (in-there (in-there ()))


-- what step 2 runs on: every statement passes the check
passes : ∀ f → In f prog0 → Ck.blocksB (fBlocks (g2 f)) ≡ True
passes .main in-here            = refl
passes .inc  (in-there in-here) = refl
passes f     (in-there (in-there ()))

no-point : ∀ {A : Set} {x} (l : List Integer) → l ≡ [] → In x l → A
no-point .([]) refl ()

-- the stack pointer, of its width, is all its value
sp-same : ∀ (ρ ρ′ : String → Integer) → RegFile.Ok RF ρ → RegFile.Ok RF ρ′ → mod2 32 (ρ "sp") ≡ mod2 32 (ρ′ "sp") → ρ "sp" ≡ ρ′ "sp"
sp-same ρ ρ′ o o′ e =
  trans (ModelRF.ok-range o "sp" 32 refl) (trans (cong +_ e) (sym (ModelRF.ok-range o′ "sp" 32 refl)))

module KT = Kept.Touch [] ("sp" ∷ "sp0" ∷ []) cfg ("r0" ∷ "r1" ∷ []) ("r0" ∷ "r1" ∷ "sp" ∷ []) (λ _ → refl) (λ _ → refl) refl

-- Of any callers whose registers are 32 bits wide.
prem1 : ∀ (G : Good) → (∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs → RegFile.Ok RF (regs σ)) → Prem1 G
prem1 G ok = record
  { gOk       = ok
  ; tails0    = λ tv f h a _ m i → r0-in m (one-name m "r0" (subst (λ (l : List String) → elem m l ≡ True) (rets0 f (fn-of prog0 tv f h)) i)) _
                                     (λ g e → rets0 g (fn-of prog0 a g e))
  ; retsAt0   = λ tv f h → sym (rets0 f (fn-of prog0 tv f h))
  ; ovSelf    = λ n → ∈-here n []
  ; spKept    = λ c → KT.kept-touch c "sp" refl
  ; sp0Kept   = λ c → KT.kept-touch c "sp0" refl
  ; retsPlain = λ tv f h n i → subst (λ m → not (elem m ("sp" ∷ []) || m == "sp0") ≡ True)
                                 (sym (one-name n "r0" (subst (λ (l : List String) → elem n l ≡ True) (rets1 f (fn-of prog1 tv f h)) i))) refl
  ; sp0Virt   = refl
  ; spCanon   = λ k ρ ρ′ o o′ e _ n i → subst (λ m → ρ m ≡ ρ′ m) (sym (one-name n "sp" i)) (sp-same ρ ρ′ o o′ e)
  ; B64       = ≤ᵇ⇒≤ 32 64 tt
  ; frameIn   = λ tv f h s0 _ _ x i → no-point _ (points f (fn-of prog1 tv f h)) i
  ; premD     = λ tv f h _ → dsePrem prog2 prog3 tv (g2 f) (passes f (fn-of prog0 tv f h)) }
