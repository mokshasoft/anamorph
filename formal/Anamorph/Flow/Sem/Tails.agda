-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a tail call returns: every pass's
-- link takes that a function's tail call returns at least what the
-- function returns (SameLink's TailSub), of the program before it. A run
-- leaves its function only for its entry or a target a block's end names
-- (`runs-out`), so that is a property of the targets (`TailsOK`), and of
-- a program each of whose functions names no target the base's did not
-- (`tails-map`): of every version of the pipeline, from the first.
module Anamorph.Flow.Sem.Tails where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (byAddr; lcClobbers; LiveCfg)
open import Anamorph.Flow.Sem using (World; Floats; RegFile; Name)
open import Anamorph.Flow.Sem.Graph using (Final; fOut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Prop.GraphSim using (go-succ; found-in)
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Maps using (lookup-keyed; fmapM)
open import Anamorph.Prim.Names.Member using (In; keyed)

-- A target a block's end names.
TargetIn : List Block → Integer → Set
TargetIn bs x = Σ Block (λ b → In b bs × In x (succsOf (bTerm b)))

-- The targets of the second blocks are the first's, or the entry.
TargetsIn : Integer → List Block → List Block → Set
TargetsIn entry bs bs′ = ∀ x → TargetIn bs′ x → (x ≡ entry) ⊎ TargetIn bs x

tgt-refl : ∀ entry bs → TargetsIn entry bs bs
tgt-refl entry bs x t = inj₂ t

tgt-or : ∀ {entry bs x} → (x ≡ entry) ⊎ TargetIn bs x → ∀ {bs₀} → TargetsIn entry bs₀ bs → (x ≡ entry) ⊎ TargetIn bs₀ x
tgt-or (inj₁ e) T = inj₁ e
tgt-or (inj₂ t) T = T _ t

tgt-trans : ∀ {entry bs₀ bs₁ bs₂} → TargetsIn entry bs₀ bs₁ → TargetsIn entry bs₁ bs₂ → TargetsIn entry bs₀ bs₂
tgt-trans T₁ T₂ x t = tgt-or (T₂ x t) T₁

-- A run's way out.
module Out (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open Graph cfg F RF Wd

  or-out : ∀ {bs x a} b → In b bs → In a (succsOf (bTerm b)) → (x ≡ a) ⊎ TargetIn bs x → TargetIn bs x
  or-out b i j (inj₁ refl) = b , i , j
  or-out b i j (inj₂ t)    = t

  mutual
    runs-out : ∀ {bs a σ e x σ1} → Runs bs a σ e (fOut x σ1) → (x ≡ a) ⊎ TargetIn bs x
    runs-out (rOut _) = inj₁ refl
    runs-out {bs} (rBlock {b = b} h ex go th) = inj₂ (then-out b (found-in bs _ b h) go th)

    then-out : ∀ {bs σ nx e x σ1} b → In b bs → Go σ (bTerm b) nx → Then bs nx σ e (fOut x σ1) → TargetIn bs x
    then-out b i go (tTo r) = or-out b i (go-succ (bTerm b) go) (runs-out r)

-- Of a program: each function's tail calls, to its entry or a target,
-- return at least what it does.
module TailsOf (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) where
  module Of (prog : List Func) where
    open Prog cfg F RFof P E prog public using (byEntry; bodyRets; callsAt)

    TailsOK : Set
    TailsOK = ∀ tv f → lookupM (+ tv) byEntry ≡ HM.Just f → ∀ (a : ℕ) → ((+ a ≡ fEntry f) ⊎ TargetIn (fBlocks f) (+ a))
            → ∀ (m : Name) → elem m (fRets f) ≡ True → elem m (bodyRets a) ≡ True

    -- SameLink's TailSub, of the program
    tail-sub : TailsOK → ∀ {n tv f σ e a σ1} → lookupM (+ tv) byEntry ≡ HM.Just f
             → Graph.Runs cfg F (RFof tv) (callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
             → ∀ (m : Name) → elem m (fRets f) ≡ True → elem m (bodyRets a) ≡ True
    tail-sub T {n} {tv} {f} {a = a} h r = T tv f h a (Out.runs-out cfg F (RFof tv) (callsAt n tv) r)

  -- A program each of whose functions is a map of the base's, keeping its
  -- entry and returns and naming no new target.
  module Mapped (base : List Func) (v : Func → Func) (v-entry : ∀ f → fEntry (v f) ≡ fEntry f) (v-rets : ∀ f → fRets (v f) ≡ fRets f)
                (v-tgt : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (v f))) where
    module B = Of base
    module V = Of (map v base)

    pairs : ∀ (xs : List Func) → map (λ x → (fEntry x HT., x)) (map v xs) ≡ map (λ x → (fEntry x HT., v x)) xs
    pairs []       = refl
    pairs (x ∷ xs) = cong₂ _∷_ (cong (HT._, v x) (v-entry x)) (pairs xs)

    lookup-v : ∀ a → lookupM a V.byEntry ≡ fmapM v (lookupM a B.byEntry)
    lookup-v a = trans (cong (λ l → lookupM a (fromListM l)) (pairs base)) (lookup-keyed fEntry v a base)

    rets-m : ∀ (m : HM.Maybe Func) → HM.maybe (lcClobbers cfg (Std [])) fRets (fmapM v m) ≡ HM.maybe (lcClobbers cfg (Std [])) fRets m
    rets-m HM.Nothing  = refl
    rets-m (HM.Just f) = v-rets f

    body-v : ∀ a → V.bodyRets a ≡ B.bodyRets a
    body-v a = trans (cong (HM.maybe (lcClobbers cfg (Std [])) fRets) (lookup-v (+ a))) (rets-m (lookupM (+ a) B.byEntry))

    -- the way out of v f: the base's
    out-v : ∀ f a → ((+ a ≡ fEntry (v f)) ⊎ TargetIn (fBlocks (v f)) (+ a)) → (+ a ≡ fEntry f) ⊎ TargetIn (fBlocks f) (+ a)
    out-v f a (inj₁ e) = inj₁ (trans e (v-entry f))
    out-v f a (inj₂ t) = v-tgt f (+ a) t

    elem-at : ∀ (m : Name) (xs ys : List Name) → xs ≡ ys → elem m xs ≡ True → elem m ys ≡ True
    elem-at m xs .xs refl h = h

    tails-m : B.TailsOK → ∀ tv a (m : HM.Maybe Func) f′ → lookupM (+ tv) B.byEntry ≡ m → fmapM v m ≡ HM.Just f′
            → ((+ a ≡ fEntry f′) ⊎ TargetIn (fBlocks f′) (+ a)) → ∀ (n : Name) → elem n (fRets f′) ≡ True → elem n (V.bodyRets a) ≡ True
    tails-m T tv a (HM.Just f) .(v f) h refl o n i =
      elem-at n (B.bodyRets a) (V.bodyRets a) (sym (body-v a)) (T tv f h a (out-v f a o) n (elem-at n (fRets (v f)) (fRets f) (v-rets f) i))

    tails-map : B.TailsOK → V.TailsOK
    tails-map T tv f′ h a o n i = tails-m T tv a (lookupM (+ tv) B.byEntry) f′ refl (trans (sym (lookup-v (+ tv))) h) o n i
