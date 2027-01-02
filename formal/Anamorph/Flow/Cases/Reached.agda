-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Of every list of blocks casesFromTests may come to (Pipeline.Cases's
-- ReachFrom), its statements have any property the function's own have and
-- dse's rewrites keep (Live.Keeps): a step sets one block's end, runs dse,
-- and drops blocks.
module Anamorph.Flow.Cases.Reached where

open import Haskell.Prelude using (Bool; False; Integer; List; True; filter; if_then_else_; map; _&&_; _++_; []; _∷_)
import Haskell.Prim.Maybe as HM
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Flow.Cases using (casesOut; casesStep; checkTree; pureX; setTermAt; treeOf)
open import Anamorph.Flow.Control using (closedUnder; pruneUnreachable; reached)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Keeps using (module Keep)
open import Anamorph.Flow.Pipeline.Cases using (ReachFrom; r0; rs)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM; memberM)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

module Reached (cfg : LiveCfg) (P : Stmt → Set)
  (parts : ∀ r e L ss → P (Assign r e) → usedParts cfg r e L ≡ HM.Just ss → ∀ s → In s ss → P s)
  (call : ∀ t c args was L → P (Call t c args was) → P (Call t c args (map (λ r → MkRes r r) (lcResults cfg t L) ++ filter (keptRes cfg L) was))) where
  open Keep cfg P parts call using (AllP; back-k)

  All : List Block → Set
  All bs = ∀ b → In b bs → AllP (bStmts b)

  private
    in-map : ∀ {A B : Set} (f : A → B) (xs : List A) {y} → In y (map f xs) → Σ A (λ x → In x xs × (y ≡ f x))
    in-map f (x ∷ xs) in-here      = x , in-here , refl
    in-map f (x ∷ xs) (in-there i) = there (in-map f xs i)
      where
        there : ∀ {y} → Σ _ (λ z → In z xs × (y ≡ f z)) → Σ _ (λ z → In z (x ∷ xs) × (y ≡ f z))
        there (z , j , e) = z , in-there j , e

    set-stmts : ∀ a t b → bStmts (setTermAt a t b) ≡ bStmts b
    set-stmts a t b = go (bStart b == a)
      where
        open import Haskell.Prelude using (_==_)
        go : ∀ (q : Bool) → bStmts (if q then MkBlock (bStart b) (bStmts b) t else b) ≡ bStmts b
        go True  = refl
        go False = refl

    just-if : ∀ {A : Set} (b : Bool) {x y : A} → (if b then HM.Just x else HM.Nothing) ≡ HM.Just y → x ≡ y
    just-if True  refl = refl
    just-if False ()

    mutual
      in-filter : ∀ {A : Set} {x : A} (p : A → Bool) (xs : List A) → In x (filter p xs) → In x xs
      in-filter p (y ∷ xs) t = in-filter-if p y xs (p y) t

      in-filter-if : ∀ {A : Set} {x : A} (p : A → Bool) (y : A) (xs : List A) (b : Bool)
                   → In x (if b then y ∷ filter p xs else filter p xs) → In x (y ∷ xs)
      in-filter-if p y xs True  in-here      = in-here
      in-filter-if p y xs True  (in-there t) = in-there (in-filter p xs t)
      in-filter-if p y xs False t            = in-there (in-filter p xs t)

  out-all : ∀ a x cs bs → All bs → All (casesOut a x cs bs)
  out-all a x cs bs h b i = go (in-map (setTermAt a (TSwitch x cs)) bs i)
    where
      go : Σ Block (λ z → In z bs × (b ≡ setTermAt a (TSwitch x cs) z)) → AllP (bStmts b)
      go (z , j , refl) = subst AllP (sym (set-stmts a (TSwitch x cs) z)) (h z j)

  dse-all : ∀ lv bs → All bs → All (map (dseWith cfg lv) bs)
  dse-all lv bs h b i = go (in-map (dseWith cfg lv) bs i)
    where
      go : Σ Block (λ z → In z bs × (b ≡ dseWith cfg lv z)) → AllP (bStmts b)
      go (z , j , refl) = back-k _ (bStmts z) (h z j)

  step-all : ∀ bs a x cs us → casesStep cfg bs a x cs ≡ HM.Just us → All bs → All us
  step-all bs a x cs us e h =
    subst All (just-if (pureX x && checkTree cfg bs (casesOut a x cs bs) (liveness cfg (casesOut a x cs bs)) x cs (treeOf cfg bs a x cs (lookupM a (byAddr bs)))) e) (dse-all (liveness cfg (casesOut a x cs bs)) (casesOut a x cs bs) (out-all a x cs bs h))

  prune-all : ∀ entry bs → All bs → All (pruneUnreachable entry bs)
  prune-all entry bs h = go (closedUnder entry bs (reached entry bs))
    where
      p : Block → Bool
      p b = memberM (bStart b) (reached entry bs)
      go : ∀ (q : Bool) → All (if q then filter p bs else bs)
      go True  b i = h b (in-filter p bs i)
      go False b i = h b i

  reach-all : ∀ entry bs₀ → All bs₀ → ∀ {bs} → ReachFrom (casesStep cfg) (pruneUnreachable entry) bs₀ bs → All bs
  reach-all entry bs₀ h (r0 refl) = h
  reach-all entry bs₀ h (rs a x cs r e refl) = prune-all entry _ (step-all _ a x cs _ e (reach-all entry bs₀ h r))
