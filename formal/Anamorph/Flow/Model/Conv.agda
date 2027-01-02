-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a call may change, of the model: where the
-- configuration's clobbers are Model's clobbersOf and the model's
-- caller-save registers meet neither the stack pointer nor sp0 (keptOk,
-- asked of every model in test/Regs.hs), no call's writes reach them:
-- framePass's spKept and sp0Kept (Frame.Sp.Link), for every convention.
-- And each name is among its own parts and overlaps (SelfPart, ovSelf).
module Anamorph.Flow.Model.Conv where

open import Haskell.Prelude hiding (Eq)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Model
open import Anamorph.Flow.Target using (lcClobbers; lcOverlaps; lcParts; LiveCfg)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Data.Maybe.Base using () renaming (nothing to dnothing)
open import Anamorph.Flow.Sem.Prog using (module Clob; SelfPart)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Prim.Names.Laws using (eqS; ∈-here)
open import Anamorph.Prim.Names.Member using (_∈N_)

-- (the Booleans)
or-F₁ : ∀ {a b : Bool} → (a || b) ≡ False → a ≡ False
or-F₁ {False} h = refl

or-F₂ : ∀ {a b : Bool} → (a || b) ≡ False → b ≡ False
or-F₂ {False} h = h

and-T₁ : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True
and-T₁ {True} h = refl

and-T₂ : ∀ {a b : Bool} → (a && b) ≡ True → b ≡ True
and-T₂ {True} h = h

not-T : ∀ {a : Bool} → not a ≡ True → a ≡ False
not-T {False} h = refl

or-FF : ∀ {a b : Bool} → a ≡ False → b ≡ False → (a || b) ≡ False
or-FF refl refl = refl

and-TT : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
and-TT refl refl = refl

module Kept (rows : Rows) (kept : List String) where

  -- a name meeting none of kept: none of kept among its overlaps
  meets-F : ∀ ks n m → meets rows ks m ≡ False → elem n ks ≡ True → memberN n (overlapsOf rows m) ≡ False
  meets-F-b : ∀ k ks n m → meets rows (k ∷ ks) m ≡ False → (b : Bool) → (n == k) ≡ b → (b || elem n ks) ≡ True
            → memberN n (overlapsOf rows m) ≡ False
  meets-F (k ∷ ks) n m h e = meets-F-b k ks n m h (n == k) refl e
  meets-F-b k ks n m h True  q e = subst (λ z → memberN z (overlapsOf rows m) ≡ False) (sym (eqS n k q)) (or-F₁ h)
  meets-F-b k ks n m h False q e = meets-F ks n m (or-F₂ {memberN k (overlapsOf rows m)} h) e

  -- what keeps keptOk
  ko-one : ∀ (b : Bool) x r → (b ≡ True → not (meets rows kept x) ≡ True) → keptOk rows kept r ≡ True
         → keptOk rows kept (keepOne b x r) ≡ True
  ko-one True  x r hx hr = and-TT (hx refl) hr
  ko-one False x r hx hr = hr

  ko-without : ∀ ks ns → keptOk rows kept ns ≡ True → keptOk rows kept (without ks ns) ≡ True
  ko-without ks []       h = refl
  ko-without ks (n ∷ ns) h =
    ko-one (not (elem n ks)) n (without ks ns) (λ _ → and-T₁ h) (ko-without ks ns (and-T₂ {not (meets rows kept n)} h))

  ko-apart : ∀ ns → keptOk rows kept (apart rows kept ns) ≡ True
  ko-apart []       = refl
  ko-apart (n ∷ ns) = ko-one (not (meets rows kept n)) n (apart rows kept ns) (λ e → e) (ko-apart ns)

  ko-clob : ∀ save regs → keptOk rows kept save ≡ True → ∀ (o : Bool) ks → keptOk rows kept (clobbersOf rows kept save regs o ks) ≡ True
  ko-clob save regs ok False ks = ko-without ks save ok
  ko-clob save regs ok True  ks = ko-without ks (apart rows kept regs) (ko-apart regs)

  module Touch (cfg : LiveCfg) (save regs : List String)
    (cfg-ov : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
    (cfg-clob : ∀ c → lcClobbers cfg c ≡ clobbersOf rows kept save regs (convOwn c) (convKeeps c))
    (ok : keptOk rows kept save ≡ True) where
    open Clob cfg using (anyOv; touchB)

    any-F : ∀ n ms → elem n kept ≡ True → keptOk rows kept ms ≡ True → anyOv n ms ≡ False
    any-F n []       e h = refl
    any-F n (m ∷ ms) e h =
      or-FF (trans (cong (memberN n) (cfg-ov m)) (meets-F kept n m (not-T (and-T₁ h)) e))
            (any-F n ms e (and-T₂ {not (meets rows kept m)} h))

    -- no call's writes reach a name of kept
    kept-touch : ∀ c n → elem n kept ≡ True → touchB c n ≡ False
    kept-touch c n e =
      any-F n (lcClobbers cfg c) e
        (subst (λ l → keptOk rows kept l ≡ True) (sym (cfg-clob c)) (ko-clob save regs ok (convOwn c) (convKeeps c)))

-- Each name is among its own parts and overlaps (the configuration's
-- SelfPart and ovSelf), where they are the rows'.
module Selves (cfg : LiveCfg) (rows : Rows) where
  open ModelRF cfg rows (λ _ → dnothing) using (VR; vr-w; vr-p; vr-n; role-view)

  self-part : (∀ n → lcParts cfg n ≡ partsOf rows n) → SelfPart cfg
  self-part cp n = subst (λ l → n ∈N l) (sym (cp n)) (∈-here n (viewParts rows n))

  ov-self-v : ∀ n {R V} → VR n R V → n ∈N maybe (n ∷ []) fst V
  ov-self-v n (vr-w ps)  = ∈-here n ps
  ov-self-v n (vr-p w o) = ∈-here n (w ∷ [])
  ov-self-v n vr-n       = ∈-here n []

  ov-self : (∀ n → lcOverlaps cfg n ≡ overlapsOf rows n) → ∀ n → n ∈N lcOverlaps cfg n
  ov-self co n = subst (λ l → n ∈N l) (sym (co n)) (ov-self-v n (role-view rows n))

-- The rows none (flatModel's): each name overlaps itself alone.
flat-of : ∀ (cfg : LiveCfg) → (∀ n → lcOverlaps cfg n ≡ overlapsOf [] n) → ∀ n → lcOverlaps cfg n ≡ n ∷ []
flat-of cfg co n = co n

-- In a flat file (each name overlapping itself alone: flatModel's, the
-- rows none) a call's writes reach what it lists alone (webs' and
-- separation's variables' `listed`, `touchF`).
module Flat (cfg : LiveCfg) (flat : ∀ n → lcOverlaps cfg n ≡ n ∷ []) where
  open Clob cfg using (anyOv; touchB)

  mutual
    flat-any : ∀ n ms → anyOv n ms ≡ True → elem n ms ≡ True
    flat-any n (m ∷ ms) h = fa-b n m ms (n == m) refl (subst (λ l → (memberN n l || anyOv n ms) ≡ True) (flat m) h)

    fa-b : ∀ n m ms (b : Bool) → (n == m) ≡ b → (((n == m) || False) || anyOv n ms) ≡ True → ((n == m) || elem n ms) ≡ True
    fa-b n m ms True  e h = subst (λ z → (z || elem n ms) ≡ True) (sym e) refl
    fa-b n m ms False e h =
      subst (λ z → (z || elem n ms) ≡ True) (sym e) (flat-any n ms (subst (λ z → ((z || False) || anyOv n ms) ≡ True) e h))

  flat-touch : ∀ c n → touchB c n ≡ True → elem n (lcClobbers cfg c) ≡ True
  flat-touch c n h = flat-any n (lcClobbers cfg c) h
