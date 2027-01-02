-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- dse keeps any property of a function's statements that its two rewrites
-- keep: a pair's assignment made of the halves that are read (`parts`), and
-- a call's results made again from what is live (`call`). Every other
-- statement it keeps or drops.
module Anamorph.Flow.Live.Keeps where

open import Haskell.Prelude using (Bool; False; List; True; filter; if_then_else_; map; _++_; []; _∷_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.IR.Expr
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (NameSet)
open import Anamorph.Prim.Names.Laws using (if-F; if-T)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

module Keep (cfg : LiveCfg) (P : Stmt → Set)
  (parts : ∀ r e L ss → P (Assign r e) → usedParts cfg r e L ≡ HM.Just ss → ∀ s → In s ss → P s)
  (call : ∀ t c args was L → P (Call t c args was) → P (Call t c args (map (λ r → MkRes r r) (lcResults cfg t L) ++ filter (keptRes cfg L) was))) where

  AllP : List Stmt → Set
  AllP ss = ∀ s → In s ss → P s

  private
    Acc : Set
    Acc = List Stmt HT.× NameSet

    cons : ∀ {s ss} → P s → AllP ss → AllP (s ∷ ss)
    cons p a _ in-here      = p
    cons p a s (in-there i) = a s i

    bool : ∀ (b : Bool) → b ≡ True ⊎ b ≡ False
    bool True  = inj₁ refl
    bool False = inj₂ refl

    if-just : ∀ (b : Bool) {u : HM.Maybe (List Stmt)} {ss} → (if b then u else HM.Nothing) ≡ HM.Just ss → u ≡ HM.Just ss
    if-just True  h = h
    if-just False ()

  mutual
    all-k : ∀ n ss acc L → AllP ss → AllP acc → AllP (HT.fst (stepAll cfg n ss (acc HT., L)))
    all-k n []       acc L ao aa = aa
    all-k n (s ∷ ss) acc L ao aa = step-k n s (stepAll cfg n ss (acc HT., L)) (ao s in-here) (all-k n ss acc L (λ x i → ao x (in-there i)) aa)

    step-k : ∀ n s (al : Acc) → P s → AllP (HT.fst al) → AllP (HT.fst (step cfg n s al))
    step-k n (Assign r e) (acc HT., L) p aa = set-k n r e acc L p aa (bool (deadSet cfg L r e))
    step-k n (Call t c args was) (acc HT., L) p aa = cons (call t c args was L p) aa
    step-k n (Todo x (ReadsRegs rs)) (acc HT., L) p aa = cons p aa
    step-k n (Todo x ReadsAny) (acc HT., L) p aa = cons p aa
    step-k n (Store a x) (acc HT., L) p aa = cons p aa
    step-k n Ret (acc HT., L) p aa = cons p aa
    step-k n (Goto x) (acc HT., L) p aa = cons p aa
    step-k n (IfGoto c x) (acc HT., L) p aa = cons p aa
    step-k n (Switch x ts) (acc HT., L) p aa = cons p aa
    step-k n (Intrinsic x) (acc HT., L) p aa = cons p aa
    step-k n (Comment x) (acc HT., L) p aa = cons p aa

    set-k : ∀ n r e acc L → P (Assign r e) → AllP acc → deadSet cfg L r e ≡ True ⊎ deadSet cfg L r e ≡ False → AllP (HT.fst (stepSet cfg n r e (acc HT., L)))
    set-k n r e acc L p aa (inj₁ d) = subst (λ q → AllP (HT.fst q)) (sym (if-T d)) aa
    set-k n r e acc L p aa (inj₂ d) = subst (λ q → AllP (HT.fst q)) (sym (if-F d)) (parts-k n r e acc L p aa)

    parts-k : ∀ n r e acc L → P (Assign r e) → AllP acc → AllP (HT.fst (stepParts cfg n r e (acc HT., L)))
    parts-k Done     r e acc L p aa = cons p aa
    parts-k (More n) r e acc L p aa = used-k n r e acc L p aa (usedIf cfg r e L) refl

    used-k : ∀ n r e acc L → P (Assign r e) → AllP acc → (m : HM.Maybe (List Stmt)) → usedIf cfg r e L ≡ m → AllP (HT.fst (stepUsed cfg n r e m (acc HT., L)))
    used-k n r e acc L p aa HM.Nothing   h = cons p aa
    used-k n r e acc L p aa (HM.Just ss) h = all-k n ss acc L (parts r e L ss p (if-just (lcDrop cfg r e) h)) aa

  -- of a block's statements
  back-k : ∀ E ss → AllP ss → AllP (HT.fst (backBlock cfg E ss))
  back-k E ss ao = all-k (depth cfg) ss [] (expandLive cfg E) ao (λ s ())
