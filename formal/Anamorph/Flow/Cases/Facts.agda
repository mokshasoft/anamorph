-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- casesFromTests's premise of its calls (Pipeline.Cases's Facts, of every
-- list of blocks it may come to) from the same of the function's own
-- blocks, and that what the configuration may give a call as results the
-- call changes (`GivesS`): dse makes a call's results again from those.
module Anamorph.Flow.Cases.Facts where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; _×_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Cases.Reached using (module Reached)
open import Anamorph.Flow.Control using (pruneUnreachable)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Back using (ResRegsOf; module Back)
open import Anamorph.Flow.Live.PartOf using (module UsedFacts; used-of)
open import Anamorph.Flow.Live.Parts using (FloatsOK; module PartsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Pipeline.Cases using (ReachFrom)
open import Anamorph.Flow.Sem using (Floats; RegFile; St; mach; st)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open UsedFacts using (u-ss)

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  (selfPart : SelfPart cfg) (cfgA : LiveCfg) (k : ℕ) (rfA : RegFile cfgA) (FOA : FloatsOK cfgA F)
  (okTo : ∀ ρ → RegFile.Ok rfA ρ → RegFile.Ok (RFof k) ρ) (okFrom : ∀ ρ → RegFile.Ok (RFof k) ρ → RegFile.Ok rfA ρ)
  (clobA : ∀ c → lcClobbers cfgA c ≡ lcClobbers cfg c) (partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x)
  (ov : ∀ n → n ∈N lcOverlaps cfgA n) (pt : ∀ n → n ∈N lcParts cfgA n) (ra : ResRegsOf cfgA) (n : ℕ) where

  Wd = Prog.callsAt cfg F RFof P E prog n k

  σ₀ : St
  σ₀ = st (λ _ → + 0) (λ _ → + 0)

  open CallSpecOf cfg F RFof P E prog selfPart cfgA k rfA okTo okFrom clobA partsA n using (CallFacts)
  open Steps cfgA F rfA Wd Wd using (AllCalls; calls-∷; facts-new)
  open Back cfgA F rfA Wd Wd (mach F σ₀) (PartsOK.CA cfgA F rfA Wd Wd FOA σ₀) using (used-calls)

  GivesS : Stmt → Set
  GivesS (Call t c args was) = ∀ L m → m ∈N map regName (lcResults cfgA t L) → Clob.clobB cfg c m ≡ True
  GivesS _                   = ⊤

  Fact : Stmt → Set
  Fact s = CallFacts s × GivesS s

  private
    halves : ∀ e (qs : List (Integer HT.× Reg)) → AllCalls (map (partStmt cfgA e) qs) → ∀ s → In s (map (partStmt cfgA e) qs) → Fact s
    halves e (q ∷ qs) (calls-∷ c cs) _ in-here      = c , tt
    halves e (q ∷ qs) (calls-∷ c cs) s (in-there i) = halves e qs cs s i

    names-++ : ∀ (rs : List Reg) (p : Res → Bool) (was : List Res) m
             → m ∈N map (λ x → regName (resReg x)) (map (λ r → MkRes r r) rs ++ filter p was)
             → (m ∈N map regName rs) ⊎ (m ∈N map (λ x → regName (resReg x)) was)
    names-f : ∀ (p : Res → Bool) (was : List Res) m → m ∈N map (λ x → regName (resReg x)) (filter p was) → m ∈N map (λ x → regName (resReg x)) was
    names-if : ∀ (p : Res → Bool) x (was : List Res) m (b : Bool) → m ∈N map (λ x → regName (resReg x)) (if b then x ∷ filter p was else filter p was)
             → m ∈N map (λ x → regName (resReg x)) (x ∷ was)
    or-more : ∀ (a : Bool) {b c : Bool} → (b ≡ True → c ≡ True) → (a || b) ≡ True → (a || c) ≡ True
    or-more True  f h = refl
    or-more False f h = f h
    or-right : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
    or-right True  h = refl
    or-right False h = h
    names-f p []        m ()
    names-f p (x ∷ was) m h = names-if p x was m (p x) h
    names-if p x was m True  h = or-more (m == regName (resReg x)) (names-f p was m) h
    names-if p x was m False h = or-right (m == regName (resReg x)) (names-f p was m h)
    names-++ []       p was m h = inj₂ (names-f p was m h)
    names-++ (r ∷ rs) p was m h = go (m == regName r) h
      where
        go : ∀ (b : Bool) → (b || _) ≡ True → ((b || _) ≡ True) ⊎ (m ∈N map (λ x → regName (resReg x)) was)
        go True  _ = inj₁ refl
        go False i = names-++ rs p was m i

  parts : ∀ r e L ss → Fact (Assign r e) → usedParts cfgA r e L ≡ HM.Just ss → ∀ s → In s ss → Fact s
  parts r e L ss (te , _) h =
    subst (λ xs → ∀ s → In s xs → Fact s) (sym (u-ss (used-of cfgA r e L ss h)))
      (halves e (neededParts cfgA r L) (subst AllCalls (u-ss (used-of cfgA r e L ss h)) (used-calls r e L ss te h)))

  call : ∀ t c args was L → Fact (Call t c args was) → Fact (Call t c args (map (λ r → MkRes r r) (lcResults cfgA t L) ++ filter (keptRes cfgA L) was))
  call t c args was L ((sees , (sp , (sp0 , (rk , rf)))) , gv) =
      (sees , (sp , (sp0 , ((λ m i → killed m (names-++ (lcResults cfgA t L) (keptRes cfgA L) was m i))
                           , facts-new t was L ov pt (λ r i → RegFile.fits-reg rfA r (ra t L r i)) rf))))
    , gv
    where
      killed : ∀ m → (m ∈N map regName (lcResults cfgA t L)) ⊎ (m ∈N map (λ x → regName (resReg x)) was) → Clob.clobB cfg c m ≡ True
      killed m (inj₁ i) = gv L m i
      killed m (inj₂ i) = rk m i

  reach-facts : ∀ entry bs₀ → (∀ b → In b bs₀ → ∀ s → In s (bStmts b) → Fact s)
              → ∀ {bs} → ReachFrom (casesStep cfgA) (pruneUnreachable entry) bs₀ bs → ∀ b → In b bs → ∀ s → In s (bStmts b) → CallFacts s
  reach-facts entry bs₀ h r b i s j = proj₁ (Reached.reach-all cfgA Fact parts call entry bs₀ h r b i s j)
