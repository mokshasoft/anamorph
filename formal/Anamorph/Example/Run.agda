-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Every premise of the passes after framePass (Pipeline.FrameMid's
-- MidPrem), of the example: each from a check its versions pass
-- (Example.Checks). What is asked of a caller is that its registers fit
-- and its arguments are none of propagation's own names.
module Anamorph.Example.Run where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
import Haskell.Prim as HPr
import Haskell.Prim.Maybe as HM
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.Example.Checks
open import Anamorph.Example.Dse using (fits-ok; fitsB)
open import Anamorph.Example.Files using (files)
open import Anamorph.Example.Lifted using (FO; ra; selfPart)
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid
open import Anamorph.Example.Programs
open import Anamorph.Example.Prop using (nf; propPrem)
open import Anamorph.Example.Stages
open import Anamorph.Example.Stages2 using (retsB; sepA; webA; typesB; module NV)
open import Anamorph.Example.Stages3 using (casesFacts)
open import Anamorph.Flow.Control.FnOk using (condsB; condsB-ok; nodupB; nodupB-ok)
open import Anamorph.Flow.Pipeline.Cases using (module CasesStage)
open import Anamorph.Flow.Pipeline.FrameMid using (module FrameMid)
open import Anamorph.Flow.Prop using (modesReal)
open import Anamorph.Flow.Prop.FnB using (fnB; nfB)
open import Anamorph.Flow.Prop.FnOk using (fn-ok)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Sem using (RegFile; regs)
open import Anamorph.Flow.Sem.Ends using (Good)
open import Anamorph.Flow.Sem.FactsB using (all-name; blocksB-ok)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.TailsB using (tailsB-ok)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Member using (In)

G : Good
G k σ args avs = RegFile.Ok RF (regs σ) × (∀ r → In r args → Rels.Fresh cfg pc F RF (regName r) → HPr.⊥)

midPrem : FrameMid.MidPrem F Pr E cfg RFof FO refl refl ra selfPart mid framed G
midPrem = files framed , record
  { gOk       = λ _ _ _ _ g → proj₁ g
  ; tailsLift = tailsB-ok cfg framed F RFof Pr E of-tails
  ; pp        = propPrem framed _
  ; fnsP      = λ tv f e → let h = ofProp (+ tv) f e; h2 = &&-r (fnB pc (fBlocks f)) _ h in
                  fn-ok cfg F RFof Pr E framed _ pc selfPart refl refl FO (propPrem framed _) (fBlocks f) (&&-l (fnB pc (fBlocks f)) _ h) (&&-l (fnB (modesReal pc) (fBlocks f)) _ h2)
                  , (λ n i → refl , nf n (all-name nfB (fRets f) n (&&-r (fnB (modesReal pc) (fBlocks f)) _ h2) i))
  ; gP        = λ _ _ _ _ g → g
  ; sgO       = refl
  ; namesB    = λ _ _ _ → namesA
  ; factsB    = λ tv f e n b i s j →
      blocksB-ok cfg F RFof Pr E _ selfPart cA tv _ (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) fitsB fits-ok n (fBlocks f)
        (ofBound (+ tv) f e) b i s j
  ; premR     = λ tv f e _ → dseA _ _ tv (vB f) (ofDseR (+ tv) f e)
  ; fnOK      = λ tv f e → let h = ofSep (+ tv) f e in
                  sepA _ _ tv f (&&-l (NV.sepB (fEntry f) (fBlocks f)) _ h) (&&-r (NV.sepB (fEntry f) (fBlocks f)) _ h)
  ; premT     = λ tv f e _ → dseA _ _ tv (vC f) (ofTrim (+ tv) f e)
  ; premD1    = λ tv f e _ → dseA _ _ tv (vT f) (ofDse1 (+ tv) f e)
  ; premD2    = λ tv f e _ → foldA _ _ tv (vD1 f) (ofFold (+ tv) f e) , namesA
  ; prem4     = λ tv f e → condsB-ok (fBlocks (vD3 f)) (ofThread (+ tv) f e)
  ; prem5     = λ tv f e → nodupB-ok (fBlocks (vD4 f)) (ofOnce (+ tv) f e) , condsB-ok (fBlocks (vD4 f)) (ofConds (+ tv) f e)
  ; prem6     = λ tv f e → casesA _ _ tv (vD5 f)
  ; facts6    = λ tv f e → casesFacts progR _ tv (vD5 f) (ofCases (+ tv) f e) (ofGives (+ tv) f e)
  ; premD7    = λ tv f e _ → dseA _ _ tv (vD6 f) (ofDse7 (+ tv) f e)
  ; premD8    = λ tv f e _ → (λ _ → refl) , webA _ _ tv (vD7 f) (ofWebs (+ tv) f e) }
