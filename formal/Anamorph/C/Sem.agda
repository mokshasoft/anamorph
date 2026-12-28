-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What the structured C of a function means (plan 0.16, section 4, C2),
-- CompCert's Clight's way: a state is the statements left, a continuation
-- (what follows them: the rest of a list, a loop to go round again, a
-- switch to leave) and the machine's state. A statement of the IR runs as
-- Flow.Sem's; a goto finds its label in the function's body, with the
-- continuation there (Clight's find_label), so a jump into or out of a
-- nested statement needs no case of its own. What is seen is Graph.agda's:
-- the calls in order and how the run ends (a return, an end, a jump out
-- of the function, or cut anywhere).
module Anamorph.C.Sem where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing)
import Haskell.Prelude as HP
open import Data.Maybe.Base using (just)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (+_)

import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut)

-- A state: the statements left, their continuation, the machine's state.
record CState : Set where
  constructor ⟨_,_,_⟩
  field
    csLeft : List CTree
    csCont : Cont
    csSt   : St

module CSemCore (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  -- the function's body (where a goto finds its label)
  (body : List CTree) where
  open Run cfg F RF Wd

  -- A condition decided: its statements run, and whether it holds.
  data CondR (σ : St) : Cond → St → List Event → Bool → Set where
    cTestT : ∀ {e v} → evalS σ e ≡ just (1+ v) → CondR σ (Test e) σ [] True
    cTestF : ∀ {e} → evalS σ e ≡ just z → CondR σ (Test e) σ [] False
    cAfter : ∀ {s d σ′ σ″ e e′ b} → Exec1 σ s σ′ e → CondR σ′ d σ″ e′ b → CondR σ (After s d) σ″ (e ++ˡ e′) b
    cBothF : ∀ {a d σ′ e} → CondR σ a σ′ e False → CondR σ (Both a d) σ′ e False
    cBothT : ∀ {a d σ′ σ″ e e′ b} → CondR σ a σ′ e True → CondR σ′ d σ″ e′ b → CondR σ (Both a d) σ″ (e ++ˡ e′) b
    cOneT  : ∀ {a d σ′ e} → CondR σ a σ′ e True → CondR σ (OneOf a d) σ′ e True
    cOneF  : ∀ {a d σ′ σ″ e e′ b} → CondR σ a σ′ e False → CondR σ′ d σ″ e′ b → CondR σ (OneOf a d) σ″ (e ++ˡ e′) b

  -- A condition cut inside (a call its statements make).
  data CondCut (σ : St) : Cond → List Event → Set where
    kAfterIn : ∀ {s d e} → Cut1 σ s e → CondCut σ (After s d) e
    kAfter   : ∀ {s d σ′ e e′} → Exec1 σ s σ′ e → CondCut σ′ d e′ → CondCut σ (After s d) (e ++ˡ e′)
    kBothL   : ∀ {a d e} → CondCut σ a e → CondCut σ (Both a d) e
    kBothR   : ∀ {a d σ′ e e′} → CondR σ a σ′ e True → CondCut σ′ d e′ → CondCut σ (Both a d) (e ++ˡ e′)
    kOneL    : ∀ {a d e} → CondCut σ a e → CondCut σ (OneOf a d) e
    kOneR    : ∀ {a d σ′ e e′} → CondR σ a σ′ e False → CondCut σ′ d e′ → CondCut σ (OneOf a d) (e ++ˡ e′)

  -- A loop's next round decided (at its start for a while, after its
  -- body for every loop): a for's update first.
  data NextR (σ : St) : LoopKind → St → List Event → Bool → Set where
    nDo      : ∀ {c σ′ e b} → CondR σ c σ′ e b → NextR σ (DoWhile c) σ′ e b
    nForever : NextR σ Forever σ [] True
    nWhile   : ∀ {c σ′ e b} → CondR σ c σ′ e b → NextR σ (While c) σ′ e b
    nFor     : ∀ {i c u σ′ σ″ e e′ b} → Exec1 σ u σ′ e → CondR σ′ c σ″ e′ b → NextR σ (For i c u) σ″ (e ++ˡ e′) b

  data NextCut (σ : St) : LoopKind → List Event → Set where
    xDo    : ∀ {c e} → CondCut σ c e → NextCut σ (DoWhile c) e
    xWhile : ∀ {c e} → CondCut σ c e → NextCut σ (While c) e
    xForU  : ∀ {i c u e} → Cut1 σ u e → NextCut σ (For i c u) e
    xForC  : ∀ {i c u σ′ e e′} → Exec1 σ u σ′ e → CondCut σ′ c e′ → NextCut σ (For i c u) (e ++ˡ e′)

  -- (a loop's next round taken or not)
  roundOf : LoopKind → List CTree → Cont → St → Bool → CState
  roundOf lk b k σ True  = ⟨ b , Kloop lk b k , σ ⟩
  roundOf lk b k σ False = ⟨ [] , k , σ ⟩

  -- One step: what it makes seen, the state after.
  data Step : CState → List Event → CState → Set where
    sSeq     : ∀ {ss k σ} → Step ⟨ [] , Kseq ss k , σ ⟩ [] ⟨ ss , k , σ ⟩
    sSwitchE : ∀ {k σ} → Step ⟨ [] , Kswitch k , σ ⟩ [] ⟨ [] , k , σ ⟩
    sRound   : ∀ {lk b k σ σ′ e r} → NextR σ lk σ′ e r → Step ⟨ [] , Kloop lk b k , σ ⟩ e (roundOf lk b k σ′ r)
    sStmt    : ∀ {s ss k σ σ′ e} → Exec1 σ s σ′ e → Step ⟨ CStmt s ∷ ss , k , σ ⟩ e ⟨ ss , k , σ′ ⟩
    sIfT     : ∀ {c a b ss k σ σ′ e} → CondR σ c σ′ e True → Step ⟨ CIf c a b ∷ ss , k , σ ⟩ e ⟨ a , Kseq ss k , σ′ ⟩
    sIfF     : ∀ {c a b ss k σ σ′ e} → CondR σ c σ′ e False → Step ⟨ CIf c a b ∷ ss , k , σ ⟩ e ⟨ b , Kseq ss k , σ′ ⟩
    -- a do and a forever start with the body; a while with its test
    sDo      : ∀ {c b ss k σ} → Step ⟨ CLoop (DoWhile c) b ∷ ss , k , σ ⟩ [] ⟨ b , Kloop (DoWhile c) b (Kseq ss k) , σ ⟩
    sForever : ∀ {b ss k σ} → Step ⟨ CLoop Forever b ∷ ss , k , σ ⟩ [] ⟨ b , Kloop Forever b (Kseq ss k) , σ ⟩
    sWhile   : ∀ {c b ss k σ σ′ e r} → CondR σ c σ′ e r
             → Step ⟨ CLoop (While c) b ∷ ss , k , σ ⟩ e (roundOf (While c) b (Kseq ss k) σ′ r)
    -- a for: its first statement, then its test
    sFor     : ∀ {i c u b ss k σ σ′ σ″ e e′ r} → Exec1 σ i σ′ e → CondR σ′ c σ″ e′ r
             → Step ⟨ CLoop (For i c u) b ∷ ss , k , σ ⟩ (e ++ˡ e′) (roundOf (For i c u) b (Kseq ss k) σ″ r)
    sGoto    : ∀ {l ss k σ ss′ k′} → findLabel l body Kstop ≡ HP.Just (ss′ , k′) → Step ⟨ CGoto l ∷ ss , k , σ ⟩ [] ⟨ ss′ , k′ , σ ⟩
    sIfGotoT : ∀ {c l ss k σ σ′ e ss′ k′} → CondR σ c σ′ e True → findLabel l body Kstop ≡ HP.Just (ss′ , k′)
             → Step ⟨ CIfGoto c l ∷ ss , k , σ ⟩ e ⟨ ss′ , k′ , σ′ ⟩
    sIfGotoF : ∀ {c l ss k σ σ′ e} → CondR σ c σ′ e False → Step ⟨ CIfGoto c l ∷ ss , k , σ ⟩ e ⟨ ss , k , σ′ ⟩
    sBreak   : ∀ {ss k k′ σ} → breakK k ≡ HP.Just k′ → Step ⟨ CBreak ∷ ss , k , σ ⟩ [] ⟨ [] , k′ , σ ⟩
    sIfBreakT : ∀ {c ss k k′ σ σ′ e} → CondR σ c σ′ e True → breakK k ≡ HP.Just k′ → Step ⟨ CIfBreak c ∷ ss , k , σ ⟩ e ⟨ [] , k′ , σ′ ⟩
    sIfBreakF : ∀ {c ss k σ σ′ e} → CondR σ c σ′ e False → Step ⟨ CIfBreak c ∷ ss , k , σ ⟩ e ⟨ ss , k , σ′ ⟩
    sContinue : ∀ {ss k k′ σ} → contK k ≡ HP.Just k′ → Step ⟨ CContinue ∷ ss , k , σ ⟩ [] ⟨ [] , k′ , σ ⟩
    sLabel   : ∀ {l ss k σ} → Step ⟨ CLabel l ∷ ss , k , σ ⟩ [] ⟨ ss , k , σ ⟩
    -- a switch to labels: the case's target, as a goto
    sSwitch  : ∀ {x cs ss k σ v a ss′ k′} → evalS σ x ≡ just v → caseFor cs (+ v) ≡ HP.Just a → findLabel a body Kstop ≡ HP.Just (ss′ , k′)
             → Step ⟨ CSwitch x cs ∷ ss , k , σ ⟩ [] ⟨ ss′ , k′ , σ ⟩
    -- a structured switch: the arm picked and those after it, then out;
    -- no arm picked, out
    sSwitchS : ∀ {x arms ss k σ v b later} → evalS σ x ≡ just v → pickArm (+ v) arms ≡ HP.Just (b , later)
             → Step ⟨ CSwitchS x arms ∷ ss , k , σ ⟩ [] ⟨ b , Kseq later (Kswitch (Kseq ss k)) , σ ⟩
    sSwitchSN : ∀ {x arms ss k σ v} → evalS σ x ≡ just v → pickArm (+ v) arms ≡ HP.Nothing
             → Step ⟨ CSwitchS x arms ∷ ss , k , σ ⟩ [] ⟨ ss , k , σ ⟩

  -- How a state ends the run in one step: what it makes seen.
  data Stop : CState → List Event → Final → Set where
    eRet     : ∀ {xs ss k σ} → Stop ⟨ CRet xs ∷ ss , k , σ ⟩ [] (fRet xs σ)
    eRetCall : ∀ {t c args rs ss k σ σ′ e} → Exec1 σ (Call t c args rs) σ′ e
             → Stop ⟨ CRetCall (Call t c args rs) ∷ ss , k , σ ⟩ e (fRet (retArgs rs) σ′)
    -- falling off the end of the body
    eEnd     : ∀ {σ} → Stop ⟨ [] , Kstop , σ ⟩ [] (fEnd σ)
    -- a goto to no label of the body: out of the function
    eOut     : ∀ {l ss k σ} → findLabel l body Kstop ≡ HP.Nothing → Stop ⟨ CGoto l ∷ ss , k , σ ⟩ [] (fOut l σ)
    eOutIf   : ∀ {c l ss k σ σ′ e} → CondR σ c σ′ e True → findLabel l body Kstop ≡ HP.Nothing
             → Stop ⟨ CIfGoto c l ∷ ss , k , σ ⟩ e (fOut l σ′)
    eOutSw   : ∀ {x cs ss k σ v a} → evalS σ x ≡ just v → caseFor cs (+ v) ≡ HP.Just a → findLabel a body Kstop ≡ HP.Nothing
             → Stop ⟨ CSwitch x cs ∷ ss , k , σ ⟩ [] (fOut a σ)
    -- cut inside a statement: the calls before the cut seen
    kStmt    : ∀ {s ss k σ e} → Cut1 σ s e → Stop ⟨ CStmt s ∷ ss , k , σ ⟩ e fCut
    kRetCall : ∀ {s ss k σ e} → Cut1 σ s e → Stop ⟨ CRetCall s ∷ ss , k , σ ⟩ e fCut
    kIf      : ∀ {c a b ss k σ e} → CondCut σ c e → Stop ⟨ CIf c a b ∷ ss , k , σ ⟩ e fCut
    kIfGoto  : ∀ {c l ss k σ e} → CondCut σ c e → Stop ⟨ CIfGoto c l ∷ ss , k , σ ⟩ e fCut
    kIfBreak : ∀ {c ss k σ e} → CondCut σ c e → Stop ⟨ CIfBreak c ∷ ss , k , σ ⟩ e fCut
    kWhile   : ∀ {c b ss k σ e} → CondCut σ c e → Stop ⟨ CLoop (While c) b ∷ ss , k , σ ⟩ e fCut
    kForI    : ∀ {i c u b ss k σ e} → Cut1 σ i e → Stop ⟨ CLoop (For i c u) b ∷ ss , k , σ ⟩ e fCut
    kForC    : ∀ {i c u b ss k σ σ′ e e′} → Exec1 σ i σ′ e → CondCut σ′ c e′ → Stop ⟨ CLoop (For i c u) b ∷ ss , k , σ ⟩ (e ++ˡ e′) fCut
    kRound   : ∀ {lk b k σ e} → NextCut σ lk e → Stop ⟨ [] , Kloop lk b k , σ ⟩ e fCut

  -- A run from a state: cut anywhere, or steps then an end.
  data Runs : CState → List Event → Final → Set where
    rCut  : ∀ {s} → Runs s [] fCut
    rStop : ∀ {s e fin} → Stop s e fin → Runs s e fin
    rStep : ∀ {s s′ e e′ fin} → Step s e s′ → Runs s′ e′ fin → Runs s (e ++ˡ e′) fin

  -- A run of the function: from its body's start.
  RunsF : St → List Event → Final → Set
  RunsF σ e fin = Runs ⟨ body , Kstop , σ ⟩ e fin
