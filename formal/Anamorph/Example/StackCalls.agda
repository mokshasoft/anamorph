-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Example.Stack's premise of a run, through the calls: from a caller
-- outside the two functions, to `main`, to `inc`.
module Anamorph.Example.StackCalls where


open import Haskell.Data.Maybe using (isJust)
open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt; abs)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Properties using (≤ᵇ⇒≤; ≤⇒≤ᵇ) renaming (≤-trans to ℕ≤-trans)
import Data.Integer.Properties as ℤP
open import Data.Bool.Base using (T)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Lifted using (sc; io)
open import Anamorph.Example.Machine
open import Anamorph.Flow.Frame.Slots 8 True using (inside; leafT; regionAt)
open import Anamorph.Flow.Frame.Slots.Expr 7 True using (accIdx; module AccDef)
open import Anamorph.Flow.Frame.Slots.Ints 7 True using (&&-l; le-ok)
open import Anamorph.Flow.Frame.Slots.Link.Defs 7 True using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Out 7 True using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Link.Top 7 True using (module SlotsTop)
open import Anamorph.Flow.Frame.Slots.Run 7 True using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stmt 7 True using (module StmtAcc)
open import Anamorph.Flow.Frame.Slots.Types
open import Anamorph.Flow.Frame.Sp using (slotOff)
open import Anamorph.Flow.Target using (byAddr)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Sem.LinkP using (module LinkP)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (leI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Word using (mod2)

open import Anamorph.Example.Stack

module Calls (progP : List Func) (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof Pr E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof Pr E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool)
  (us16 us256 : List Block) where

  module Pm = Prem progP frOf closed push pointed own isC2
  open Pm using (module Df; module Tp; module Two)
  open Df

  module _ (lk16 : lookupM (+ 16) PP.byEntry ≡ HM.Just mainS) (lk256 : lookupM (+ 256) PP.byEntry ≡ HM.Just incS)
    (c0 : case1 0 ≡ HM.Nothing) (c16 : case1 16 ≡ HM.Just (gs16 HT., (io HT., us16))) (c256 : case1 256 ≡ HM.Just (gs256 HT., (io HT., us256))) where
    open Two lk16 lk256 us16 us256 c0 c16 c256

    module Link (progQ : List Func)
      (CallR   : ℕ → G → Site → ℕ → Conv → St → List Reg → List ℕ → St → List Reg → List ℕ → Set)
      (EntryR  : ℕ → G → St → St → Set)
      (OutR    : ℕ → G → Integer → St → St → Set)
      (RetR    : ℕ → G → List Name → St → St → Set)
      (RetFR   : ℕ → G → List Name → List Arg → St → List Arg → St → Set)
      (AfterR  : ℕ → G → Site → Conv → St → St → St → St → Set)
      (ExtTailP : ℕ → G → St → St → Set) where

      module L = LinkP cfg F RFof cfg RFof Pr E progP progQ G Site CallR EntryR OutR RetR RetFR AfterR enterG tailG Tp.RunC ExtP ExtTailP
        using (DoneP; CutP; BodyP)

      -- a function's entry stack pointer, as its state has it
      entered : ∀ {tv σ args avs σi s0} → PP.Enter tv σ args avs (Std []) σi → PP.entrySp σ args avs (Std []) ≡ s0 → Z s0 σi
      entered (_ , (ok , (_ , (_ , (h , _))))) e = trans (ModelRF.ok-range ok "sp0" 32 refl) (cong +_ (trans h e))

      -- the run premise of a run of the function found at 256, this one
      -- (by its equality with `incS`, not by `with`: that would normalise
      -- the premise)
      run256 : ∀ n {K D fl s0} → (∀ y → K y ≡ True → (65528 ℕ.≤ᵇ y) ≡ True) → fl ≡ 65528 → s0 ≡ 65528 → ∀ {f} → incS ≡ f → ∀ {σ e fin} → Z 65528 σ
             → (x : Graph.Runs cfg F (RFof 256) (PP.callsAt n 256) (fBlocks f) (fEntry f) σ e fin)
             → Tp.RunC n 256 (K , (D , (fl , s0))) (L.DoneP n 256 (K , (D , (fl , s0)))) (L.CutP n 256 (K , (D , (fl , s0)))) x × NoOut fin
      run256 n {K} {D} {fl} {s0} hK ef es refl z x = Inc.runI′ n K D hK (L.DoneP n 256 (K , (D , (fl , s0)))) (L.CutP n 256 (K , (D , (fl , s0)))) ef es z x

      body256 : ∀ n {K D fl s0} → (∀ y → K y ≡ True → (65528 ℕ.≤ᵇ y) ≡ True) → fl ≡ 65528 → s0 ≡ 65528
              → ∀ {σ e m} → Z 65528 σ → (b : PP.Body.Body (PP.callsAt n) 256 σ e m) → L.BodyP n 256 (K , (D , (fl , s0))) b
      body256 n {K} {D} hK ef es z (PP.Body.bRet h x ev)   = proj₁ (run256 n {K} {D} hK ef es (same-f lk256 h) z x)
      body256 n {K} {D} hK ef es z (PP.Body.bCut h x)      = proj₁ (run256 n {K} {D} hK ef es (same-f lk256 h) z x)
      body256 n {K} {D} hK ef es z (PP.Body.bEnd h x)      = proj₁ (run256 n {K} {D} hK ef es (same-f lk256 h) z x)
      body256 n {K} {D} hK ef es z (PP.Body.bTail h x _ _) = ⊥-elim (proj₂ (run256 n {K} {D} hK ef es (same-f lk256 h) z x))
      body256 n hK ef es z (PP.Body.bExt h X)              = no-tv lk256 h

      base256 : ∀ {σ a} → Z 65536 σ → mod2 32 (PP.callerBase σ argsC (a ∷ d8 ∷ [])) ≡ 65528
      base256 z = cong (λ b → mod2 32 (b ℤ.+ s64 d8)) z

      entry256 : ∀ {σ a} → Z 65536 σ → PP.entrySp σ argsC (a ∷ d8 ∷ []) (Std []) ≡ 65528
      entry256 z = cong (λ b → mod2 32 ((b ℤ.+ s64 d8) ℤ.- + 0)) z

      -- a call of `inc` by `main`
      done256 : ∀ n {K D fl} → (∀ y → K y ≡ False) → ∀ {a σ σ′ e} → Z 65536 σ → (d : done (PP.callsAt n 16) 256 argsC (a ∷ d8 ∷ []) (Std []) σ σ′ e)
              → L.DoneP n 16 (K , (D , (fl , 65536))) siteC d × Z 65536 σ′
      done256 ℕ.zero  hK z d        = no-tv lk256 (proj₁ d)
      done256 (suc n) hK z (inj₁ d) = no-tv lk256 (proj₁ d)
      done256 (suc n) {K} {D} hK {a} {σ} z (inj₂ (f , h , σi , Ei , σe , b , (_ , (_ , (((w , q) , _) , _))))) =
        body256 n (keeps {K} hK) (base256 {σ} {a} z) (entry256 {σ} {a} z) (entered {256} {σ} {argsC} {a ∷ d8 ∷ []} Ei (entry256 {σ} {a} z)) b , trans (q "sp0") z

      cut256 : ∀ n {K D fl} → (∀ y → K y ≡ False) → ∀ {a σ e} → Z 65536 σ → (k : cut (PP.callsAt n 16) 256 argsC (a ∷ d8 ∷ []) (Std []) σ e)
             → L.CutP n 16 (K , (D , (fl , 65536))) siteC k
      cut256 (suc n) {K} {D} hK {a} {σ} z (σi , Ei , b) =
        body256 n (keeps {K} hK) (base256 {σ} {a} z) (entry256 {σ} {a} z) (entered {256} {σ} {argsC} {a ∷ d8 ∷ []} Ei (entry256 {σ} {a} z)) b

      runM′ : ∀ n {K D fl s0} → (∀ y → K y ≡ False) → fl ≡ 65536 → s0 ≡ 65536 → ∀ {f} → mainS ≡ f → ∀ {σ e fin} → Z 65536 σ
            → (x : Graph.Runs cfg F (RFof 16) (PP.callsAt n 16) (fBlocks f) (fEntry f) σ e fin)
            → Tp.RunC n 16 (K , (D , (fl , s0))) (L.DoneP n 16 (K , (D , (fl , s0)))) (L.CutP n 16 (K , (D , (fl , s0)))) x × NoOut fin
      runM′ n {K} {D} hK refl refl refl z x =
        Main.runM n K D hK (L.DoneP n 16 (K , (D , (65536 , 65536)))) (L.CutP n 16 (K , (D , (65536 , 65536))))
          (λ z′ d → done256 n {K} {D} {65536} hK z′ d) (λ z′ k → cut256 n {K} {D} {65536} hK z′ k) refl refl z x

      body16 : ∀ n {K D fl s0} → (∀ y → K y ≡ False) → fl ≡ 65536 → s0 ≡ 65536
             → ∀ {σ e m} → Z 65536 σ → (b : PP.Body.Body (PP.callsAt n) 16 σ e m) → L.BodyP n 16 (K , (D , (fl , s0))) b
      body16 n {K} {D} hK ef es z (PP.Body.bRet h x ev)   = proj₁ (runM′ n {K} {D} hK ef es (same-f lk16 h) z x)
      body16 n {K} {D} hK ef es z (PP.Body.bCut h x)      = proj₁ (runM′ n {K} {D} hK ef es (same-f lk16 h) z x)
      body16 n {K} {D} hK ef es z (PP.Body.bEnd h x)      = proj₁ (runM′ n {K} {D} hK ef es (same-f lk16 h) z x)
      body16 n {K} {D} hK ef es z (PP.Body.bTail h x _ _) = ⊥-elim (proj₂ (runM′ n {K} {D} hK ef es (same-f lk16 h) z x))
      body16 n hK ef es z (PP.Body.bExt h X)              = no-tv lk16 h

      -- a call of `main` from outside, whatever its argument a
      module Outside (D : ℕ → Bool) (fl s0 : ℕ) (x : Site) {σ : St} (hs : regs σ "sp" ≡ + 65536) where
        g0 : G
        g0 = (λ _ → False) , (D , (fl , s0))

        none : ∀ y → (False || callPartD 0 s0 x y) ≡ False
        none y = cong (HM.maybe False (λ r1 → Df.regPartD (HT.fst r1) (HT.fst (HT.snd r1)) s0 x y)) c0

        entry16 : ∀ {a} → PP.entrySp σ (r0 ∷ []) (a ∷ []) (Std []) ≡ 65536
        entry16 = cong (λ b → mod2 32 (b ℤ.- + 0)) hs

        done16 : ∀ n {a σ′ e} (d : done (PP.callsAt (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ σ′ e) → L.DoneP (suc n) 0 g0 x {16} {r0 ∷ []} {a ∷ []} {Std []} {σ} {σ′} {e} d
        done16 n (inj₁ d) = no-tv lk16 (proj₁ d)
        done16 n {a} (inj₂ (f , h , σi , Ei , σe , b , _)) = body16 n {D = λ y → D y || callPartD 0 s0 x y} none (cong (mod2 32) hs) (entry16 {a}) (entered {16} {σ} {r0 ∷ []} {a ∷ []} Ei (entry16 {a})) b

        cut16 : ∀ n {a e} (k : cut (PP.callsAt (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ e) → L.CutP (suc n) 0 g0 x {16} {r0 ∷ []} {a ∷ []} {Std []} {σ} {e} k
        cut16 n {a} (σi , Ei , b) = body16 n {D = λ y → D y || callPartD 0 s0 x y} none (cong (mod2 32) hs) (entry16 {a}) (entered {16} {σ} {r0 ∷ []} {a ∷ []} Ei (entry16 {a})) b
