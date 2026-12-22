-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Linking for the passes that keep a call as it is (plan 0.16, section 3,
-- the whole program): at a call the two states are the same and so are the
-- arguments; at an entry and after a call, the same; at a return, the same
-- on what the function returns and on memory. The call rule's half of the
-- linking theorem is proved here, once (`enterR`, `leaveR`, `extR`,
-- `extTail`), so such a pass gives only its theorem for each function.
module Anamorph.Flow.Sem.SameLink where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; _<ᵇ_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; RegFile; module RegFile; Name; storeAt; storeAt-same)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Link
open import Anamorph.Flow.Sem.Graph using (module Graph; fOut)
open import Anamorph.Prim.Names using (lookupM)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

module SameLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func) where
  open RegFile RF
  module PP = Prog cfg F RF P E progP
  module PQ = Prog cfg F RF P E progQ
  open LeaveSame cfg F RF P E progP using (leave-same)

  -- The same state.
  Eqv : St → St → Set
  Eqv σ τ = (∀ n → regs σ n ≡ regs τ n) × (∀ a → bytes σ a ≡ bytes τ a)

  CallE : St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallE σ args avs τ args′ avs′ = Eqv σ τ × ((args ≡ args′) × (avs ≡ avs′))

  RetE : List Name → St → St → Set
  RetE rs σ τ = (∀ n → elem n rs ≡ True → regs σ n ≡ regs τ n) × (∀ a → bytes σ a ≡ bytes τ a)

  AfterE : St → St → St → St → Set
  AfterE σ τ σ′ τ′ = Eqv σ′ τ′

  eqv-refl : ∀ {σ} → Eqv σ σ
  eqv-refl = (λ n → refl) , (λ a → refl)

  -- -------------------------------------------------------------------------
  -- The call rule, of states the same

  mutual
    argWrites-same : ∀ args avs {ρ ρ′} → (∀ n → ρ n ≡ ρ′ n) → ∀ n → PP.argWrites args avs ρ n ≡ PP.argWrites args avs ρ′ n
    argWrites-same (g ∷ gs) (v ∷ vs) h n = aw-b (regName g == "@sp") g gs v vs h n
    argWrites-same (g ∷ gs) []       h n = h n
    argWrites-same []       _        h n = h n

    aw-b : ∀ (b : Bool) g gs v vs {ρ ρ′} → (∀ n → ρ n ≡ ρ′ n)
         → ∀ n → (if b then PP.argWrites gs vs ρ else PP.argWrites gs vs (write g v ρ)) n
                ≡ (if b then PP.argWrites gs vs ρ′ else PP.argWrites gs vs (write g v ρ′)) n
    aw-b True  g gs v vs h n = argWrites-same gs vs h n
    aw-b False g gs v vs h n = argWrites-same gs vs (λ m → local g v _ _ m (h m)) n

  callerBase-same : ∀ {σ τ} args avs → (∀ n → regs σ n ≡ regs τ n) → PP.callerBase σ args avs ≡ PP.callerBase τ args avs
  callerBase-same args avs hc =
    cong₂ (λ x y → HM.maybe x (λ d → y ℤ.+ s64 d) (depthOf args avs)) (hc (regName (pSp P))) (hc sp0Name)

  entrySp-same : ∀ {σ τ} args avs c → (∀ n → regs σ n ≡ regs τ n) → PP.entrySp σ args avs c ≡ PP.entrySp τ args avs c
  entrySp-same {σ} {τ} args avs c hc =
    cong (λ b → mod2 PP.spW (DB.if pDown P then b ℤ.- + pPush P c else b ℤ.+ + pPush P c)) (callerBase-same {σ} {τ} args avs hc)

  enterRegs-same : ∀ {σ τ} args avs c → (∀ n → regs σ n ≡ regs τ n) → ∀ n → PP.enterRegs σ args avs c n ≡ PP.enterRegs τ args avs c n
  enterRegs-same {σ} {τ} args avs c hc n =
    trans (local PP.sp0R (PP.entrySp σ args avs c) _ _ n (local (pSp P) (PP.entrySp σ args avs c) _ _ n (argWrites-same args avs hc n)))
          (cong (λ e → write PP.sp0R e (write (pSp P) e (PP.argWrites args avs (regs τ))) n) (entrySp-same {σ} {τ} args avs c hc))

  link-same : ∀ (m : HM.Maybe Reg) {ρ ρ′} v → (∀ n → ρ n ≡ ρ′ n) → ∀ n → HM.maybe ρ (λ l → write l v ρ) m n ≡ HM.maybe ρ′ (λ l → write l v ρ′) m n
  link-same HM.Nothing  v h n = h n
  link-same (HM.Just l) v h n = local l v _ _ n (h n)

  store-b : ∀ (b : Bool) w {e e′} v {μ μ′ : ℕ → ℤ} → e ≡ e′ → (∀ a → μ a ≡ μ′ a)
          → ∀ a → (DB.if b then storeAt w e v μ else μ) a ≡ (DB.if b then storeAt w e′ v μ′ else μ′) a
  store-b True  w {e} v refl hm a = storeAt-same _ _ hm w e v a
  store-b False w v refl hm a = hm a

  enter-same : ∀ tv args avs c {σ τ} → Eqv σ τ → Eqv (PP.enter tv σ args avs c) (PP.enter tv τ args avs c)
  enter-same tv args avs c {σ} {τ} (hc , hm) =
    (λ n → link-same (pLink P) (raOf E tv) (enterRegs-same {σ} {τ} args avs c hc) n) ,
    (λ a → store-b (0 <ᵇ pPush P c) (8 ℕ.* pPush P c) (raOf E tv) (entrySp-same {σ} {τ} args avs c hc) hm a)

  mutual
    setsTo-same : ∀ c xs {ρ ρ′} → (∀ n → ρ n ≡ ρ′ n) → ∀ n → PP.setsTo c xs ρ n ≡ PP.setsTo c xs ρ′ n
    setsTo-same c []                  h n = h n
    setsTo-same c ((r HT., v) ∷ rest) h n = st-b (elem (regName r) (lcClobbers cfg c)) c r v rest h n

    st-b : ∀ (b : Bool) c r v rest {ρ ρ′} → (∀ n → ρ n ≡ ρ′ n)
         → ∀ n → (if b then PP.setsTo c rest (write r v ρ) else PP.setsTo c rest ρ) n
                ≡ (if b then PP.setsTo c rest (write r v ρ′) else PP.setsTo c rest ρ′) n
    st-b True  c r v rest h n = setsTo-same c rest (λ m → local r v _ _ m (h m)) n
    st-b False c r v rest h n = setsTo-same c rest h n

  sp-same : ∀ {σ τ} → Eqv σ τ → mod2 PP.spW (PP.spOf σ) ≡ mod2 PP.spW (PP.spOf τ)
  sp-same (hc , hm) = cong (mod2 PP.spW) (hc (regName (pSp P)))

  extAt-same : ∀ c tv avs {σ τ} → Eqv σ τ → Eqv (PP.extAt c tv avs σ) (PP.extAt c tv avs τ)
  extAt-same c tv avs {σ} {τ} (hc , hm) =
    (λ n → trans (setsTo-same c (HT.fst (ext E tv avs (mod2 PP.spW (PP.spOf σ)) (bytes σ))) hc n)
                 (cong (λ xs → PP.setsTo c xs (regs τ) n)
                       (trans (cong (λ s → HT.fst (ext E tv avs s (bytes σ))) (sp-same {σ} {τ} (hc , hm))) (proj₁ (ext-cong E tv avs _ _ _ hm))))) ,
    (λ a → trans (cong (λ s → HT.snd (ext E tv avs s (bytes σ)) a) (sp-same {σ} {τ} (hc , hm))) (proj₂ (ext-cong E tv avs _ _ _ hm) a))

  -- -------------------------------------------------------------------------
  -- The premises of the linking theorem

  enterR : ∀ {tv args avs args′ avs′ c σ τ σi} → CallE σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
         → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × Eqv σi τi)
  enterR {tv} {args} {avs} {c = c} {σi = σi} (q , refl , refl) (eb , ok , eg) =
    σi , ((λ a → trans (eb a) (proj₂ (enter-same tv args avs c q) a)) , ok ,
          (λ n h → trans (eg n h) (proj₁ (enter-same tv args avs c q) n))) , eqv-refl

  leaveR : ∀ {rs args avs args′ avs′ c σ τ σe τe σ′} → CallE σ args avs τ args′ avs′ → RetE rs σe τe
         → PP.Leave c rs σ σe σ′ → Σ St (λ τ′ → PQ.Leave c rs τ τe τ′ × AfterE σ τ σ′ τ′)
  leaveR {rs} {c = c} {σ} {τ} {σe} {τe} {σ′} ((hc , hm) , _) (hr , hme) L = σ′ , leave-same {c} {rs} {σ} {τ} {σe} {τe} {σ′} hc hr hme L , eqv-refl

  extR : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallE σ args avs τ args′ avs′
       → PP.ExtDone tv args avs c σ σ′ ev → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
       → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterE σ τ σ′ τ′)
  extR {tv} {args} {avs} {c = c} {σ} {τ} {σ′} (q , refl , refl) (hn , L , ev) hq =
    σ′ , (hq , leave-same {c} {lcClobbers cfg c} {σ} {τ} {PP.extAt c tv (realArgs args avs) (PP.enter tv σ args avs c)}
                          {PP.extAt c tv (realArgs args avs) (PP.enter tv τ args avs c)} {σ′} (proj₁ q) (λ n _ → proj₁ (extAt-same c tv (realArgs args avs) (enter-same tv args avs c q)) n)
                          (proj₂ (extAt-same c tv (realArgs args avs) (enter-same tv args avs c q))) L , ev) , eqv-refl

  extTail : ∀ {tv σ τ} → Eqv σ τ → RetE (lcClobbers cfg (Std [])) (PP.extAt (Std []) tv [] σ) (PQ.extAt (Std []) tv [] τ)
  extTail {tv} q = (λ n _ → proj₁ (extAt-same (Std []) tv [] q) n) , proj₂ (extAt-same (Std []) tv [] q)

  open Link cfg F RF P E progP progQ CallE Eqv RetE AfterE public hiding (module PP; module PQ)

  -- A pass that keeps calls as they are keeps the meaning of the whole
  -- program, given its theorem for each function, that it keeps the
  -- program's functions where they are, and that a tail call returns at
  -- least what its caller returns.
  module SameTheorem
    (funs    : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Found tv f)
    (outside : ∀ tv → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing)
    (tailR   : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
             → RetE (PP.bodyRets a) σe τe → RetE (fRets f) σe τe) where
    open Theorem funs outside enterR
      (λ {rs} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′} → leaveR {rs} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′})
      extR extTail
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public
