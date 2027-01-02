-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Fold, which agda2hs compiles.)
--
-- foldTemps, sound: what a function's blocks do,
-- run from a state, what foldTemps makes of them does from the same state:
-- the same calls in the same order, and it ends the same way (FMatch: at a
-- return, the same registers with the same values, agreeing on what is kept
-- at every return; else on lcAll; all of memory).
--
-- Each round is dse's statements of each block (backBlock, proved in
-- Anamorph.Flow.Live.Back), folded (Anamorph.Flow.Fold.Block); the rounds
-- compose. The premises are of the world (FoldWorld, OwnWorld: what a call
-- depends on), of the configuration (a call's results are what it changes;
-- what a return keeps), and of the statements (Good: typed, and what the
-- calls' results are), which each round keeps.
module Anamorph.Flow.Fold.Graph where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
import Haskell.Prim.Maybe as HM
open HT using () renaming (_,_ to _,ʰ_)
open import Haskell.Prim.List using () renaming (map to map′)

open import Data.List.Base using (map; foldr) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Data.Integer.Base using (+_)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.IR.Simplify using (isConst)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.Flow.Live hiding (goEnd)
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Sets using (Killed)
open import Anamorph.Flow.Live.Agree using (Agree; agree; ok₁; ok₂) renaming (same to agS; mem to agM)
open import Anamorph.Flow.Live.Parts using (FloatsOK; module PartsOK)
open import Anamorph.Flow.Live.PartOf using (used-of; module UsedFacts)
open UsedFacts using (u-ss)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Live.Back using (module Back)
open import Anamorph.Flow.Live.Dse using (module Dse; ∈-unions-map)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameOn)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Prop using (hasMem; mapStmtE)
open import Anamorph.Flow.Control using (fuelL)
open import Anamorph.Flow.Fold
open import Anamorph.Flow.Fold.Steps
open import Anamorph.Flow.Fold.Block
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there; keyed)
open import Anamorph.Prim.Names.Maps using (lookup-keyed-just; lookup-keyed; lookup-in; fmapM)
import Data.Integer.Base

module FoldGraph (fc : FoldCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile (fcLive fc)) (Wd : World) (FO : FloatsOK (fcLive fc) F) where
  private
    cfg : LiveCfg
    cfg = fcLive fc
  open RegFile RF
  open Run cfg F RF Wd
  open Graph cfg F RF Wd
  open Steps cfg F RF Wd Wd
  open FoldSteps fc F RF Wd Wd FO using (FoldWorld; fw-ok₁; fw-ok₂; fw-std; fw-std-cut; StdGives; sg-mem; sg-reg; TypedS; TypedX; facts; f-call; f-wid; same-refl)
  open FoldBlock fc F RF Wd FO
  open Back cfg F RF Wd Wd (mach F σ₀) (PartsOK.CA cfg F RF Wd Wd FO σ₀) using (used-calls; backBlock-ok; backBlock-cut)
  open Dse cfg F RF Wd Wd FO using (NextAgree; GoOK; go-ok; go-same; start-at; out-at; at-end; endOf; agree-refl)

  -- A helper with its own convention: what it gives depends on the
  -- machine's registers and memory, and of a register (it need not change
  -- any) on that register.
  record OwnWorld : Set where
    field
      ow-call : ∀ {tv gs avs ks σ₁ σ₂ σ₁′ e} → SameOn (lcAll cfg) σ₁ σ₂ → SameMem σ₁ σ₂ → Ok (regs σ₂) → done Wd tv gs avs (Own ks) σ₁ σ₁′ e
              → Σ St (λ σ₂′ → done Wd tv gs avs (Own ks) σ₂ σ₂′ e
                              × ((∀ n → regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n) × SameMem σ₁′ σ₂′))
      ow-cut  : ∀ {tv gs avs ks σ₁ σ₂ e} → SameOn (lcAll cfg) σ₁ σ₂ → SameMem σ₁ σ₂ → Ok (regs σ₂)
              → cut Wd tv gs avs (Own ks) σ₁ e → cut Wd tv gs avs (Own ks) σ₂ e
  open OwnWorld public

  -- ---------------------------------------------------------------------------
  -- The statements' premise

  -- What a call by the convention can be given as results (`lcResults`) are
  -- registers it changes, those it keeps (ks) left out: of its own target
  -- where that is an address, and of any where it is not, since a fold may
  -- put the address there. (Of each call, not of the configuration: no
  -- configuration gives results that a call changes whatever it keeps.)
  Gives : Expr → List Reg → Set
  Gives t ks = ∀ t′ L n → (isConst t ≡ True → t′ ≡ t) → n ∈N HP.map regName (lcResults cfg t′ L) → Killed cfg n (lcClobbers cfg (Std ks))

  gives-sub : ∀ r e t ks → Gives t ks → Gives (subF fc r e t) ks
  gives-sub r e t ks g = go (isConst t) refl
    where
      go : ∀ b → isConst t ≡ b → Gives (subF fc r e t) ks
      go True  c t′ L n h i = g t′ L n (λ _ → trans (h (trans (cong isConst (const-sub t c)) c)) (const-sub t c)) i
        where
          at-const : ∀ b w k → (if b then firstRead e (Const w k) else Const w k) ≡ Const w k
          at-const True  w k = refl
          at-const False w k = refl
          const-sub : ∀ t → isConst t ≡ True → subF fc r e t ≡ t
          const-sub (Const w k) _ = at-const (hasMem e) w k
      go False c t′ L n h i = g t′ L n (λ q → magic (T≢F q c)) i

  -- A call's results: their registers, by the convention, registers it
  -- changes; of a helper with its own convention, machine registers, as
  -- what it reads. And their laws (Steps' ResFacts).
  CallG : Stmt → Set
  CallG (Call t (Std ks) args was) = (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))) × (ResFacts was × Gives t ks)
  CallG (Call t (Own ks) args was) = (∀ n → n ∈N argNames t args → n ∈N lcAll cfg) × ((∀ n → n ∈N resRegs was → n ∈N lcAll cfg) × ResFacts was)
  CallG (Assign _ _)    = ⊤
  CallG (Store _ _)     = ⊤
  CallG Ret             = ⊤
  CallG (Goto _)        = ⊤
  CallG (IfGoto _ _)    = ⊤
  CallG (Switch _ _)    = ⊤
  CallG (Intrinsic _)   = ⊤
  CallG (Comment _)     = ⊤
  CallG (Todo _ _)      = ⊤

  Good : Stmt → Set
  Good s = StOK s × CallG s

  good-st : ∀ s → Good s → StOK s
  good-st s g = proj₁ g

  callg-sub : ∀ r e u → useOK fc r e u ≡ True → CallG u → CallG (mapStmtE (subF fc r e) u)
  callg-sub r e (Call g (Std ks) args was) uok (k , (rf , gv)) = k , (rf , gives-sub r e g ks gv)
  callg-sub r e (Call g (Own ks) args was) uok c = magic (T≢F (f-call (facts r e (Call g (Own ks) args was) uok)) refl)
  callg-sub r e (Assign _ _) uok c = tt
  callg-sub r e (Store _ _) uok c = tt
  callg-sub r e Ret uok c = tt
  callg-sub r e (Goto _) uok c = tt
  callg-sub r e (IfGoto _ _) uok c = tt
  callg-sub r e (Switch _ _) uok c = tt
  callg-sub r e (Intrinsic _) uok c = tt
  callg-sub r e (Comment _) uok c = tt
  callg-sub r e (Todo _ _) uok c = tt

  good-sub : ∀ r e u → e ∶ regW r → useOK fc r e u ≡ True → Good u → Good (mapStmtE (subF fc r e) u)
  good-sub r e u te uok g = stok-sub r e u te (f-wid (facts r e u uok)) (proj₁ g) , callg-sub r e u uok (proj₂ g)

  open Keep Good good-st good-sub public

  -- ---------------------------------------------------------------------------
  -- What each call reads and changes, from the world's premises

  std-or : ∀ {ks was σ₁ σ₂} → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))) → ∀ n
         → n ∈N resRegs was ⊎ CallKills (Std ks) n ⊎ regs σ₁ n ≡ regs σ₂ n → Killed cfg n (lcClobbers cfg (Std ks)) ⊎ regs σ₁ n ≡ regs σ₂ n
  std-or rk n (inj₁ r) = inj₁ (rk n r)
  std-or rk n (inj₂ (inj₁ (kills-std kd))) = inj₁ kd
  std-or rk n (inj₂ (inj₂ q)) = inj₂ q

  -- The target, read alike.
  t-at : ∀ t ks args {tv σ₁ σ₂} → evalS σ₁ t ≡ just tv → SameOn (callReads t (Std ks) args) σ₁ σ₂ → SameMem σ₁ σ₂ → evalS σ₂ t ≡ just tv
  t-at t ks args et sr sm =
    trans (sym (evalS-same t (λ n u → sr n (∈-unionˡ n (argNames t args) (callExtra cfg t args) (∈-unionˡ n (namesE t) _ u))) sm)) et

  std-give : FoldWorld → ∀ {t ks args was tv gs avs σ₁ σ₂ σ₁′ ev} → CallG (Call t (Std ks) args was) → Ok (regs σ₁) → Ok (regs σ₂)
           → done Wd tv gs avs (Std ks) σ₁ σ₁′ ev
           → Σ St (λ σ₂′ → done Wd tv gs avs (Std ks) σ₂ σ₂′ ev × StdGives ks σ₁ σ₂ σ₁′ σ₂′)
           → Σ St (λ σ₂′ → done Wd tv gs avs (Std ks) σ₂ σ₂′ ev HP.× CallGives (Std ks) was σ₁ σ₂ σ₁′ σ₂′)
  std-give W {ks = ks} {was = was} {σ₁ = σ₁} {σ₂} (rk , _) o₁ o₂ d (σ₂′ , d₂ , G) =
    σ₂′ , (d₂ ,ʰ gives-ok (sg-mem G) (fw-ok₁ W d o₁) (fw-ok₂ W d₂ o₂) (λ n q → sg-reg G n (std-or {ks} {was} {σ₁} {σ₂} rk n q)))

  std-spec : FoldWorld → ∀ t ks args was → CallG (Call t (Std ks) args was) → CallSpec t (Std ks) args was
  std-spec W t ks args was (rk , (rf , gv)) = record
    { sees  = std-sees t ks args
    ; resFacts = rf
    ; stepC = λ et sr sm o₁ o₂ d →
                std-give W {t} {ks} {args} {was} (rk , (rf , gv)) o₁ o₂ d
                  (fw-std W (t-at t ks args et sr sm) (λ n u → sr n (∈-unionʳ n (argNames t args) (callExtra cfg t args) (∈-unionˡ n (lcCallRd cfg t) (paramsRd cfg t args) u))) sm o₂ d)
    ; cutC  = λ et sr sm o₁ o₂ k →
                fw-std-cut W (t-at t ks args et sr sm) (λ n u → sr n (∈-unionʳ n (argNames t args) (callExtra cfg t args) (∈-unionˡ n (lcCallRd cfg t) (paramsRd cfg t args) u))) sm o₂ k
    }

  own-or : ∀ {ks was σ₁ σ₂} → (∀ n → n ∈N resRegs was → n ∈N lcAll cfg) → SameOn (lcAll cfg) σ₁ σ₂ → ∀ n
         → n ∈N resRegs was ⊎ CallKills (Own ks) n ⊎ regs σ₁ n ≡ regs σ₂ n → regs σ₁ n ≡ regs σ₂ n
  own-or ra sr n (inj₁ r) = sr n (ra n r)
  own-or ra sr n (inj₂ (inj₁ ()))
  own-or ra sr n (inj₂ (inj₂ q)) = q

  own-give : FoldWorld → ∀ {t ks args was tv gs avs σ₁ σ₂ σ₁′ ev} → CallG (Call t (Own ks) args was) → SameOn (lcAll cfg) σ₁ σ₂
           → Ok (regs σ₁) → Ok (regs σ₂) → done Wd tv gs avs (Own ks) σ₁ σ₁′ ev
           → Σ St (λ σ₂′ → done Wd tv gs avs (Own ks) σ₂ σ₂′ ev
                           × ((∀ n → regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n) × SameMem σ₁′ σ₂′))
           → Σ St (λ σ₂′ → done Wd tv gs avs (Own ks) σ₂ σ₂′ ev HP.× CallGives (Own ks) was σ₁ σ₂ σ₁′ σ₂′)
  own-give W {ks = ks} {was = was} {σ₁ = σ₁} {σ₂} cg sr o₁ o₂ d (σ₂′ , d₂ , (rr , rm)) =
    σ₂′ , (d₂ ,ʰ gives-ok rm (fw-ok₁ W d o₁) (fw-ok₂ W d₂ o₂) (λ n q → rr n (own-or {ks} {was} {σ₁} {σ₂} (proj₁ (proj₂ cg)) sr n q)))

  own-spec : FoldWorld → OwnWorld → ∀ t ks args was → CallG (Call t (Own ks) args was) → CallSpec t (Own ks) args was
  own-spec W OW t ks args was cg = record
    { sees  = λ n u → ∈-unionˡ n (argNames t args) _ u
    ; resFacts = proj₂ (proj₂ cg)
    ; stepC = λ et sr sm o₁ o₂ d → own-give W {t} {ks} {args} {was} cg (λ n u → sr n (∈-unionʳ n (argNames t args) _ (∈-unionˡ n (lcAll cfg) (paramsRd cfg t args) u))) o₁ o₂ d
                                      (ow-call OW (λ n u → sr n (∈-unionʳ n (argNames t args) _ (∈-unionˡ n (lcAll cfg) (paramsRd cfg t args) u))) sm o₂ d)
    ; cutC  = λ et sr sm o₁ o₂ k → ow-cut OW (λ n u → sr n (∈-unionʳ n (argNames t args) _ (∈-unionˡ n (lcAll cfg) (paramsRd cfg t args) u))) sm o₂ k
    }

  good-calls : FoldWorld → OwnWorld → ∀ s → Good s → CallsOK s
  good-calls W OW (Assign r e) g = proj₂ (proj₁ g)
  good-calls W OW (Call t (Std ks) args was) g = std-spec W t ks args was (proj₂ g)
  good-calls W OW (Call t (Own ks) args was) g = own-spec W OW t ks args was (proj₂ g)
  good-calls W OW (Store _ _) g = tt
  good-calls W OW Ret g = tt
  good-calls W OW (Goto _) g = tt
  good-calls W OW (IfGoto _ _) g = tt
  good-calls W OW (Switch _ _) g = tt
  good-calls W OW (Intrinsic _) g = tt
  good-calls W OW (Comment _) g = tt
  good-calls W OW (Todo _ _) g = tt

  all-calls : FoldWorld → OwnWorld → ∀ ss → AllP ss → AllCalls ss
  all-calls W OW []       ao = calls-[]
  all-calls W OW (s ∷ ss) ao = calls-∷ (good-calls W OW s (ao s in-here)) (all-calls W OW ss (λ x i → ao x (in-there i)))

  -- ---------------------------------------------------------------------------
  -- dse keeps the premise

  cons-P : ∀ {s ss} → Good s → AllP ss → AllP (s ∷ ss)
  cons-P g ao x in-here      = g
  cons-P g ao x (in-there i) = ao x i

  typed-assign : ∀ w x → x ∶ regW w → TypedS (Assign w x)
  typed-assign w x t y in-here = regW w , t
  typed-assign w x t y (in-there ())

  parts-good : ∀ e (qs : List (Integer HT.× Reg)) → AllCalls (map′ (partStmt cfg e) qs) → AllP (map′ (partStmt cfg e) qs)
  parts-good e []       cs = λ s ()
  parts-good e (q ∷ qs) (calls-∷ c cs) =
    cons-P ((typed-assign (HT.snd q) _ c , c) , tt) (parts-good e qs cs)

  usedIf-g : ∀ (b : Bool) {u : HM.Maybe (List Stmt)} {ss} → (if b then u else HM.Nothing) ≡ HM.Just ss → u ≡ HM.Just ss
  usedIf-g True  h = h
  usedIf-g False ()

  parts-good-of : ∀ r e L ss → e ∶ regW r → usedParts cfg r e L ≡ HM.Just ss → AllP ss
  parts-good-of r e L ss te h =
    subst AllP (sym (u-ss (used-of cfg r e L ss h)))
      (parts-good e (neededParts cfg r L) (subst AllCalls (u-ss (used-of cfg r e L ss h)) (used-calls r e L ss te h)))

  -- The results' names (their variables', f = resVar, or registers', f =
  -- resReg): of the results the configuration gives, or of those the call
  -- had.
  mutual
    res-filter : ∀ (f : Res → Reg) (p : Res → Bool) (was : List Res) n → n ∈N HP.map (λ x → regName (f x)) (filter p was) → n ∈N HP.map (λ x → regName (f x)) was
    res-filter f p []       n ()
    res-filter f p (x ∷ was) n t = res-filter2 f p x was n t (bool (p x))

    res-filter2 : ∀ (f : Res → Reg) (p : Res → Bool) x (was : List Res) n → n ∈N HP.map (λ x → regName (f x)) (filter p (x ∷ was)) → p x ≡ True ⊎ p x ≡ False
                → n ∈N HP.map (λ x → regName (f x)) (x ∷ was)
    res-filter2 f p x was n t (inj₁ pt) =
      res-cons f p x was n (∈-∷ n (regName (f x)) (HP.map (λ x → regName (f x)) (filter p was)) (subst (λ l → n ∈N HP.map (λ x → regName (f x)) l) (if-T pt) t))
    res-filter2 f p x was n t (inj₂ pf) =
      ∈-there n (regName (f x)) (HP.map (λ x → regName (f x)) was) (res-filter f p was n (subst (λ l → n ∈N HP.map (λ x → regName (f x)) l) (if-F pf) t))

    res-cons : ∀ (f : Res → Reg) (p : Res → Bool) x (was : List Res) n → n ≡ regName (f x) ⊎ n ∈N HP.map (λ x → regName (f x)) (filter p was) → n ∈N HP.map (λ x → regName (f x)) (x ∷ was)
    res-cons f p x was n (inj₁ e) = subst (λ m → m ∈N HP.map (λ x → regName (f x)) (x ∷ was)) (sym e) (∈-here (regName (f x)) (HP.map (λ x → regName (f x)) was))
    res-cons f p x was n (inj₂ i) = ∈-there n (regName (f x)) (HP.map (λ x → regName (f x)) was) (res-filter f p was n i)

  res-new2 : ∀ (f : Res → Reg) (r : Reg) (rs : List Reg) (p : Res → Bool) (was : List Res) n
           → (n ≡ regName r) ⊎ (n ∈N HP.map regName rs ⊎ n ∈N HP.map (λ x → regName (f x)) was) → n ∈N HP.map regName (r ∷ rs) ⊎ n ∈N HP.map (λ x → regName (f x)) was
  res-new2 f r rs p was n (inj₁ e) = inj₁ (subst (λ m → m ∈N HP.map regName (r ∷ rs)) (sym e) (∈-here (regName r) (HP.map regName rs)))
  res-new2 f r rs p was n (inj₂ (inj₁ i)) = inj₁ (∈-there n (regName r) (HP.map regName rs) i)
  res-new2 f r rs p was n (inj₂ (inj₂ i)) = inj₂ i

  -- (f gives a register given to itself that register: resVar or resReg.)
  mutual
    res-new : ∀ (f : Res → Reg) → (∀ r → f (MkRes r r) ≡ r) → ∀ (rs : List Reg) (p : Res → Bool) (was : List Res) n
            → n ∈N HP.map (λ x → regName (f x)) (HP.map (λ r → MkRes r r) rs ++ filter p was) → n ∈N HP.map regName rs ⊎ n ∈N HP.map (λ x → regName (f x)) was
    res-new f fr []       p was n t = inj₂ (res-filter f p was n t)
    res-new f fr (r ∷ rs) p was n t =
      res-new2 f r rs p was n (res-or f fr r rs p was n
        (∈-∷ n (regName r) (HP.map (λ x → regName (f x)) (HP.map (λ r → MkRes r r) rs ++ filter p was))
             (subst (λ m → n ∈N (regName m ∷ HP.map (λ x → regName (f x)) (HP.map (λ r → MkRes r r) rs ++ filter p was))) (fr r) t)))

    res-or : ∀ (f : Res → Reg) → (∀ r → f (MkRes r r) ≡ r) → ∀ (r : Reg) (rs : List Reg) (p : Res → Bool) (was : List Res) n
           → n ≡ regName r ⊎ n ∈N HP.map (λ x → regName (f x)) (HP.map (λ r → MkRes r r) rs ++ filter p was)
           → (n ≡ regName r) ⊎ (n ∈N HP.map regName rs ⊎ n ∈N HP.map (λ x → regName (f x)) was)
    res-or f fr r rs p was n (inj₁ e) = inj₁ e
    res-or f fr r rs p was n (inj₂ i) = inj₂ (res-new f fr rs p was n i)

  -- The configuration's results: machine registers. (That a call by the
  -- convention changes them is of each call: Gives.)
  record ResCfg : Set where
    field
      rs-own : ∀ t L n → n ∈N HP.map regName (lcResults cfg t L) → n ∈N lcAll cfg
      -- (of the register model: each register among its own overlaps and parts)
      rs-ov  : ∀ n → n ∈N lcOverlaps cfg n
      rs-pt  : ∀ n → n ∈N lcParts cfg n
      -- (and a call's results, by the convention, machine registers)
      rs-reg : ResRegsOf cfg
  open ResCfg public

  module _ (RC : ResCfg) where
    std-new : ∀ t ks L was → Gives t ks → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks)))
            → ∀ n → n ∈N HP.map regName (lcResults cfg t L) ⊎ n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))
    std-new t ks L was gv rk n (inj₁ i) = gv t L n (λ _ → refl) i
    std-new t ks L was gv rk n (inj₂ i) = rk n i

    own-new : ∀ t L was → (∀ n → n ∈N resRegs was → n ∈N lcAll cfg)
            → ∀ n → n ∈N HP.map regName (lcResults cfg t L) ⊎ n ∈N resRegs was → n ∈N lcAll cfg
    own-new t L was ra n (inj₁ i) = rs-own RC t L n i
    own-new t L was ra n (inj₂ i) = ra n i

    good-call : ∀ t c args was L → Good (Call t c args was)
              → Good (Call t c args (HP.map (λ r → MkRes r r) (lcResults cfg t L) ++ filter (keptRes cfg L) was))
    good-call t (Std ks) args was L ((ty , _) , (rk , (rf , gv))) =
      (ty , (λ n i → std-new t ks L was gv rk n (res-new resReg (λ r → refl) (lcResults cfg t L) (keptRes cfg L) was n i))) ,
      ((λ n i → std-new t ks L was gv rk n (res-new resReg (λ r → refl) (lcResults cfg t L) (keptRes cfg L) was n i))
       , (facts-new t was L (rs-ov RC) (rs-pt RC) (λ r i → fits-reg r (rs-reg RC t L r i)) rf , gv))
    good-call t (Own ks) args was L (so , (sa , (ra , rf))) =
      so , (sa , ((λ n i → own-new t L was ra n (res-new resReg (λ r → refl) (lcResults cfg t L) (keptRes cfg L) was n i))
                 , facts-new t was L (rs-ov RC) (rs-pt RC) (λ r i → fits-reg r (rs-reg RC t L r i)) rf))

    mutual
      good-all : ∀ n ss acc L → AllP ss → AllP acc → AllP (HT.fst (stepAll cfg n ss (acc ,ʰ L)))
      good-all n []       acc L ao aa = aa
      good-all n (s ∷ ss) acc L ao aa =
        good-step n s (stepAll cfg n ss (acc ,ʰ L)) (ao s in-here) (good-all n ss acc L (λ x i → ao x (in-there i)) aa)

      good-step : ∀ n s (al : List Stmt HT.× NameSet) → Good s → AllP (HT.fst al) → AllP (HT.fst (step cfg n s al))
      good-step n (Assign r e) (acc ,ʰ L) g aa = good-set n r e acc L g aa (bool (deadSet cfg L r e))
      good-step n (Call t c args was) (acc ,ʰ L) g aa = cons-P (good-call t c args was L g) aa
      good-step n (Todo x (ReadsRegs rs)) (acc ,ʰ L) g aa = cons-P g aa
      good-step n (Todo x ReadsAny) (acc ,ʰ L) g aa = cons-P g aa
      good-step n (Store a x) (acc ,ʰ L) g aa = cons-P g aa
      good-step n Ret (acc ,ʰ L) g aa = cons-P g aa
      good-step n (Goto x) (acc ,ʰ L) g aa = cons-P g aa
      good-step n (IfGoto c x) (acc ,ʰ L) g aa = cons-P g aa
      good-step n (Switch x ts) (acc ,ʰ L) g aa = cons-P g aa
      good-step n (Intrinsic x) (acc ,ʰ L) g aa = cons-P g aa
      good-step n (Comment x) (acc ,ʰ L) g aa = cons-P g aa

      good-set : ∀ n r e acc L → Good (Assign r e) → AllP acc → deadSet cfg L r e ≡ True ⊎ deadSet cfg L r e ≡ False
               → AllP (HT.fst (stepSet cfg n r e (acc ,ʰ L)))
      good-set n r e acc L g aa (inj₁ d) = subst (λ q → AllP (HT.fst q)) (sym (if-T d)) aa
      good-set n r e acc L g aa (inj₂ d) = subst (λ q → AllP (HT.fst q)) (sym (if-F d)) (good-parts n r e acc L g aa)

      good-parts : ∀ n r e acc L → Good (Assign r e) → AllP acc → AllP (HT.fst (stepParts cfg n r e (acc ,ʰ L)))
      good-parts Done     r e acc L g aa = cons-P g aa
      good-parts (More n) r e acc L g aa = good-used n r e acc L g aa (usedIf cfg r e L) refl

      good-used : ∀ n r e acc L → Good (Assign r e) → AllP acc → (m : HM.Maybe (List Stmt)) → usedIf cfg r e L ≡ m
                → AllP (HT.fst (stepUsed cfg n r e m (acc ,ʰ L)))
      good-used n r e acc L g aa HM.Nothing   h = cons-P g aa
      good-used n r e acc L g aa (HM.Just ss) h = good-all n ss acc L (parts-good-of r e L ss (proj₂ (proj₁ g)) (usedIf-g (lcDrop cfg r e) h)) aa

    -- What backBlock keeps of a block.
    good-back : ∀ E ss → AllP ss → AllP (HT.fst (backBlock cfg E ss))
    good-back E ss ao = good-all (depth cfg) ss [] (expandLive cfg E) ao (λ s ())

  -- ---------------------------------------------------------------------------
  -- How a run ends, seen alike

  data FMatch : Final → Final → Set where
    fmRet : ∀ {xs ys σ τ} → RetRel σ τ xs ys → SameOn (lcAtRet cfg []) σ τ → SameMem σ τ → FMatch (fRet xs σ) (fRet ys τ)
    fmEnd : ∀ {σ τ} → SameOn (lcAll cfg) σ τ → SameMem σ τ → FMatch (fEnd σ) (fEnd τ)
    fmOut : ∀ {a σ τ} → SameOn (lcAll cfg) σ τ → SameMem σ τ → FMatch (fOut a σ) (fOut a τ)
    fmCut : FMatch fCut fCut

  fm-refl : ∀ fin → FMatch fin fin
  fm-refl (fRet xs σ) = fmRet (refl , λ vs h → h) (λ _ _ → refl) (λ _ → refl)
  fm-refl (fEnd σ)    = fmEnd (λ _ _ → refl) (λ _ → refl)
  fm-refl (fOut a σ)  = fmOut (λ _ _ → refl) (λ _ → refl)
  fm-refl fCut        = fmCut

  fm-trans : ∀ {f₁ f₂ f₃} → FMatch f₁ f₂ → FMatch f₂ f₃ → FMatch f₁ f₃
  fm-trans (fmRet r₁ s₁ m₁) (fmRet r₂ s₂ m₂) = fmRet (ret-trans r₁ r₂) (λ n u → trans (s₁ n u) (s₂ n u)) (λ x → trans (m₁ x) (m₂ x))
  fm-trans (fmEnd s₁ m₁) (fmEnd s₂ m₂) = fmEnd (λ n u → trans (s₁ n u) (s₂ n u)) (λ x → trans (m₁ x) (m₂ x))
  fm-trans (fmOut s₁ m₁) (fmOut s₂ m₂) = fmOut (λ n u → trans (s₁ n u) (s₂ n u)) (λ x → trans (m₁ x) (m₂ x))
  fm-trans fmCut fmCut = fmCut

  record FDone (bs′ : List Block) (a : Integer) (σ : St) (e : List Event) (fin : Final) : Set where
    constructor fdone
    field
      fin′  : Final
      run′  : Runs bs′ a σ e fin′
      match : FMatch fin fin′

  record FDoneT (bs′ : List Block) (nx : Next) (σ : St) (e : List Event) (fin : Final) : Set where
    constructor fdoneT
    field
      finT   : Final
      thenT  : Then bs′ nx σ e finT
      matchT : FMatch fin finT

  -- The statements' premise, of every block.
  ProgOK : List Block → Set
  ProgOK bs = ∀ b → In b bs → AllP (bStmts b) × TermOK (bTerm b)

  -- What a return keeps: what it keeps of any return, and what its values
  -- read (Decompile.hs: keptAtRet and the registers of the values).
  record RetCfg : Set where
    field
      ret-sub   : ∀ xs n → n ∈N lcAtRet cfg [] → n ∈N lcAtRet cfg xs
      ret-names : ∀ xs n → n ∈N concatMap namesE (HP.map argVal xs) → n ∈N lcAtRet cfg xs
  open RetCfg public

  -- ---------------------------------------------------------------------------
  -- A block's pieces

  mk-stmts : ∀ a (p : List Stmt HT.× Term) → bStmts (mkBlock a p) ≡ HT.fst p
  mk-stmts a (ss ,ʰ t) = refl

  mk-term : ∀ a (p : List Stmt HT.× Term) → bTerm (mkBlock a p) ≡ HT.snd p
  mk-term a (ss ,ʰ t) = refl

  mk-start : ∀ a (p : List Stmt HT.× Term) → bStart (mkBlock a p) ≡ a
  mk-start a (ss ,ʰ t) = refl

  map-cong : ∀ {A B : Set} (f g : A → B) (xs : List A) → (∀ x → f x ≡ g x) → HP.map f xs ≡ HP.map g xs
  map-cong f g []       h = refl
  map-cong f g (x ∷ xs) h = cong₂ _∷_ (h x) (map-cong f g xs h)

  map-map′ : ∀ {A B C : Set} (g : B → C) (f : A → B) (xs : List A) → HP.map g (HP.map f xs) ≡ HP.map (λ x → g (f x)) xs
  map-map′ g f []       = refl
  map-map′ g f (x ∷ xs) = cong (g (f x) ∷_) (map-map′ g f xs)

  in-map-lift : ∀ {A B : Set} {f : A → B} {x : A} {xs : List A} {y : B} → Σ A (λ x′ → In x′ xs × (y ≡ f x′)) → Σ A (λ x′ → In x′ (x ∷ xs) × (y ≡ f x′))
  in-map-lift (x′ , i , q) = x′ , in-there i , q

  in-map-inv : ∀ {A B : Set} (f : A → B) (xs : List A) {y : B} → In y (HP.map f xs) → Σ A (λ x → In x xs × (y ≡ f x))
  in-map-inv f (x ∷ xs) in-here = x , in-here , refl
  in-map-inv f (x ∷ xs) (in-there i) = in-map-lift (in-map-inv f xs i)

  -- Where a block's end goes on to a block: one after it.
  go-in : ∀ {σ t a} → Go σ t (goTo a) → In a (succsOf t)
  go-in gFall    = in-here
  go-in gGoto    = in-here
  go-in (gIfT h) = in-here
  go-in (gIfF h) = in-there in-here
  go-in {t = TSwitch e cs} (gSw {v = v} {a = a} h k) = case-in cs (+ v) a k

  go-ret : ∀ {σ t xs} → Go σ t (goRet xs) → t ≡ TRet xs
  go-ret gRet = refl

  go-end : ∀ {σ t} → Go σ t goEnd → t ≡ TEnd
  go-end gEnd = refl

  -- ---------------------------------------------------------------------------
  -- A round, where the liveness is a solution

  module Round (W : FoldWorld) (OW : OwnWorld) (RC : ResCfg) (RT : RetCfg)
               (bs : List Block) (lv : AddrMap NameSet) (valid : validLive cfg bs lv ≡ True) (P : ProgOK bs) where
    private
      byA    = byAddr bs
      starts = startsOf cfg lv bs
      fb     = foldBlock fc byA starts lv
      bs″    = HP.map fb bs
      pe     = PartsOK.partsEquiv cfg F RF Wd Wd FO

    -- What goF gives of a block.
    gb : Block → List Stmt HT.× Term
    gb b = goF fc (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b)

    calls : ∀ b → In b bs → AllCalls (bStmts b)
    calls b i = all-calls W OW (bStmts b) (proj₁ (P b i))

    byAddr-fold : byAddr bs″ ≡ keyed bStart fb bs
    byAddr-fold =
      cong fromListM (trans (map-map′ (λ b → (bStart b ,ʰ b)) fb bs)
                            (map-cong (λ b → (bStart (fb b) ,ʰ fb b)) (λ b → (bStart b ,ʰ fb b)) bs
                                      (λ b → cong (λ k → (k ,ʰ fb b)) (mk-start (bStart b) (gb b)))))

    found″ : ∀ a b → lookupM a byA ≡ HM.Just b → lookupM a (byAddr bs″) ≡ HM.Just (fb b)
    found″ a b h = trans (cong (lookupM a) byAddr-fold) (lookup-keyed-just bStart fb a bs b h)

    missing″ : ∀ a → lookupM a byA ≡ HM.Nothing → lookupM a (byAddr bs″) ≡ HM.Nothing
    missing″ a h = trans (cong (lookupM a) byAddr-fold) (trans (lookup-keyed bStart fb a bs) (cong (fmapM fb) h))

    -- What follows a block's end, from the end folded.
    to-succ-out : ∀ {σ τ} t a → In a (succsOf t) → Agree cfg RF (outFor cfg byA starts t) σ τ → Agree cfg RF (succNeeds cfg byA starts a) σ τ
    to-succ-out (TFall n) a i ag = agree (λ m u → agS ag m (∈-unions-map (succNeeds cfg byA starts) (succsOf (TFall n)) a m i u)) (agM ag) (ok₁ ag) (ok₂ ag)
    to-succ-out (TGoto g) a i ag = agree (λ m u → agS ag m (∈-unions-map (succNeeds cfg byA starts) (succsOf (TGoto g)) a m i u)) (agM ag) (ok₁ ag) (ok₂ ag)
    to-succ-out (TIf c g n) a i ag = agree (λ m u → agS ag m (∈-unions-map (succNeeds cfg byA starts) (succsOf (TIf c g n)) a m i u)) (agM ag) (ok₁ ag) (ok₂ ag)
    to-succ-out (TSwitch x ts) a i ag = agree (λ m u → agS ag m (∈-unions-map (succNeeds cfg byA starts) (succsOf (TSwitch x ts)) a m i u)) (agM ag) (ok₁ ag) (ok₂ ag)
    to-succ-out (TRet xs) a () ag
    to-succ-out TEnd a () ag

    mutual
      fruns : ∀ {a σ₁ σ₂ e fin} → Agree cfg RF (succNeeds cfg byA starts a) σ₁ σ₂ → Runs bs a σ₁ e fin → FDone bs″ a σ₂ e fin
      fruns ag rCut = fdone fCut rCut fmCut
      fruns {a} ag (rOut h) =
        fdone _ (rOut (missing″ a h)) (out-fm (subst (λ L → Agree cfg RF L _ _) (out-at pe (rs-reg RC) bs lv valid calls a h) ag))
      fruns {a} ag (rBlock {b = b} h x g th) =
        fblock a b h (lookup-in bStart a bs b h) (ok₂ ag)
          (backBlock-ok pe (rs-reg RC) (endOf pe (rs-reg RC) bs lv valid calls b) (bStmts b) (calls b (lookup-in bStart a bs b h))
             (subst (λ L → Agree cfg RF L _ _) (start-at pe (rs-reg RC) bs lv valid calls a b h) ag) x) g th
      fruns {a} ag (rStopIn {b = b} h c) =
        fcut a b h (lookup-in bStart a bs b h) (ok₂ ag)
          (backBlock-cut pe (rs-reg RC) (endOf pe (rs-reg RC) bs lv valid calls b) (bStmts b) (calls b (lookup-in bStart a bs b h))
             (subst (λ L → Agree cfg RF L _ _) (start-at pe (rs-reg RC) bs lv valid calls a b h) ag) c)
      fruns {a} ag (rStop {b = b} h x) =
        fstop a b h (lookup-in bStart a bs b h) (ok₂ ag)
          (backBlock-ok pe (rs-reg RC) (endOf pe (rs-reg RC) bs lv valid calls b) (bStmts b) (calls b (lookup-in bStart a bs b h))
             (subst (λ L → Agree cfg RF L _ _) (start-at pe (rs-reg RC) bs lv valid calls a b h) ag) x)

      out-fm : ∀ {a σ₁ σ₂} → Agree cfg RF (lcAll cfg) σ₁ σ₂ → FMatch (fOut a σ₁) (fOut a σ₂)
      out-fm ag = fmOut (agS ag) (agM ag)

      -- The block folded: from dse's statements of it.
      fsim : ∀ {σ₂ σ₂′ e} b → In b bs → Ok (regs σ₂) → Exec σ₂ (bStmts (dseWith cfg lv b)) σ₂′ e
           → FoldR (outFor cfg byA starts (bTerm b)) σ₂ e σ₂′ (bTerm b)
               (goF fc (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b))
      fsim b i o run =
        go-sim W (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b)
          (good-back RC (endOf pe (rs-reg RC) bs lv valid calls b) (bStmts b) (proj₁ (P b i))) (proj₂ (P b i)) (same-refl o) run

      -- Cut inside a call: cut alike.
      fcut : ∀ {σ₂ e} a b → lookupM a byA ≡ HM.Just b → In b bs → Ok (regs σ₂)
           → ExecCut σ₂ (bStmts (dseWith cfg lv b)) e → FDone bs″ a σ₂ e fCut
      fcut a b h i o c =
        fdone fCut
          (rStopIn (found″ a b h)
            (subst (λ ss → ExecCut _ ss _) (sym (mk-stmts (bStart b) (gb b)))
              (go-cut W (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b)
                (good-back RC (endOf pe (rs-reg RC) bs lv valid calls b) (bStmts b) (proj₁ (P b i))) (proj₂ (P b i)) (same-refl o) c)))
          fmCut

      fstop : ∀ {σ₂ σ₁′ e} a b → lookupM a byA ≡ HM.Just b → In b bs → Ok (regs σ₂)
            → Out σ₂ (bStmts (dseWith cfg lv b)) e (expandLive cfg (endOf pe (rs-reg RC) bs lv valid calls b)) σ₁′ → FDone bs″ a σ₂ e fCut
      fstop a b h i o (out-ok σ₂′ run agr) = fstop2 a b h (fsim b i o run)

      fstop2 : ∀ {σ₂ σ₂′ e} a b → lookupM a byA ≡ HM.Just b → FoldR (outFor cfg byA starts (bTerm b)) σ₂ e σ₂′ (bTerm b) (gb b) → FDone bs″ a σ₂ e fCut
      fstop2 a b h (τ′ , x′ , R) =
        fdone fCut (rStop (found″ a b h) (subst (λ ss → Exec _ ss τ′ _) (sym (mk-stmts (bStart b) (gb b))) x′)) fmCut

      fblock : ∀ {σ₂ σ₁′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b → In b bs → Ok (regs σ₂)
             → Out σ₂ (bStmts (dseWith cfg lv b)) e (expandLive cfg (endOf pe (rs-reg RC) bs lv valid calls b)) σ₁′
             → Go σ₁′ (bTerm b) nx → Then bs nx σ₁′ e′ fin → FDone bs″ a σ₂ (e ++ˡ e′) fin
      fblock a b h i o (out-ok σ₂′ run agr) g th =
        fblock2 a b h (go-same byA starts (bTerm b) _ (at-end pe (rs-reg RC) bs lv valid calls a b h agr) g) (fsim b i o run) th

      fblock2 : ∀ {σ₂ σ₁′ σ₂′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b → GoOK byA starts (bTerm b) nx σ₁′ σ₂′
              → FoldR (outFor cfg byA starts (bTerm b)) σ₂ e σ₂′ (bTerm b) (gb b) → Then bs nx σ₁′ e′ fin → FDone bs″ a σ₂ (e ++ˡ e′) fin
      fblock2 a b h (go-ok go₂ nag) (τ′ , x′ , R) th = fblock3 a b h x′ nag (tr-ag R) go₂ (tr-go R go₂) th

      fblock3 : ∀ {σ₂ σ₁′ σ₂′ τ′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b
              → Exec σ₂ (HT.fst (goF fc (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b))) τ′ e
              → NextAgree byA starts nx σ₁′ σ₂′ → Agree cfg RF (outFor cfg byA starts (bTerm b)) σ₂′ τ′ → Go σ₂′ (bTerm b) nx
              → Σ Next (λ nx′ → Go τ′ (HT.snd (goF fc (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b))) nx′ × NextR σ₂′ τ′ nx nx′)
              → Then bs nx σ₁′ e′ fin → FDone bs″ a σ₂ (e ++ˡ e′) fin
      fblock3 a b h x′ nag ag go₂ (nx′ , go′ , nr) th =
        fblock4 a b h x′ go′ (fthen (bTerm b) nag nr ag go₂ th)

      fblock4 : ∀ {σ₂ τ′ e e′ nx′ fin} a b → lookupM a byA ≡ HM.Just b
              → Exec σ₂ (HT.fst (goF fc (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b))) τ′ e
              → Go τ′ (HT.snd (goF fc (outFor cfg byA starts (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done)) (bStmts (dseWith cfg lv b)) (bTerm b))) nx′
              → FDoneT bs″ nx′ τ′ e′ fin → FDone bs″ a σ₂ (e ++ˡ e′) fin
      fblock4 a b h x′ go′ (fdoneT finT thenT matchT) =
        fdone finT (rBlock (found″ a b h) (subst (λ ss → Exec _ ss _ _) (sym (mk-stmts (bStart b) (gb b))) x′)
                           (subst (λ t → Go _ t _) (sym (mk-term (bStart b) (gb b))) go′) thenT) matchT

      fthen : ∀ {nx nx′ σ₁ σ₂ τ e fin} t → NextAgree byA starts nx σ₁ σ₂ → NextR σ₂ τ nx nx′ → Agree cfg RF (outFor cfg byA starts t) σ₂ τ
            → Go σ₂ t nx → Then bs nx σ₁ e fin → FDoneT bs″ nx′ τ e fin
      fthen {goTo a} t nag nTo ag g (tTo r) = fthen-to (fruns (agree-trans nag (to-succ-out t a (go-in g) ag)) r)
      fthen {goRet xs} {σ₁ = σ₁} {σ₂} {τ} t nag (nRet {ys = ys} rr) ag g tRet =
        fdoneT _ tRet
          (fmRet (proj₁ rr , λ vs h → proj₂ rr vs
                    (trans (sym (evalAll-same (HP.map argVal xs) (λ n u → agS nag n (ret-names RT xs n u)) (agM nag))) h))
                 (λ n u → trans (agS nag n (ret-sub RT xs n u)) (agS (subst (λ t′ → Agree cfg RF (outFor cfg byA starts t′) σ₂ τ) (go-ret g) ag) n u))
                 (λ x → trans (agM nag x) (agM ag x)))
      fthen {goEnd} {σ₂ = σ₂} {τ} t nag nEnd ag g tEnd =
        fdoneT _ tEnd
          (fmEnd (λ n u → trans (agS nag n u) (agS (subst (λ t′ → Agree cfg RF (outFor cfg byA starts t′) σ₂ τ) (go-end g) ag) n u))
                 (λ x → trans (agM nag x) (agM ag x)))

      fthen-to : ∀ {a σ e fin} → FDone bs″ a σ e fin → FDoneT bs″ (goTo a) σ e fin
      fthen-to (fdone fin′ run′ match) = fdoneT fin′ (tTo run′) match

  -- ---------------------------------------------------------------------------
  -- Every round, and foldTemps

  module Theorem (W : FoldWorld) (OW : OwnWorld) (RC : ResCfg) (RT : RetCfg) where

    -- A round: where the liveness is no solution, the blocks as they are.
    round-by : ∀ bs lv → ProgOK bs → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → (v : Bool) → validLive cfg bs lv ≡ v
             → FDone (if v then HP.map (foldBlock fc (byAddr bs) (startsOf cfg lv bs) lv) bs else bs) a σ e fin
    round-by bs lv P {a} {σ} o r True h =
      Round.fruns W OW RC RT bs lv h P (agree-refl (succNeeds cfg (byAddr bs) (startsOf cfg lv bs) a) σ o) r
    round-by bs lv P {fin = fin} o r False h = fdone fin r (fm-refl fin)

    round-ok : ∀ bs lv → ProgOK bs → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → FDone (foldWith fc bs lv) a σ e fin
    round-ok bs lv P o r = round-by bs lv P o r (validLive cfg bs lv) refl

    -- What a round gives keeps the statements' premise.
    oks-mk : ∀ a (p : List Stmt HT.× Term) → OKs p → AllP (bStmts (mkBlock a p)) × TermOK (bTerm (mkBlock a p))
    oks-mk a (ss ,ʰ t) o = o

    prog-fb : ∀ bs lv → ProgOK bs → ∀ {b″} → Σ Block (λ b → In b bs × (b″ ≡ foldBlock fc (byAddr bs) (startsOf cfg lv bs) lv b))
            → AllP (bStmts b″) × TermOK (bTerm b″)
    prog-fb bs lv P (b , i , q) =
      subst (λ x → AllP (bStmts x) × TermOK (bTerm x)) (sym q)
        (oks-mk (bStart b)
          (goF fc (outFor cfg (byAddr bs) (startsOf cfg lv bs) (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done))
               (bStmts (dseWith cfg lv b)) (bTerm b))
          (go-oks (outFor cfg (byAddr bs) (startsOf cfg lv bs) (bTerm b)) (fuelL (bStmts (dseWith cfg lv b)) (More Done))
                  (bStmts (dseWith cfg lv b)) (bTerm b)
                  (good-back RC (findWithDefaultM emptyN (bStart b) lv) (bStmts b) (proj₁ (P b i))) (proj₂ (P b i))))

    prog-by : ∀ bs lv → ProgOK bs → (v : Bool) → validLive cfg bs lv ≡ v
            → ProgOK (if v then HP.map (foldBlock fc (byAddr bs) (startsOf cfg lv bs) lv) bs else bs)
    prog-by bs lv P True  h b″ i = prog-fb bs lv P (in-map-inv (foldBlock fc (byAddr bs) (startsOf cfg lv bs) lv) bs i)
    prog-by bs lv P False h = P

    prog-once : ∀ bs → ProgOK bs → ProgOK (foldOnce fc bs)
    prog-once bs P = prog-by bs (liveness cfg bs) P (validLive cfg bs (liveness cfg bs)) refl

    -- The rounds, one after the other.
    then-iter2 : ∀ {bs″ a σ e fin fin₁} → FMatch fin fin₁ → FDone bs″ a σ e fin₁ → FDone bs″ a σ e fin
    then-iter2 m₁ (fdone fin₂ r₂ m₂) = fdone fin₂ r₂ (fm-trans m₁ m₂)

    then-iter : ∀ {bs′ bs″ a σ e fin} → FDone bs′ a σ e fin → (∀ {fin₁} → Runs bs′ a σ e fin₁ → FDone bs″ a σ e fin₁) → FDone bs″ a σ e fin
    then-iter (fdone fin₁ r₁ m₁) k = then-iter2 m₁ (k r₁)

    mutual
      iter-ok : ∀ n bs → ProgOK bs → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → FDone (foldIter fc n bs) a σ e fin
      iter-ok Done     bs P {fin = fin} o r = fdone fin r (fm-refl fin)
      iter-ok (More n) bs P o r =
        next-ok n bs (foldOnce fc bs) (prog-once bs P) o (round-ok bs (liveness cfg bs) P o r) (bool (countS (foldOnce fc bs) < countS bs))

      next-ok : ∀ n bs next → ProgOK next → ∀ {a σ e fin} → Ok (regs σ) → FDone next a σ e fin
              → (countS next < countS bs) ≡ True ⊎ (countS next < countS bs) ≡ False → FDone (foldNext fc n bs next) a σ e fin
      next-ok n bs next Pn {a} {σ} {e} o d (inj₁ lt) =
        subst (λ q → FDone q a σ e _) (sym (if-T lt)) (then-iter d (λ r₁ → iter-ok n next Pn o r₁))
      next-ok n bs next Pn {a} {σ} {e} o d (inj₂ ge) = subst (λ q → FDone q a σ e _) (sym (if-F ge)) d

    -- foldTemps is sound: what the blocks do from a state, what foldTemps
    -- makes of them does from it, seen alike.
    foldTemps-ok : ∀ bs → ProgOK bs → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → FDone (foldTemps fc bs) a σ e fin
    foldTemps-ok bs P o r = iter-ok (fuelL (concatMap bStmts bs) (More Done)) bs P o r

-- ---------------------------------------------------------------------------
-- From the input's world to the output's

-- The blocks run in the input's world are run in the output's from the same
-- state (SameWorld: the worlds agree on a call from the same state); there
-- foldTemps is sound (in the output's world, which respects the convention:
-- FoldWorld and OwnWorld of it).
module FoldTemps (fc : FoldCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile (fcLive fc)) (Wd Wd′ : World) (FO : FloatsOK (fcLive fc) F) where
  private
    cfg : LiveCfg
    cfg = fcLive fc
  open RegFile RF
  open SameW cfg F RF Wd Wd′ using (Sm; same-ok; FinSm; SameWorld; runs-world; module SG)
  open FoldGraph fc F RF Wd′ FO using (OwnWorld; ResCfg; RetCfg; ProgOK; FDone; module Theorem)
  open FoldSteps fc F RF Wd′ Wd′ FO using (FoldWorld)

  -- How a run ends, seen alike: the same, then as foldTemps sees it.
  record FoldsTo (bs″ : List Block) (a : Integer) (σ : St) (e : List Event) (fin : Final) : Set where
    constructor folds-to
    field
      mid  : Final
      same : FinSm fin mid
      done : FDone bs″ a σ e mid

  module Sound (X : SameWorld) (W : FoldWorld) (OW : OwnWorld) (RC : ResCfg) (RT : RetCfg) where
    open Theorem W OW RC RT using (foldTemps-ok)

    fold-cont : ∀ bs → ProgOK bs → ∀ {a σ e fin} → Ok (regs σ) → Σ Final (λ f → Graph.Runs cfg F RF Wd′ bs a σ e f × FinSm fin f)
              → FoldsTo (foldTemps fc bs) a σ e fin
    fold-cont bs P o (f , r , q) = folds-to f q (foldTemps-ok bs P o r)

    -- foldTemps is sound, from the input's world to the output's.
    foldTemps-sound : ∀ bs → ProgOK bs → ∀ {a σ e fin} → Ok (regs σ) → SG.Runs bs a σ e fin → FoldsTo (foldTemps fc bs) a σ e fin
    foldTemps-sound bs P o r = fold-cont bs P o (runs-world X bs (same-ok (λ _ → refl) (λ _ → refl) o o) r)
