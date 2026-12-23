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
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers; lcAll; lcAtRet; lcOverlaps)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Prim.Names.Maps using (fmapM)
open import Data.Nat.Base using (ℕ)
open import Anamorph.Flow.Live.Dse using (Match; mRet; mEnd; mOut; mCut)
open import Anamorph.Flow.Sem.Compose using (MemKept; Good; Pass)
open import Anamorph.Flow.Sem.Eval using (SameOn)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Sem using (done; cut; St; st; regs; bytes; Floats; RegFile; module RegFile; Name; storeAt; storeAt-same)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Link
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fRet; fEnd; fOut; fCut)
open import Anamorph.Flow.Sem.Ret using (SameLen; writes-or; retR-len; eval-world; runs-ret)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Prim.Names.Maps using (In)
open import Data.Maybe.Base using (just)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Anamorph.Prim.Names using (lookupM)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

module SameLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func)
                (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open RegFile RF
  module PP = Prog cfg F RF P E progP
  module PQ = Prog cfg F RF P E progQ
  open LeaveSame cfg F RF P E progP using (leave-same; above-same)
  open ProgRet cfg F RF using (evalR; retSt; coveredB)

  -- The same state.
  Eqv : St → St → Set
  Eqv σ τ = (∀ n → regs σ n ≡ regs τ n) × (∀ a → bytes σ a ≡ bytes τ a)

  -- The same, both states that can be, the mode registers as the
  -- convention fixes them (at an entry).
  EqvOk : St → St → Set
  EqvOk σ τ = Eqv σ τ × (Ok (regs σ) × (Ok (regs τ) × PP.ModesIn σ))

  CallE : St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallE σ args avs τ args′ avs′ = Eqv σ τ × ((args ≡ args′) × (avs ≡ avs′))

  RetE : List Name → St → St → Set
  RetE rs σ τ = (∀ n → elem n rs ≡ True → regs σ n ≡ regs τ n) × (∀ a → bytes σ a ≡ bytes τ a)

  -- How two runs end at a tail call: the same machine registers that
  -- some interface has (what a function jumped to is given: TailEnter),
  -- and memory.
  OutE : St → St → Set
  OutE σ τ = (∀ n → n ∈N lcAll cfg → pVirtual P n ≡ False → regs σ n ≡ regs τ n) × (∀ a → bytes σ a ≡ bytes τ a)

  -- Where it goes starts from the same state.
  tailE : ∀ {σ τ σ′} → OutE σ τ → PP.TailEnter σ σ′ → Σ St (λ τ′ → PQ.TailEnter τ τ′ × EqvOk σ′ τ′)
  tailE {σ} {τ} {σ′} (hr , hm) (bm , ok , hl , s0 , mi) =
    σ′ , ((λ a → trans (bm a) (hm a)) , ok , (λ n h v → trans (hl n h v) (hr n h v))
         , subst (λ v → PP.ReadsAs PP.sp0R (mod2 PP.spW v) σ′) (hr _ spMach spNV) s0 , mi)
    , ((λ _ → refl) , (λ _ → refl)) , ok , ok , mi

  AfterE : Conv → St → St → St → St → Set
  AfterE _ σ τ σ′ τ′ = Eqv σ′ τ′

  eqv-refl : ∀ {σ} → Eqv σ σ
  eqv-refl = (λ n → refl) , (λ a → refl)

  -- -------------------------------------------------------------------------
  -- The call rule, of states the same

  callerBase-same : ∀ {σ τ} args avs → (∀ n → regs σ n ≡ regs τ n) → PP.callerBase σ args avs ≡ PP.callerBase τ args avs
  callerBase-same args avs hc =
    cong₂ (λ x y → HM.maybe x (λ d → y ℤ.+ s64 d) (depthOf args avs)) (hc (regName (pSp P))) (hc sp0Name)

  entrySp-same : ∀ {σ τ} args avs c → (∀ n → regs σ n ≡ regs τ n) → PP.entrySp σ args avs c ≡ PP.entrySp τ args avs c
  entrySp-same {σ} {τ} args avs c hc =
    cong (λ b → mod2 PP.spW (DB.if pDown P then b ℤ.- + pPush P c else b ℤ.+ + pPush P c)) (callerBase-same {σ} {τ} args avs hc)

  store-b : ∀ (b : Bool) w {e e′} v {μ μ′ : ℕ → ℤ} → e ≡ e′ → (∀ a → μ a ≡ μ′ a)
          → ∀ a → (DB.if b then storeAt w e v μ else μ) a ≡ (DB.if b then storeAt w e′ v μ′ else μ′) a
  store-b True  w {e} v refl hm a = storeAt-same _ _ hm w e v a
  store-b False w v refl hm a = hm a

  enterMem-same : ∀ tv args avs c {σ τ} → Eqv σ τ → ∀ a → PP.enterMem tv σ args avs c a ≡ PP.enterMem tv τ args avs c a
  enterMem-same tv args avs c {σ} {τ} (hc , hm) a =
    store-b (0 <ᵇ pPush P c) (8 ℕ.* pPush P c) (raOf E tv) (entrySp-same {σ} {τ} args avs c hc) hm a

  sp-same : ∀ {σ τ} → Eqv σ τ → mod2 PP.spW (PP.spOf σ) ≡ mod2 PP.spW (PP.spOf τ)
  sp-same (hc , hm) = cong (mod2 PP.spW) (hc (regName (pSp P)))

  -- What an external call gives, from the same as it is given, to callers the same.
  ext-same : ∀ c tv avs {s s′ μ μ′ b b′ σc τc σ′} → s ≡ s′ → (∀ a → μ a ≡ μ′ a) → b ≡ b′ → (∀ n → regs σc n ≡ regs τc n)
           → PP.ExtLeave c (ext E tv avs s μ) b σc σ′ → PQ.ExtLeave c (ext E tv avs s′ μ′) b′ τc σ′
  ext-same c tv avs {s} {μ = μ} {μ′} {b} {b′} {σc} {τc} {σ′} refl hm hb hc (m , ok , si , ot , mi) =
    (λ a h → trans (m a (above-same {b} {b′} a (cong (mod2 PP.spW) hb) h)) (proj₂ (ext-cong E tv avs s μ μ′ hm) a)) , ok ,
    subst (λ xs → PP.SetsIn c xs σ′) (proj₁ (ext-cong E tv avs s μ μ′ hm)) si , (λ n h → trans (ot n h) (hc n)) , mi

  -- -------------------------------------------------------------------------
  -- The premises of the linking theorem

  enterR : ∀ {tv args avs args′ avs′ c σ τ σi} → CallE σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
         → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EqvOk σi τi)
  enterR {tv} {args} {avs} {c = c} {σ} {τ} {σi} ((hc , hm) , refl , refl) (eb , ok , ai , rs , r0 , li , mi) =
    σi , ((λ a → trans (eb a) (enterMem-same tv args avs c (hc , hm) a)) , ok , ai ,
          subst (λ e → PQ.ReadsAs (pSp P) e σi) (entrySp-same {σ} {τ} args avs c hc) rs ,
          subst (λ e → PQ.ReadsAs PQ.sp0R e σi) (entrySp-same {σ} {τ} args avs c hc) r0 , li , mi) , eqv-refl , ok , ok , mi

  leaveR : ∀ {rs args avs args′ avs′ c σ τ σe τe σ′} → CallE σ args avs τ args′ avs′ → RetE rs σe τe
         → PP.Leave c rs (PP.callerBase σ args avs) σ σe σ′ → Σ St (λ τ′ → PQ.Leave c rs (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterE c σ τ σ′ τ′)
  leaveR {rs} {args} {avs} {c = c} {σ} {τ} {σe} {τe} {σ′} ((hc , hm) , refl , refl) (hr , hme) L =
    σ′ , leave-same {c} {rs} {PP.callerBase σ args avs} {PQ.callerBase τ args avs} {σ} {τ} {σe} {τe} {σ′}
                    (cong (mod2 PP.spW) (callerBase-same {σ} {τ} args avs hc)) hc hr hme L , eqv-refl

  extR : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallE σ args avs τ args′ avs′
       → PP.ExtDone tv args avs c σ σ′ ev → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
       → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterE c σ τ σ′ τ′)
  extR {tv} {args} {avs} {c = c} {σ} {τ} {σ′} ((hc , hm) , refl , refl) (hn , X , ev) hq =
    σ′ , (hq , ext-same c tv (realArgs args avs) {PP.entrySp σ args avs c} {PP.entrySp τ args avs c}
                        {PP.enterMem tv σ args avs c} {PP.enterMem tv τ args avs c} {PP.callerBase σ args avs} {PQ.callerBase τ args avs} {σ} {τ} {σ′} (entrySp-same {σ} {τ} args avs c hc) (enterMem-same tv args avs c {σ} {τ} (hc , hm)) (callerBase-same {σ} {τ} args avs hc) hc X , ev) , eqv-refl

  extTail : ∀ {tv σ τ σe} → EqvOk σ τ → PP.ExtLeave (Std []) (ext E tv [] (mod2 PP.spW (PP.spOf σ)) (bytes σ)) (PP.spOf σ) σ σe
          → Σ St (λ τe → PQ.ExtLeave (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × RetE (lcClobbers cfg (Std [])) σe τe)
  extTail {tv} {σ} {τ} {σe} (q , _) X = σe , ext-same (Std []) tv [] {μ = bytes σ} {bytes τ} {PP.spOf σ} {PQ.spOf τ} {σ} {τ} {σe} (sp-same {σ} {τ} q) (λ a → proj₂ q a) (proj₁ q (regName (pSp P))) (λ n → proj₁ q n) X , (λ n _ → refl) , (λ a → refl)

  -- How two returns end: the same registers, the values the first has the
  -- second's, and at each result a register returned or the same value;
  -- the same memory.
  RetFE : List Name → List Arg → St → List Arg → St → Set
  RetFE rs xs σ xs′ τ =
    (map argReg xs ≡ map argReg xs′)
    × ((∀ vs → evalR σ (map argVal xs) ≡ just vs → evalR τ (map argVal xs′) ≡ just vs)
    × ((∀ n → elem n rs ≡ True → coveredB (map argReg xs) n ≡ True ⊎ regs σ n ≡ regs τ n)
    × (∀ a → bytes σ a ≡ bytes τ a)))

  ret-regs : ∀ (rs : List Name) (gs gs′ : List Reg) (vs : List ℕ) {σ τ : St} → gs ≡ gs′ → SameLen gs vs → (∀ n → elem n rs ≡ True → coveredB gs n ≡ True ⊎ regs σ n ≡ regs τ n)
           → ∀ n → elem n rs ≡ True → regs (retSt gs vs σ) n ≡ regs (retSt gs′ vs τ) n
  ret-regs rs gs .gs vs {σ} {τ} refl l hc n h = writes-or cfg F RF gs vs (regs σ) (regs τ) n l (hc n h)

  retR : ∀ {rs xs xs′ σ τ vs} → RetFE rs xs σ xs′ τ → evalR σ (map argVal xs) ≡ just vs
       → Σ (List ℕ) (λ vs′ → evalR τ (map argVal xs′) ≡ just vs′ × RetE rs (retSt (map argReg xs) vs σ) (retSt (map argReg xs′) vs′ τ))
  retR {rs} {xs} {xs′} {σ} {τ} {vs} (hg , hv , hc , hm) ev =
    vs , hv vs ev , ret-regs rs (map argReg xs) (map argReg xs′) vs {σ} {τ} hg (retR-len cfg F RF σ xs vs ev) hc , hm

  open Link cfg F RF P E progP progQ CallE EqvOk OutE RetE RetFE AfterE public hiding (module PP; module PQ)

  -- as the passes compose (Sem.Compose): a caller related to itself;
  -- memory after a call the same
  callE-refl : ∀ σ args avs → CallE σ args avs σ args avs
  callE-refl σ args avs = eqv-refl , refl , refl

  memE : MemKept AfterE
  memE e = proj₂ e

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
      (λ {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′} _ → leaveR {fRets f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′})
      extR extTail
      (λ {rs} {xs} {xs′} {σ} {τ} {vs} → retR {rs} {xs} {xs′} {σ} {τ} {vs}) tailE
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public

    -- one pass of the pipeline (Sem.Compose), whatever its callers
    asPass : ∀ (G : Good) → Pass G (λ n → done (PP.callsAt n)) (λ n → cut (PP.callsAt n)) (λ n → done (PQ.callsAt n)) (λ n → cut (PQ.callsAt n))
    asPass G = record { p-call = CallE ; p-after = AfterE ; p-keeps = callKeeps ; p-mem = λ {c} {σ} {τ} {σ′} {τ′} → memE {c} {σ} {τ} {σ′} {τ′} ; p-refl = λ σ (args : List Reg) (avs : List ℕ) _ → callE-refl σ args avs }

  -- -------------------------------------------------------------------------
  -- The crossing a pass proved in one world needs: calls that keep the
  -- relations, at depth n, take a run of the input's world to one of the
  -- output's (Sem.Same).

  module Crossing (n : ℕ) (cs : CallsSim n) (cc : CallsCut n) where
    open SameW cfg F RF (PP.callsAt n) (PQ.callsAt n) using (SameWorld; Sm; same-ok; s-regs; s-mem; s-ok₁; s-ok₂)
    module OkP = ProgOk cfg F RF P E progP
    module OkQ = ProgOk cfg F RF P E progQ

    step-sm : ∀ {tv gs avs c σ τ σ′ ev} → done (PP.callsAt n) tv gs avs c σ σ′ ev
            → Σ St (λ τ′ → done (PQ.callsAt n) tv gs avs c τ τ′ ev × AfterE c σ τ σ′ τ′)
            → Σ St (λ τ′ → done (PQ.callsAt n) tv gs avs c τ τ′ ev × Sm σ′ τ′)
    step-sm d (τ′ , d′ , (hr , hm)) = τ′ , d′ , same-ok hr hm (OkP.done-ok n d) (OkQ.done-ok n d′)

    same-world : SameWorld
    same-world = record
      { w-step = λ {tv} {gs} {avs} {c} {σ} {τ} {σ′} {ev} q d →
          step-sm {tv} {gs} {avs} {c} {σ} {τ} {σ′} {ev} d (cs {tv} {gs} {avs} {gs} {avs} {c} {σ} {τ} {σ′} {ev} ((s-regs q , s-mem q) , refl , refl) d)
      ; w-cut  = λ {tv} {gs} {avs} {c} {σ} {τ} {ev} q k → cc {tv} {gs} {avs} {gs} {avs} {c} {σ} {τ} {ev} ((s-regs q , s-mem q) , refl , refl) k }

  -- -------------------------------------------------------------------------
  -- A pass proved in one world, for one function: a theorem that takes a
  -- run of the function's blocks to one of its output's, in any program's
  -- calls, gives linking's theorem (the same entry and returns).

  module OneWorld (n : ℕ) (cs : CallsSim n) (cc : CallsCut n) where
    open SameW cfg F RF (PP.callsAt n) (PQ.callsAt n) using (Sm; same-ok; s-regs; s-mem; s-ok₁; s-ok₂; FinSm; fsRet; fsEnd; fsOut; fsCut; runs-world)

    evR : ∀ {σ τ} → Sm σ τ → ∀ es → evalR σ es ≡ evalR τ es
    evR {σ} {τ} q es = trans (sym (eval-world cfg F RF (PP.callsAt n) σ es)) (trans (SameW.evs-same cfg F RF (PP.callsAt n) (PQ.callsAt n) q es) (eval-world cfg F RF (PP.callsAt n) τ es))

    fin-r : ∀ {rs fin fin′} → FinSm fin fin′ → FinR rs fin fin′
    fin-r (fsRet {xs} q) = fr-ret (refl , (λ vs h → trans (sym (evR q (map argVal xs))) h) , (λ m _ → inj₂ (s-regs q m)) , s-mem q)
    fin-r (fsEnd q) = fr-end
    fin-r (fsOut q) = fr-out ((λ m _ _ → s-regs q m) , s-mem q)
    fin-r fsCut     = fr-cut

    ow-run : ∀ f bs′ {τ e fin} → Ok (regs τ)
           → (∀ {τ e fin} → Ok (regs τ) → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e fin
                                         → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e fin)
           → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e f′ × FinSm fin f′)
           → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e f′ × FinR (fRets f) fin f′)
    ow-run f bs′ o thm (f′ , r , w) = f′ , thm o r , fin-r w

  one-world : ∀ f bs′
            → (∀ n {τ e fin} → Ok (regs τ) → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e fin
                                           → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e fin)
            → FunSim f (MkFunc (fEntry f) bs′ (fRets f))
  one-world f bs′ thm n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    OneWorld.ow-run n cs cc f bs′ o₂ (thm n)
      (SameW.runs-world cfg F RF (PP.callsAt n) (PQ.callsAt n) (Crossing.same-world n cs cc) (fBlocks f)
                        (SameW.same-ok hr hm o₁ o₂) r)

  -- -------------------------------------------------------------------------
  -- A pass proved in one world up to what is live (Live.Dse's Match), for
  -- one function: given check (1), that its returns keep its results.

  -- Check (1): every return of the function writes each of its results.
  RetCov : Func → Term → Set
  RetCov f (TRet xs) = ∀ n → elem n (fRets f) ≡ True → coveredB (map argReg xs) n ≡ True
  RetCov f _         = ⊤

  RetsKept : Func → Set
  RetsKept f = ∀ b → In b (fBlocks f) → RetCov f (bTerm b)

  FinCov : List Name → Final → Set
  FinCov rs (fRet xs σ) = ∀ n → elem n rs ≡ True → coveredB (map argReg xs) n ≡ True
  FinCov rs _           = ⊤

  kept-ret : ∀ f {xs σ} → RetsKept f → Σ Block (λ b → In b (fBlocks f) × (bTerm b ≡ TRet xs)) → FinCov (fRets f) (fRet xs σ)
  kept-ret f K (b , i , eq) = subst (RetCov f) eq (K b i)

  kept-fin : ∀ n f {σ e fin} → RetsKept f → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e fin → FinCov (fRets f) fin
  kept-fin n f {fin = fRet xs σ′} K r = kept-ret f {xs} {σ′} K (runs-ret cfg F RF (PP.callsAt n) r)
  kept-fin n f {fin = fEnd σ′}    K r = tt
  kept-fin n f {fin = fOut a σ′}  K r = tt
  kept-fin n f {fin = fCut}       K r = tt

  -- (the configuration's: what a return's values read it keeps)
  RetNamesOf : LiveCfg → Set
  RetNamesOf cfgM = ∀ xs n → n ∈N concatMap namesE (map argVal xs) → n ∈N lcAtRet cfgM xs

  RetNames : Set
  RetNames = RetNamesOf cfg

  -- Match of an analysis's own configuration (cfgM): what it keeps at a
  -- return is what the return reads, and at a jump out at least the
  -- program's machine registers.
  module MatchWorld (n : ℕ) (cs : CallsSim n) (cc : CallsCut n) (f : Func) (cfgM : LiveCfg) (RN : RetNamesOf cfgM)
                    (allM : ∀ m → m ∈N lcAll cfg → m ∈N lcAll cfgM) where
    open SameW cfg F RF (PP.callsAt n) (PQ.callsAt n) using (Sm; s-regs; s-mem; FinSm; fsRet; fsEnd; fsOut; fsCut; evs-same)
    open Steps cfg F RF (PQ.callsAt n) (PQ.callsAt n) using (evalAll-same)

    evR : ∀ {σ τ} → Sm σ τ → ∀ es → evalR σ es ≡ evalR τ es
    evR {σ} {τ} q es = trans (sym (eval-world cfg F RF (PP.callsAt n) σ es)) (trans (evs-same q es) (eval-world cfg F RF (PP.callsAt n) τ es))

    evM : ∀ {xs σ τ} → SameOn (lcAtRet cfgM xs) σ τ → (∀ a → bytes σ a ≡ bytes τ a) → evalR σ (map argVal xs) ≡ evalR τ (map argVal xs)
    evM {xs} {σ} {τ} hr hm =
      trans (sym (eval-world cfg F RF (PQ.callsAt n) σ (map argVal xs)))
            (trans (evalAll-same (map argVal xs) (λ m h → hr m (RN xs m h)) hm) (eval-world cfg F RF (PQ.callsAt n) τ (map argVal xs)))

    fin-m : ∀ {fin mid fin′} → FinCov (fRets f) fin → FinSm fin mid → Match cfgM mid fin′ → FinR (fRets f) fin fin′
    fin-m c (fsRet {xs} q) (mRet hr hm) =
      fr-ret (refl , (λ vs h → trans (sym (evM {xs} hr hm)) (trans (sym (evR q (map argVal xs))) h)) , (λ m h → inj₁ (c m h)) , (λ a → trans (s-mem q a) (hm a)))
    fin-m c (fsEnd q)      (mEnd hr hm) = fr-end
    fin-m c (fsOut q)      (mOut hr hm) = fr-out ((λ m h _ → trans (s-regs q m) (hr m (allM m h))) , (λ a → trans (s-mem q a) (hm a)))
    fin-m c fsCut          mCut         = fr-cut

    mw-fin : ∀ bs′ {τ e fin mid} → FinCov (fRets f) fin → FinSm fin mid
           → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e fin′ × Match cfgM mid fin′)
           → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e f′ × FinR (fRets f) fin f′)
    mw-fin bs′ c w (fin′ , r′ , m) = fin′ , r′ , fin-m c w m

    mw-run : ∀ bs′ {τ e fin} → Ok (regs τ) → FinCov (fRets f) fin
           → (∀ {τ e fin} → Ok (regs τ) → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e fin
                                         → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e fin′ × Match cfgM fin fin′))
           → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e f′ × FinSm fin f′)
           → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e f′ × FinR (fRets f) fin f′)
    mw-run bs′ o c thm (mid , r , w) = mw-fin bs′ c w (thm o r)

  match-worldOf : ∀ f bs′ (cfgM : LiveCfg) → RetsKept f → RetNamesOf cfgM → (∀ m → m ∈N lcAll cfg → m ∈N lcAll cfgM)
                → (∀ n {τ e fin} → Ok (regs τ) → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e fin
                                               → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e fin′ × Match cfgM fin fin′))
                → FunSim f (MkFunc (fEntry f) bs′ (fRets f))
  match-worldOf f bs′ cfgM K RN allM thm n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    MatchWorld.mw-run n cs cc f cfgM RN allM bs′ o₂ (kept-fin n f K r) (thm n)
      (SameW.runs-world cfg F RF (PP.callsAt n) (PQ.callsAt n) (Crossing.same-world n cs cc) (fBlocks f)
                        (SameW.same-ok hr hm o₁ o₂) r)

  match-world : ∀ f bs′ → RetsKept f → RetNames
              → (∀ n {τ e fin} → Ok (regs τ) → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e fin
                                             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ (fEntry f) τ e fin′ × Match cfg fin fin′))
              → FunSim f (MkFunc (fEntry f) bs′ (fRets f))
  match-world f bs′ K RN thm = match-worldOf f bs′ cfg K RN (λ m h → h) thm

  -- -------------------------------------------------------------------------
  -- A pass of each function, keeping its entry and returns, for the whole
  -- program: its theorem of each function, and what a tail call returns.

  -- a tail call returns at least what its caller returns (checked)
  TailSub : Set
  TailSub = ∀ {n tv f σ e a σ1} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
          → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
          → ∀ (m : Name) → elem m (fRets f) ≡ True → elem m (PP.bodyRets a) ≡ True

  module MappedWhole (h : Func → Func) (h-entry : ∀ f → fEntry (h f) ≡ fEntry f) (h-rets : ∀ f → fRets (h f) ≡ fRets f)
                     (prog-eq : progQ ≡ map h progP) (tailSub : TailSub) where
    open Mapped h h-entry prog-eq public

    -- what calls give a function's returns, of the output's functions: the input's
    inv-rets : ∀ (m : HM.Maybe Func) {g} → fmapM h m ≡ HM.Just g → Σ Func (λ f → (m ≡ HM.Just f) × (fRets g ≡ fRets f))
    inv-rets (HM.Just f) refl = f , refl , h-rets f
    inv-rets HM.Nothing ()

    RetsClosed : List Func → Set
    RetsClosed prog = ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RF P E prog) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
                    → (elem n (fRets f) || PQ.clobB c n) ≡ (elem m (fRets f) || PQ.clobB c m)

    rq2 : ∀ (rc : RetsClosed progP) tv g c n m → m ∈N lcOverlaps cfg n
        → Σ Func (λ f → (lookupM (+ tv) PP.byEntry ≡ HM.Just f) × (fRets g ≡ fRets f))
        → (elem n (fRets g) || PQ.clobB c n) ≡ (elem m (fRets g) || PQ.clobB c m)
    rq2 rc tv g c n m o (f , e , r) = subst (λ (rs : List Name) → (elem n rs || PQ.clobB c n) ≡ (elem m rs || PQ.clobB c m)) (sym r) (rc tv f c e n m o)

    retsQ : RetsClosed progP → RetsClosed progQ
    retsQ rc tv g c e n m o = rq2 rc tv g c n m o (inv-rets (lookupM (+ tv) PP.byEntry) (trans (sym (lookup-map (+ tv))) e))

    -- liveness's premise of a function's calls, in the output program, from
    -- the configuration's facts (Sem.CallSpecs)
    module Calls
      (okMix : ∀ (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
             → Ok ρ₁ → Ok ρ₂ → Ok (λ m → DB.if S m then ρ₁ m else ρ₂ m))
      (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → PQ.clobB c n ≡ PQ.clobB c m)
      (retsClosed : RetsClosed progP)
      (modesClob : ∀ c r v → In (r HT., v) (pModes P) → PQ.clobB c (regName r) ≡ True) where
      CallFactsAt : ℕ → Stmt → Set
      CallFactsAt n s = CallSpecOf.CallFacts cfg F RF P E progQ okMix clobClosed (retsQ retsClosed) modesClob
                          cfg RF (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) n s

      allCalls : ∀ n ss → (∀ s → In s ss → CallFactsAt n s) → Steps.AllCalls cfg F RF (PQ.callsAt n) (PQ.callsAt n) ss
      allCalls n ss fs = CallSpecOf.all-calls cfg F RF P E progQ okMix clobClosed (retsQ retsClosed) modesClob
                           cfg RF (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) n ss fs

    module Whole (sim : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → FunSim f (h f)) where
      funs : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Found tv f
      funs tv f e = found (h f) (found-at tv f e) (sim tv f e) (h-rets f)

      tailR : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
            → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
            → RetE (PP.bodyRets a) σe τe → RetE (fRets f) σe τe
      tailR {n} e r (hr , hm) = (λ m i → hr m (tailSub {n} e r m i)) , hm

      open SameTheorem funs outside-map
        (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public
