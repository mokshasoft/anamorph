-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's first step keeps the meaning of the whole program:
-- Rets.agda's `retsAnn`
-- gives each return the function's results, each its own register. A run
-- of the blocks is a run of the blocks it makes, a return of `xs` one of
-- the results and `xs` (`ann-runs`); and what the caller is given is the
-- same, as each result written with its own value is as it was: the
-- register fits (the configuration's of its name, `own-fits`), the file
-- holds each register at its width (Ok), and none of `xs` overlaps it
-- (`annOk`'s check), so the writes of `xs` leave it (`ws-pre`). The calls
-- are kept as they are: Sem.SameLink's relations, but at a return
-- (`RetA`), one of the returns the step makes.
module Anamorph.Flow.Frame.Rets.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Maybe.Base using (just; _>>=_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Data.Sum.Base using (inj₂)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Laws using (&&-T)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there; keyed)
open import Anamorph.Prim.Names.Maps using (fmapM; lookup-keyed; lookup-keyed-just)
open import Anamorph.Flow.Target using (byAddr; lcAll; lcOverlaps; lcRegAt; LiveCfg; sameReg)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.FixCall.Sound using (sameReg-sound)
open import Anamorph.Flow.Live.Parts using (all-In)
open import Anamorph.Flow.Frame.Rets
open import Anamorph.Flow.Sem using (Floats; RegFile; module RegFile; World; St; regs; bytes; done; cut; Name)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fRet; fEnd; fOut; fCut; Next; goTo; goRet; goEnd)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Ret using (writes-or; retR-len; runs-ret)
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
import Anamorph.Flow.Sem.Link as SL
open import Anamorph.Flow.Sem.SameLink using (module SameLink)

-- ---------------------------------------------------------------------------
-- The blocks, by address, as the step makes them.

byAddr-ann : ∀ rs bs → byAddr (map (retBlock rs) bs) ≡ keyed bStart (retBlock rs) bs
byAddr-ann rs bs = cong fromListM (map-map (λ b → (bStart b HT., b)) (retBlock rs) bs)

at-ann : ∀ rs bs a → lookupM a (byAddr (map (retBlock rs) bs)) ≡ fmapM (retBlock rs) (lookupM a (byAddr bs))
at-ann rs bs a = trans (cong (lookupM a) (byAddr-ann rs bs)) (lookup-keyed bStart (retBlock rs) a bs)

at-just : ∀ rs bs a {b} → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr (map (retBlock rs) bs)) ≡ HM.Just (retBlock rs b)
at-just rs bs a h = trans (at-ann rs bs a) (cong (fmapM (retBlock rs)) h)

at-none : ∀ rs bs a → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr (map (retBlock rs) bs)) ≡ HM.Nothing
at-none rs bs a h = trans (at-ann rs bs a) (cong (fmapM (retBlock rs)) h)

-- Where a return goes, and how a run ends, as the step makes them.
annNx : List Reg → Next → Next
annNx rs (goTo a)   = goTo a
annNx rs (goRet xs) = goRet (map selfArg rs ++ xs)
annNx rs goEnd      = goEnd

annFin : List Reg → Final → Final
annFin rs (fRet xs σ) = fRet (map selfArg rs ++ xs) σ
annFin rs (fEnd σ)    = fEnd σ
annFin rs (fOut a σ)  = fOut a σ
annFin rs fCut        = fCut

-- Each run of the blocks is one of the step's, in any world.
module AnnGraph (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (rs : List Reg) where
  open Graph cfg F RF Wd

  ann-go : ∀ {σ t nx} → Go σ t nx → Go σ (retTerm rs t) (annNx rs nx)
  ann-go gRet        = gRet
  ann-go gEnd        = gEnd
  ann-go gFall       = gFall
  ann-go gGoto       = gGoto
  ann-go (gIfT h)    = gIfT h
  ann-go (gIfF h)    = gIfF h
  ann-go (gSw h c)   = gSw h c

  mutual
    ann-runs : ∀ {bs a σ e fin} → Runs bs a σ e fin → Runs (map (retBlock rs) bs) a σ e (annFin rs fin)
    ann-runs rCut                       = rCut
    ann-runs {bs} {a} (rStop h x)       = rStop (at-just rs bs a h) x
    ann-runs {bs} {a} (rStopIn h x)     = rStopIn (at-just rs bs a h) x
    ann-runs {bs} {a} (rOut h)          = rOut (at-none rs bs a h)
    ann-runs {bs} {a} (rBlock h x g t)  = rBlock (at-just rs bs a h) x (ann-go g) (ann-then t)

    ann-then : ∀ {bs nx σ e fin} → Then bs nx σ e fin → Then (map (retBlock rs) bs) (annNx rs nx) σ e (annFin rs fin)
    ann-then (tTo r) = tTo (ann-runs r)
    ann-then tRet    = tRet
    ann-then tEnd    = tEnd

-- ---------------------------------------------------------------------------
-- What the check gives.

not-T : ∀ {b : Bool} → not b ≡ True → b ≡ False
not-T {False} _ = refl

module Checked (cfg : LiveCfg) where
  own-at : ∀ (RF : RegFile cfg) r (m : HM.Maybe Reg) → lcRegAt cfg (regName r) ≡ m
         → maybe False (sameReg r) m ≡ True → RegFile.Fits RF r
  own-at RF r HM.Nothing  e ()
  own-at RF r (HM.Just q) e h =
    RegFile.fits-same RF r q (proj₁ (sameReg-sound r q h)) (proj₂ (sameReg-sound r q h))
      (RegFile.fits-reg RF q (subst (λ x → lcRegAt cfg x ≡ HM.Just q) (proj₁ (sameReg-sound r q h)) e))

  own-fits : ∀ (RF : RegFile cfg) r → ownReg cfg r ≡ True → RegFile.Fits RF r
  own-fits RF r h = own-at RF r (lcRegAt cfg (regName r)) refl h

  -- each result fits
  ann-fits : ∀ (RF : RegFile cfg) rs bs → annOk cfg rs bs ≡ True → ∀ p → In p rs → RegFile.Fits RF p
  ann-fits RF rs bs h p i = own-fits RF p (all-In (ownReg cfg) rs p (HT.fst (&&-T h)) i)

  -- none overlapped by a register a return gives already
  apart-of : ∀ rs g → apartFrom cfg rs g ≡ True → ∀ p → In p rs → regName p ∉N lcOverlaps cfg (regName g)
  apart-of rs g h p i = not-T (all-In (λ r → not (elem (regName r) (lcOverlaps cfg (regName g)))) rs p h i)

  term-apart : ∀ rs xs → termApart cfg rs (TRet xs) ≡ True → ∀ p → In p rs → ∀ g → In g (map argReg xs) → regName p ∉N lcOverlaps cfg (regName g)
  term-apart rs xs h p i g j = apart-of rs g (all-In (apartFrom cfg rs) (map argReg xs) g h j) p i

  ann-apart : ∀ rs bs → annOk cfg rs bs ≡ True → ∀ b xs → In b bs → bTerm b ≡ TRet xs
            → ∀ p → In p rs → ∀ g → In g (map argReg xs) → regName p ∉N lcOverlaps cfg (regName g)
  ann-apart rs bs h b xs i t =
    term-apart rs xs (subst (λ x → termApart cfg rs x ≡ True) t (all-In (λ b → termApart cfg rs (bTerm b)) bs b (HT.snd (&&-T {all (ownReg cfg) rs} h)) i))

-- ---------------------------------------------------------------------------
-- A register written with its own value is as it was.

module SelfWrites (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) where
  open RegFile RF
  open ProgRet cfg F RF using (retWrites; evalR)

  selfVals : (Name → ℤ) → List Reg → List ℕ
  selfVals ρ ps = map (λ p → mod2 (bits (regW p)) (ρ (regName p))) ps

  ws-ok : ∀ gs vs ρ → Ok ρ → Ok (retWrites gs vs ρ)
  ws-ok []       _        ρ o = o
  ws-ok (g ∷ gs) []       ρ o = o
  ws-ok (g ∷ gs) (v ∷ vs) ρ o = write-ok g v (retWrites gs vs ρ) (ws-ok gs vs ρ o)

  ws-frame : ∀ gs vs ρ m → (∀ g → In g gs → m ∉N lcOverlaps cfg (regName g)) → retWrites gs vs ρ m ≡ ρ m
  ws-frame []       _        ρ m h = refl
  ws-frame (g ∷ gs) []       ρ m h = refl
  ws-frame (g ∷ gs) (v ∷ vs) ρ m h =
    trans (frame g v (retWrites gs vs ρ) m (h g in-here)) (ws-frame gs vs ρ m (λ g′ i → h g′ (in-there i)))

  ws-pre : ∀ ps (xs : List Arg) vs ρ → Ok ρ → (∀ p → In p ps → Fits p)
         → (∀ p → In p ps → ∀ g → In g (map argReg xs) → regName p ∉N lcOverlaps cfg (regName g))
         → ∀ n → retWrites (map argReg (map selfArg ps ++ xs)) (selfVals ρ ps ++ vs) ρ n ≡ retWrites (map argReg xs) vs ρ n
  ws-pre []       xs vs ρ o fs ap n = refl
  ws-pre (p ∷ ps) xs vs ρ o fs ap n =
    trans (local p (mod2 (bits (regW p)) (ρ (regName p))) _ _ n
                 (ws-pre ps xs vs ρ o (λ q i → fs q (in-there i)) (λ q i → ap q (in-there i)) n))
          (write-self p (retWrites (map argReg xs) vs ρ) (mod2 (bits (regW p)) (ρ (regName p))) n
                      (ws-ok (map argReg xs) vs ρ o) (fs p in-here)
                      (cong (mod2 (bits (regW p))) (ws-frame (map argReg xs) vs ρ (regName p) (ap p in-here))))

  ev-pre : ∀ σ ps (xs : List Arg) ws → evalR σ (map argVal xs) ≡ just ws
         → evalR σ (map argVal (map selfArg ps ++ xs)) ≡ just (selfVals (regs σ) ps ++ ws)
  ev-pre σ []       xs ws h = h
  ev-pre σ (p ∷ ps) xs ws h =
    cong (λ m → m >>= λ vs → just (mod2 (bits (regW p)) (regs σ (regName p)) ∷ vs)) (ev-pre σ ps xs ws h)

-- ---------------------------------------------------------------------------
-- The whole program.

module RetsLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp)
                (progP progQ : List Func)
                (spMach : regName (pSp P) ∈N lcAll cfg)
                (spNV : pVirtual P (regName (pSp P)) ≡ False)
                (rsOf : Func → List Reg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
    using (module PP; module PQ; CallE; EqvOk; OutE; RetE; AfterE; enterR; leaveR; extR; extTail; tailE; callE-refl; endE;
           module Crossing; module OneWorld; TailSub)
  open ProgEval cfg F using (evalR)

  -- How two returns end: the second gives some registers their own
  -- values, then what the first gives; the same registers and memory
  -- otherwise.
  RetA : ℕ → List Name → List Arg → St → List Arg → St → Set
  RetA k _ xs σ xs′ τ = Σ (List Reg) (λ pre →
      (xs′ ≡ map selfArg pre ++ xs)
    × ((∀ p → In p pre → RegFile.Fits (RFof k) p)
    × ((∀ p → In p pre → ∀ g → In g (map argReg xs) → regName p ∉N lcOverlaps cfg (regName g))
    × ((∀ n → regs σ n ≡ regs τ n)
    × ((∀ a → bytes σ a ≡ bytes τ a)
    × (RegFile.Ok (RFof k) (regs τ)
    × (∀ vs → evalR σ (map argVal xs) ≡ just vs → evalR τ (map argVal xs) ≡ just vs)))))))

  retA : ∀ {tv rs xs xs′ σ τ vs} → RetA tv rs xs σ xs′ τ → evalR σ (map argVal xs) ≡ just vs
       → Σ (List ℕ) (λ vs′ → evalR τ (map argVal xs′) ≡ just vs′
                           × RetE tv rs (PP.retSt tv (map argReg xs) vs σ) (PQ.retSt tv (map argReg xs′) vs′ τ))
  retA {tv} {rs} {xs} {σ = σ} {τ} {vs} (pre , refl , fs , ap , hr , hm , ok , hv) ev =
    SelfWrites.selfVals cfg F (RFof tv) (regs τ) pre ++ vs ,
    SelfWrites.ev-pre cfg F (RFof tv) τ pre xs vs (hv vs ev) ,
    (λ n _ → trans (writes-or cfg F (RFof tv) (map argReg xs) vs (regs σ) (regs τ) n (retR-len cfg F (RFof tv) σ xs vs ev) (inj₂ (hr n)))
                   (sym (SelfWrites.ws-pre cfg F (RFof tv) pre xs vs (regs τ) ok fs ap n))) ,
    hm

  module L = SL.Link cfg F RFof P E progP progQ CallE EqvOk OutE RetE RetA AfterE

  -- the step, of a function
  annF : Func → Func
  annF f = MkFunc (fEntry f) (retsAnn cfg (rsOf f) (fBlocks f)) (fRets f)

  module OfFun (tv : ℕ) (f : Func) (n : ℕ) (cs : L.CallsSim n tv) (cc : L.CallsCut n tv) where
    open SameW cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) using (Sm; same-ok; s-regs; s-mem; s-ok₂; FinSm; fsRet; fsEnd; fsOut; fsCut; runs-world)
    open Graph cfg F (RFof tv) (PQ.callsAt n tv) using (Runs)

    evT : ∀ {σ τ} → Sm σ τ → ∀ xs vs → evalR σ (map argVal xs) ≡ just vs → evalR τ (map argVal xs) ≡ just vs
    evT q xs vs h = trans (sym (OneWorld.evR n tv cs cc q (map argVal xs))) h

    -- unchanged: no register given
    fin-same : ∀ {fin fin′} → FinSm fin fin′ → L.FinR tv (fRets f) fin fin′
    fin-same (fsRet {xs} q) = L.fr-ret ([] , refl , (λ p ()) , (λ p ()) , s-regs q , s-mem q , s-ok₂ q , evT q xs)
    fin-same (fsEnd q)      = L.fr-end
    fin-same (fsOut q)      = L.fr-out ((λ m _ _ → s-regs q m) , s-mem q)
    fin-same fsCut          = L.fr-cut

    -- the results given, the check holding
    module Given (ok : annOk cfg (rsOf f) (fBlocks f) ≡ True) where
      fin-ann : ∀ {a τ e fin fin′} → Runs (fBlocks f) a τ e fin′ → FinSm fin fin′ → L.FinR tv (fRets f) fin (annFin (rsOf f) fin′)
      fin-ann r (fsRet {xs} q) =
        L.fr-ret (rsOf f , refl , Checked.ann-fits cfg (RFof tv) (rsOf f) (fBlocks f) ok ,
                  Checked.ann-apart cfg (rsOf f) (fBlocks f) ok (proj₁ (runs-ret cfg F (RFof tv) (PQ.callsAt n tv) r)) xs
                    (proj₁ (proj₂ (runs-ret cfg F (RFof tv) (PQ.callsAt n tv) r))) (proj₂ (proj₂ (runs-ret cfg F (RFof tv) (PQ.callsAt n tv) r))) ,
                  s-regs q , s-mem q , s-ok₂ q , evT q xs)
      fin-ann r (fsEnd q) = L.fr-end
      fin-ann r (fsOut q) = L.fr-out ((λ m _ _ → s-regs q m) , s-mem q)
      fin-ann r fsCut     = L.fr-cut

      run-ann : ∀ {τ e fin} → Σ Final (λ f′ → Runs (fBlocks f) (fEntry f) τ e f′ × FinSm fin f′)
              → Σ Final (λ f′ → Runs (map (retBlock (rsOf f)) (fBlocks f)) (fEntry f) τ e f′ × L.FinR tv (fRets f) fin f′)
      run-ann (f′ , r , w) = annFin (rsOf f) f′ , AnnGraph.ann-runs cfg F (RFof tv) (PQ.callsAt n tv) (rsOf f) r , fin-ann r w

    run-same : ∀ {τ e fin} → Σ Final (λ f′ → Runs (fBlocks f) (fEntry f) τ e f′ × FinSm fin f′)
             → Σ Final (λ f′ → Runs (fBlocks f) (fEntry f) τ e f′ × L.FinR tv (fRets f) fin f′)
    run-same (f′ , r , w) = f′ , r , fin-same w

  ann-funB : ∀ tv f (b : Bool) → annOk cfg (rsOf f) (fBlocks f) ≡ b → L.FunSim tv f (MkFunc (fEntry f) (annWith b (rsOf f) (fBlocks f)) (fRets f))
  ann-funB tv f True  ok n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    OfFun.Given.run-ann tv f n cs cc ok
      (SameW.runs-world cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) (Crossing.same-world n tv cs cc) (fBlocks f)
                        (SameW.same-ok hr hm o₁ o₂) r)
  ann-funB tv f False ok n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    OfFun.run-same tv f n cs cc
      (SameW.runs-world cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) (Crossing.same-world n tv cs cc) (fBlocks f)
                        (SameW.same-ok hr hm o₁ o₂) r)

  ann-fun : ∀ tv f → L.FunSim tv f (annF f)
  ann-fun tv f = ann-funB tv f (annOk cfg (rsOf f) (fBlocks f)) refl

  -- The step of every function, of the whole program.
  module RetsWhole (pe : progQ ≡ map annF progP) (tailSub : TailSub) where
    open L.Mapped annF (λ _ → refl) pe using (found-at; outside-map)

    funs : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → L.Found tv f
    funs tv f e = L.found (annF f) (found-at tv f e) (ann-fun tv f) refl

    tailR : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
          → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
          → RetE a (PP.bodyRets a) σe τe → RetE tv (fRets f) σe τe
    tailR {n} e r (hr , hm) = (λ m i → hr m (tailSub {n} e r m i)) , hm

    open L.Theorem funs outside-map (λ {k} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} → enterR {k} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi})
      (λ {k} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′} _ → leaveR {k} {tv} {fRets f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′})
      extR extTail
      (λ {tv} {rs} {xs} {xs′} {σ} {τ} {vs} → retA {tv} {rs} {xs} {xs′} {σ} {τ} {vs}) (λ {tv} {a} {σ} {τ} {σ′} → tailE {tv} {a} {σ} {τ} {σ′})
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public

    -- one pass of the pipeline (Sem.Compose), whatever its callers
    asPass : ∀ (G : Good) (B : Back) → Pass G B (λ n k → done (PP.callsAt n k)) (λ n k → cut (PP.callsAt n k)) (λ n k → done (PQ.callsAt n k)) (λ n k → cut (PQ.callsAt n k))
    asPass G B = record { p-call = CallE ; p-after = AfterE ; p-keeps = callKeeps ; p-end = λ {k} {c} {σ} {σ′} {τ′} → endE {B} {k} {c} {σ} {σ′} {τ′} ; p-refl = λ k σ (args : List Reg) (avs : List ℕ) _ → callE-refl k σ args avs }
