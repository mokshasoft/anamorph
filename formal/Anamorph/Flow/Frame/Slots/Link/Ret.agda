-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): a return (retR). The output's
-- values are the input's (its leaf slots' too, of a function of (1)); the
-- registers it returns the input's but on slot names (a leaf's register
-- is one: leavesOk), memory alike outside its regions.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Ret (cp : ℕ) (dn : Bool) where


open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; all; List; []; _∷_; _++_; Integer; String; iFoldableList; if_then_else_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (isJust)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Word using (mod2)
open import Anamorph.Prim using (leI; ltI; addI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (St; regs; bytes; Floats; RegFile)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module SRDef)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleE)
open import Anamorph.Flow.Sem.Prog using (realArgs; ext)
open import Anamorph.Flow.Sem using (callGs; callGv; module Results)
open import Anamorph.Prim.Names.Maps using (In; lookup-in)
open import Data.Maybe.Base using (just)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Flow.Live using (lcOverlaps; lcSigs; lcClobbers)
open import Anamorph.Flow.FixCall using (params; isSlot; nameOff)
open import Anamorph.Flow.Sem using (sigAt; done; cut; module Run; module RunCore; World)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fOut; fRet; fEnd; fCut; goTo)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (nB; &&-l; &&-r; all-in; bits-nB)
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; regB<)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN; sumB-lt)
open import Haskell.Prim using (magic)
open import Anamorph.Prim.Names.Laws using (eqS; neqS)
open import Anamorph.IR.Typing using (bits)
open import Data.Sum.Base using (_⊎_)
open import Anamorph.Flow.Sem.Params using (ParamOf; callRegs-in)
open import Anamorph.Prim.Names.Maps using (in-here; in-there)
open import Anamorph.Flow.Frame.Slots.Check cp dn using (nsp-of; gpos-of; uniq-of; module At)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (accIdx)
open import Anamorph.Flow.Frame.Slots.Run cp dn using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleP; module Keep; module StaleS)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; subst₂; sym; trans; cong; cong₂)
open import Anamorph.Flow.Sem.Prog using () renaming (depthOf to depthP)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-pt; push-pt; ps-hb; push-hb)
open import Anamorph.Flow.Sem using (storeAt; st)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (rw-b; module SlotsSound)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem using (mach; Event; ECall; Name)
open import Data.Maybe.Base using (_>>=_)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module Syn)
open import Anamorph.Flow.Sem.LinkP using (module LinkP)

open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Agda.Builtin.String using (primStringToList)

open import Anamorph.Flow.Frame.Slots.Link.Args cp using (NoSpL; depth-call; noff-nsp; nslot-nsp)
open import Anamorph.Flow.Sem using (callRegs; callVals)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Sem.Prog using (s64)
open import Data.Maybe.Base using (Maybe; nothing)
open import Haskell.Prim using (magic)
open import Anamorph.Flow.Frame.Sp using (constOf; scSp)
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI; signedOf)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; signedI-okW)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Prim using (eqI; subI; pow2)
open import Anamorph.Flow.Sem using (paramVal)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (depth-skip; depth-slot; sl-map)
open import Data.Integer.Solver using (module +-*-Solver)
open import Anamorph.Word using (add)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ)
open import Anamorph.Flow.Frame.Slots.Link.Mem cp dn using (store-load)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (psm-miss)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (in-upTo; idx-nB)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (ldF; low64)
open import Data.List.Base using (upTo)
open import Data.Maybe.Base using () renaming (maybe′ to maybeD)
import Data.Maybe.Base as DM
open import Relation.Nullary using (Dec; yes; no)
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn using (inS-bounds; inS-back; out-of; any-in; any-intro; le-T; lt-T; tf; null-nil; app-nil; and-T2; and-TT; isJ-F; ra-none; d-of; d-pos; d-lim; od-eq; o-eq; eP-lim; disj; bits≤64; nB≤64)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (le-ok; lt-ok; bytes-nat; sub-nat)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (push-miss)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (module SRDef)
open import Data.Nat.DivMod using (m*n/n≡m)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (sr-all; sv-all; hl-app; slotRegs-app; slotVals-app; slot-len; noff-slot; nslot-noff; or-lF; or-rF)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-app; ps-skip)
open import Anamorph.Flow.Sem using (slotRegs; slotVals)

open import Anamorph.Flow.Sem using (st)
-- (dup import of Anamorph.Flow.Frame.Slots.Enter removed)
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn using (T→≡; out-in-F; ra-nothing; in-in-T; ra-just; any-none; any-F-all; not-F; inSlot-F; off-j; and-Fl)
open import Anamorph.Flow.Frame.Slots.Link.Ent1 cp dn using (module SlotsEnt1)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (or-T)
-- (dup import of Anamorph.Flow.Frame.Slots.Enter removed)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (apart-ok)
open import Anamorph.Flow.Frame.Slots.Region cp using (sumB-cong)
open import Anamorph.Prim.Names.Laws using (eqS-refl)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)


module SlotsRet (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  -- Frame.hs's choice: the regions and lists of each function it puts
  -- in case 1 (the program's checks passed: callerSlotsOk)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  -- every function closed (Program.hs: step 3 only where closedOk passes
  -- for all of them)
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  -- the program check's inputs (Program.hs: linkOk of each function of
  -- (1)): the convention's push, the functions a call through a pointer
  -- may reach, each one's own slots, and which are of (2)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where


  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2

  module RetP (slotOv : ∀ s n → isSlot s ≡ True → isSlot n ≡ False → n ∉N lcOverlaps cfg s) where

    RW : ℕ → List Reg → List ℕ → (Name → ℤ) → (Name → ℤ)
    RW k = ProgRet.retWrites cfg F (RFof k)

    -- (a return's writes: pointwise, well formed, apart from what they reach)
    rw-loc : ∀ k gs vs ρ ρ′ n → ρ n ≡ ρ′ n → RW k gs vs ρ n ≡ RW k gs vs ρ′ n
    rw-loc k []       vs       ρ ρ′ n h = h
    rw-loc k (r ∷ rs) []       ρ ρ′ n h = h
    rw-loc k (r ∷ rs) (v ∷ vs) ρ ρ′ n h = RegFile.local (RFof k) r v _ _ n (rw-loc k rs vs ρ ρ′ n h)

    rw-ok : ∀ k gs vs ρ → RegFile.Ok (RFof k) ρ → RegFile.Ok (RFof k) (RW k gs vs ρ)
    rw-ok k []       vs       ρ h = h
    rw-ok k (r ∷ rs) []       ρ h = h
    rw-ok k (r ∷ rs) (v ∷ vs) ρ h = RegFile.write-ok (RFof k) r v _ (rw-ok k rs vs ρ h)

    rw-fr : ∀ k gs vs ρ n → (∀ r → In r gs → n ∉N lcOverlaps cfg (regName r)) → RW k gs vs ρ n ≡ ρ n
    rw-fr k []       vs       ρ n h = refl
    rw-fr k (r ∷ rs) []       ρ n h = refl
    rw-fr k (r ∷ rs) (v ∷ vs) ρ n h = trans (RegFile.frame (RFof k) r v _ n (h r in-here)) (rw-fr k rs vs ρ n (λ q i → h q (in-there i)))

    -- (evaluations of lists)
    ev-cons : ∀ (m : Maybe ℕ) (r : Maybe (List ℕ)) vs → (m >>= λ v → r >>= λ us → just (v ∷ us)) ≡ just vs
            → Σ ℕ (λ v → Σ (List ℕ) (λ us → (m ≡ just v) × ((r ≡ just us) × (vs ≡ v ∷ us))))
    ev-cons (just v) (just us) .(v ∷ us) refl = v , us , refl , refl , refl
    ev-cons (just v) nothing   vs ()
    ev-cons nothing  r         vs ()

    retApp : ∀ k σ (as bs : List Arg) vs ws ρ n → PP.evalR σ (HP.map argVal as) ≡ just vs
           → RW k (HP.map argReg as ++ HP.map argReg bs) (vs ++ ws) ρ n ≡ RW k (HP.map argReg as) vs (RW k (HP.map argReg bs) ws ρ) n
    retApp2 : ∀ k σ (a : Arg) (as bs : List Arg) vs ws ρ n
            → Σ ℕ (λ v → Σ (List ℕ) (λ us → (Meaning.eval (mach F σ) (argVal a) ≡ just v) × ((PP.evalR σ (HP.map argVal as) ≡ just us) × (vs ≡ v ∷ us))))
            → RW k (HP.map argReg (a ∷ as) ++ HP.map argReg bs) (vs ++ ws) ρ n ≡ RW k (HP.map argReg (a ∷ as)) vs (RW k (HP.map argReg bs) ws ρ) n
    retApp k σ []       bs .[] ws ρ n refl = refl
    retApp k σ (a ∷ as) bs vs  ws ρ n h    = retApp2 k σ a as bs vs ws ρ n (ev-cons _ _ vs h)
    retApp2 k σ a as bs vs ws ρ n (v , us , hv , hu , refl) = RegFile.local (RFof k) (argReg a) v _ _ n (retApp k σ as bs us ws ρ n hu)

    evApp : ∀ σ (as bs : List Arg) vs ws → PP.evalR σ (HP.map argVal as) ≡ just vs → PP.evalR σ (HP.map argVal bs) ≡ just ws
          → PP.evalR σ (HP.map argVal (as ++ bs)) ≡ just (vs ++ ws)
    evApp2 : ∀ σ (a : Arg) (as bs : List Arg) vs ws → PP.evalR σ (HP.map argVal bs) ≡ just ws
           → Σ ℕ (λ v → Σ (List ℕ) (λ us → (Meaning.eval (mach F σ) (argVal a) ≡ just v) × ((PP.evalR σ (HP.map argVal as) ≡ just us) × (vs ≡ v ∷ us))))
           → PP.evalR σ (HP.map argVal ((a ∷ as) ++ bs)) ≡ just (vs ++ ws)
    evApp σ []       bs .[] ws refl hb = hb
    evApp σ (a ∷ as) bs vs  ws ha   hb = evApp2 σ a as bs vs ws hb (ev-cons _ _ vs ha)
    evApp2 σ a as bs vs ws hb (v , us , hv , hu , refl) =
      cong₂ (λ p q → p >>= λ v′ → q >>= λ vs′ → just (v′ ∷ vs′)) hv (evApp σ as bs us ws hu hb)

    -- (a leaf's value: a load at sp0 + its offset, always one)
    lvJ2 : ∀ σ (l : Integer HT.× Reg) ls → Σ ℕ (λ v → Meaning.eval (mach F σ) (MemE (regW (HT.snd l)) (spPlus sc (HT.fst l))) ≡ just v)
         → Σ (List ℕ) (λ ws → PP.evalR σ (HP.map argVal (leafArgs sc ls)) ≡ just ws)
         → Σ (List ℕ) (λ ws → PP.evalR σ (HP.map argVal (leafArgs sc (l ∷ ls))) ≡ just ws)
    lvJ2 σ l ls (v , hv) (ws , hw) = v ∷ ws , cong₂ (λ p q → p >>= λ v′ → q >>= λ vs′ → just (v′ ∷ vs′)) hv hw

    lvJ : ∀ σ ls → Σ (List ℕ) (λ ws → PP.evalR σ (HP.map argVal (leafArgs sc ls)) ≡ just ws)
    lvJ σ []       = [] , refl
    lvJ σ (l ∷ ls) = lvJ2 σ l ls (_ , refl) (lvJ σ ls)

    lvIn : ∀ ls q → In q (HP.map argReg (leafArgs sc ls)) → (∀ l → In l ls → isSlot (regName (HT.snd l)) ≡ True) → isSlot (regName q) ≡ True
    lvIn (l ∷ ls) q in-here      h = h l in-here
    lvIn (l ∷ ls) q (in-there i) h = lvIn ls q i (λ l′ i′ → h l′ (in-there i′))

    -- (the output's values and registers, of a return of (1))
    Lm : C1 → Arg → Arg
    Lm r a = MkArg (argReg a) (Syn.L sc (HT.fst r) (argVal a))

    evQ : ∀ k g r τ σ (ys : List Arg)
        → (∀ a → In a ys → StaleE.ev F (PP.OkAt k) (Dof g) τ (Syn.L sc (HT.fst r) (argVal a)) ≡ StaleE.ev F (PP.OkAt k) (Dof g) σ (argVal a))
        → PP.evalR τ (HP.map argVal (HP.map (Lm r) ys)) ≡ PP.evalR σ (HP.map argVal ys)
    evQ k g r τ σ []       h = refl
    evQ k g r τ σ (a ∷ ys) h = cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs)) (h a in-here) (evQ k g r τ σ ys (λ b i → h b (in-there i)))

    regsM : ∀ r (ys : List Arg) → HP.map argReg (HP.map (Lm r) ys) ≡ HP.map argReg ys
    regsM r []       = refl
    regsM r (a ∷ ys) = cong (argReg a ∷_) (regsM r ys)

    regsA : ∀ (as bs : List Arg) → HP.map argReg (as ++ bs) ≡ HP.map argReg as ++ HP.map argReg bs
    regsA []       bs = refl
    regsA (a ∷ as) bs = cong (argReg a ∷_) (regsA as bs)

    -- (of a return of (2): the values read in no stale byte)
    evN : ∀ k g σ τ → Alike k (Dof g) σ τ → ∀ (es : List Expr) → StaleE.AvL F (PP.OkAt k) (Dof g) σ es → PP.evalR τ es ≡ PP.evalR σ es
    evN k g σ τ A []       av = refl
    evN k g σ τ A (e ∷ es) av =
      cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs)) (StaleE.At.ev-eq F (PP.OkAt k) (Dof g) A e (proj₁ av)) (evN k g σ τ A es (proj₂ av))

    -- the obligation
    retAt : ∀ (m : HM.Maybe C1) tv → case1 tv ≡ m → ∀ g rs xs xs′ σ τ vs → RetFAt m tv g rs xs σ xs′ τ → PP.evalR σ (HP.map argVal xs) ≡ just vs
          → Σ (List ℕ) (λ vs′ → PQ.evalR τ (HP.map argVal xs′) ≡ just vs′
                              × RetR tv g rs (PP.retSt tv (HP.map argReg xs) vs σ) (PQ.retSt tv (HP.map argReg xs′) vs′ τ))
    retAt HM.Nothing tv e0 g rs xs .xs σ τ vs (A , refl , av) h =
      vs , trans (evN tv g σ τ A (HP.map argVal xs) av) h ,
      (λ y d _ _ → StaleE.a-mem A y d) ,
      (λ n _ ns → rw-loc tv (HP.map argReg xs) vs (regs τ) (regs σ) n (StaleE.a-regs A n ns)) ,
      StaleE.a-hbσ A , StaleE.a-hbτ A
    retAt (HM.Just r) tv e g rs xs xs′ σ τ vs (ff , (ds , R) , nv , refl , evs) h =
      vs ++ proj₁ (lvJ σ (fiLeaves (HT.fst (HT.snd r)))) ,
      trans (evQ tv g r τ σ (xs ++ leafArgs sc (fiLeaves (HT.fst (HT.snd r)))) evs)
            (evApp σ xs (leafArgs sc (fiLeaves (HT.fst (HT.snd r)))) vs _ h (proj₂ (lvJ σ (fiLeaves (HT.fst (HT.snd r)))))) ,
      (λ y d _ ho → SRDef.s-mem R y
         ((λ gr i → out-of (s0g g) (baseOf (s0g g) gr) y gr (proj₁ ff gr i)
                      (ra-none (HT.fst r) (+ y ℤ.- + s0g g) (+ 1)
                         (isJ-F (regionAt (HT.fst r) (+ y ℤ.- + s0g g) (+ 1))
                            (trans (sym (cong (HM.maybe False (λ r′ → isJust (regionAt (HT.fst r′) (+ y ℤ.- + s0g g) (+ 1)))) e)) ho)) gr i)) , d)) ,
      (λ n en ns →
         trans (cong (λ z → RW tv z (vs ++ proj₁ (lvJ σ (fiLeaves (HT.fst (HT.snd r))))) (regs τ) n)
                     (trans (regsM r (xs ++ leafArgs sc (fiLeaves (HT.fst (HT.snd r))))) (regsA xs (leafArgs sc (fiLeaves (HT.fst (HT.snd r)))))))
           (trans (retApp tv σ xs (leafArgs sc (fiLeaves (HT.fst (HT.snd r)))) vs _ (regs τ) n h)
                  (rw-loc tv (HP.map argReg xs) vs _ (regs σ) n
                     (trans (rw-fr tv (HP.map argReg (leafArgs sc (fiLeaves (HT.fst (HT.snd r))))) _ (regs τ) n
                               (λ q i → slotOv (regName q) n (lvIn (fiLeaves (HT.fst (HT.snd r))) q i (lv-slot tv r e)) ns))
                            (SRDef.s-regs R n (nv n en ns) ns))))) ,
      SRDef.s-hbσ R , SRDef.s-hbτ R

    retR : ∀ {tv g rs xs xs′ σ τ vs} → RetFR tv g rs xs σ xs′ τ → PP.evalR σ (HP.map argVal xs) ≡ just vs
         → Σ (List ℕ) (λ vs′ → PQ.evalR τ (HP.map argVal xs′) ≡ just vs′
                             × RetR tv g rs (PP.retSt tv (HP.map argReg xs) vs σ) (PQ.retSt tv (HP.map argReg xs′) vs′ τ))
    retR {tv} {g} {rs} {xs} {xs′} {σ} {τ} {vs} = retAt (case1 tv) tv refl g rs xs xs′ σ τ vs
