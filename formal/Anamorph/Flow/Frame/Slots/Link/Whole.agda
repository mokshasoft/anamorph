-- framePass step 3 linked whole (plan 0.16 §3): Link.agda's Linked, its
-- four steps given. The entry (Entry.Ent1: es1, em1 of Ent1.agda, rg1 of
-- Rg1.agda, ai11 of Ai11.agda), the return to a caller (Link.LeaveAll), an
-- external call (Ext.ExtR) and a return (Ret.RetP). Its premises: those of
-- the parts, one list (slotOv of Ret: by slotSelf).

-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Whole (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; List; Integer)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Empty using (⊥)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs; lcClobbers)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt; St; regs; done; cut; callGs)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleE)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Frame.Slots.Link cp dn using (module SlotsLink)
open import Anamorph.Flow.Sem.Tails using (module TailsOf)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Live using (lcAll)
open import Anamorph.Flow.Frame.Slots.Link.Ent1 cp dn using (module SlotsEnt1)
open import Anamorph.Flow.Frame.Slots.Link.Rg1 cp dn using (module SlotsRg1)
open import Anamorph.Flow.Frame.Slots.Link.Ai11 cp dn using (module SlotsAi11)
open import Anamorph.Flow.Frame.Slots.Link.Ext cp dn using (module SlotsExt)
open import Anamorph.Flow.Frame.Slots.Link.Ret cp dn using (module SlotsRet)

module SlotsWhole (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsLink cfg F RFof P pd E progP sc frOf closed push pointed own isC2

  ft : True ≡ False → ⊥
  ft ()

  module Whole
    (ovR   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g x → In g (HT.fst r) → (regName x ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName x))
    (ovV   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g m → In g (HT.fst r) → (m ≡ rgName g → ⊥) → m ∉N lcOverlaps cfg (rgName g))
    (fitsV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → RegFile.Fits (RFof tv) (rgVar g))
    (sigNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → ∀ g → In g (HT.fst r) → (regName p ≡ rgName g → ⊥))
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS : isSlot (regName (pSp P)) ≡ False)
    (lkNS : ∀ l → pLink P ≡ HM.Just l → isSlot (regName l) ≡ False)
    (mdNS : ∀ m v → In (m HT., v) (pModes P) → isSlot (regName m) ≡ False)
    (retNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ f → lookupM (+ tv) PP.byEntry ≡ HM.Just f
           → ∀ n → HP.elem n (fRets f) ≡ True → isSlot n ≡ False → ∀ gr → In gr (HT.fst r) → n ≡ rgName gr → ⊥)
    (selfPart : SelfPart cfg)
    (slotNC : ∀ c n → isSlot n ≡ True → PP.clobB c n ≡ False)
    (clobNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ∀ c m → In m (lcClobbers cfg c) → m ≡ rgName g → ⊥)
    (scW    : regW (scSp sc) ≡ regW (pSp P))
    (pushP  : ∀ c → push c ≡ + pPush P c)
    (spW21  : 21 ℕ.≤ PP.spW)
    (ownEq  : ∀ tv r → case1 tv ≡ HM.Just r → fiOwn (HT.fst (HT.snd r)) ≡ own (+ tv))
    -- a slot's name overlaps no other name
    (slotSelf : ∀ s n → isSlot s ≡ True → (n ≡ s → ⊥) → n ∉N lcOverlaps cfg s)
    -- each slot a call of (1) passes has room in each target's file
    (roomS : ∀ k r → case1 k ≡ HM.Just r → ∀ t c xs tv kd → (∀ r′ → case1 tv ≡ HM.Just r′ → In (+ tv) (callTargets pointed t)) → depthOf xs ≡ HM.Just kd
           → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c kd) → RegFile.Room (RFof tv) (HT.snd cr))
    -- no slot a machine register (pVirtual); a tail call returns at
    -- least what its caller returns (D8)
    (virtNS : ∀ n → pVirtual P n ≡ False → isSlot n ≡ False)
    (tails : TailsOf.Of.TailsOK cfg F RFof P E progP) where

    open Premised ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV virtNS tails
    open LeaveAll selfPart slotNC clobNV scW pushP spW21 ownEq using (leaveR)

    slotOv : ∀ s n → isSlot s ≡ True → isSlot n ≡ False → n ∉N lcOverlaps cfg s
    slotOv s n hs hn = slotSelf s n hs (λ q → ft (trans (sym hs) (trans (cong isSlot (sym q)) hn)))

    module E1P = SlotsEnt1.Prem cfg F RFof P pd E progP sc frOf closed push pointed own isC2 pfresh spNS sigNS scW pushP spW21
    module RG  = SlotsRg1.RgP cfg F RFof P pd E progP sc frOf closed push pointed own isC2 sigNS slotSelf roomS
    module AI  = SlotsAi11.AiP cfg F RFof P pd E progP sc frOf closed push pointed own isC2 pfresh spNS sigNS scW pushP spW21 ovV fitsV sigNV lkNS mdNS ownEq
    module XR  = SlotsExt.ExtR cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart ovR clobNV pfresh spNS sigNS scW pushP spW21
    module RT  = SlotsRet.RetP cfg F RFof P pd E progP sc frOf closed push pointed own isC2 slotOv

    module EN = Ent1 (λ {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C → E1P.es1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (Call1.un1 C))
                     (λ {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C → E1P.em1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (Call1.un1 C))
                     (λ {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C → RG.rg1C {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (Call1.un1 C))
                     (λ {k} {r} {r′} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} {σi} e e′ C → AI.ai11C {k} {r} {r′} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} {σi} e e′ (Call1.un1 C))

    open Linked EN.enterR leaveR XR.extR RT.retR public

    -- -------------------------------------------------------------------------
    -- The program from outside: a call into it by a caller of (2) (the
    -- system's call of its entry), from one state with one list of
    -- arguments. The output's call makes the same events and leaves a state
    -- alike (equal but on slot names and the stale set, empty at the start).

    alikeRefl : ∀ k D σ → PP.HoldsBytes σ → PP.OkAt k (regs σ) → Alike k D σ σ
    alikeRefl k D σ hb ok = StaleE.alike (λ n _ → refl) (λ a _ → refl) hb hb ok ok

    callN : ∀ k (m : HM.Maybe C1) → case1 k ≡ m → ∀ {g x tv c σ args avs τ args′ avs′}
          → CallAt m k g x tv c σ args avs τ args′ avs′ → CallR k g x tv c σ args avs τ args′ avs′
    callN k m e {g} {x} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} C = subst (λ z → CallAt z k g x tv c σ args avs τ args′ avs′) (sym e) C

    afterN : ∀ k (m : HM.Maybe C1) → case1 k ≡ m → ∀ {g x c σ τ σ′ τ′} → AfterR k g x c σ τ σ′ τ′ → AfterAt m k g x c σ τ σ′ τ′
    afterN k m e {g} {x} {c} {σ} {τ} {σ′} {τ′} A = subst (λ z → AfterAt z k g x c σ τ σ′ τ′) e A

    statN : ∀ k → case1 k ≡ HM.Nothing → ∀ t c′ xs → ArgsFresh xs → StatC k (t , c′ , xs)
    statN k e t c′ xs af =
      af , subst (λ m → HM.maybe ⊤ (λ r → (noStkArgs xs ≡ True)
                         × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r)) t c′) (depthOf xs) ≡ True)) m)
                 (sym e) tt

    outE : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ σ′ ev x}
         → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args avs c σ τ′ ev × AfterR k g x c σ σ σ′ τ′)
         → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args avs c σ τ′ ev × Alike k (Dof g) σ′ τ′)
    outE n k e {g} {tv} {args} {avs} {c} {σ} {σ′} {ev} {x} (τ′ , dq , A) = τ′ , dq , afterN k HM.Nothing e {g} {x} {c} {σ} {σ} {σ′} {τ′} A

    outside : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ σ′ ev t c′ xs}
            → PP.HoldsBytes σ → PP.OkAt k (regs σ) → ArgsFresh xs → NegC tv → Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
            → (d : done (PP.callsAt (suc n) k) tv args avs c σ σ′ ev) → LP.DoneP (suc n) k g (t , c′ , xs) d
            → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args avs c σ τ′ ev × Alike k (Dof g) σ′ τ′)
    outside n k e {g} {tv} {args} {avs} {c} {σ} {σ′} {ev} {t} {c′} {xs} hb ok af neg ga d p =
      outE n k e {g} {tv} {args} {avs} {c} {σ} {σ′} {ev} {t , c′ , xs}
        (done-step n (calls n) k {g} {tv} {args} {avs} {args} {avs} {c} {σ} {σ} {σ′} {ev} {t , c′ , xs}
           (callN k HM.Nothing e (alikeRefl k (Dof g) σ hb ok , (refl , refl) , (statN k e t c′ xs af , neg) , ga)) d p)

    -- and a run cut inside such a call: one of the output's, the same events
    outsideCut : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ ev t c′ xs}
               → PP.HoldsBytes σ → PP.OkAt k (regs σ) → ArgsFresh xs → NegC tv → Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
               → (d : cut (PP.callsAt (suc n) k) tv args avs c σ ev) → LP.CutP (suc n) k g (t , c′ , xs) {tv} {args} {avs} {c} {σ} {ev} d
               → cut (PQ.callsAt (suc n) k) tv args avs c σ ev
    outsideCut n k e {g} {tv} {args} {avs} {c} {σ} {ev} {t} {c′} {xs} hb ok af neg ga d p =
      cut-step n (calls n) k {g} {tv} {args} {avs} {args} {avs} {c} {σ} {σ} {ev} {t , c′ , xs}
        (callN k HM.Nothing e {g} {t , c′ , xs} {tv} {c} {σ} {args} {avs} {σ} {args} {avs}
               (alikeRefl k (Dof g) σ hb ok , (refl , refl) , (statN k e t c′ xs af , neg) , ga)) d p
