-- framePass step 3 linked whole (plan 0.16 §3): Link.agda's Linked, its
-- four steps given. The entry (Entry.Ent1: es1, em1 of Ent1.agda, rg1 of
-- Rg1.agda, ai11 of Ai11.agda), the return to a caller (Link.LeaveAll), an
-- external call (Ext.ExtR) and a return (Ret.RetP). Its premises: those of
-- the parts, one list (slotOv of Ret: by slotSelf).

module Anamorph.Flow.Frame.Slots.Link.Whole where

open import Haskell.Prelude using (Bool; True; False; List; Integer)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open import Data.Empty using (⊥)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs; lcClobbers)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp)
open import Anamorph.Flow.Frame.Slots
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Frame.Slots.Link using (module SlotsLink)
open import Anamorph.Flow.Frame.Slots.Link.Ent1 using (module SlotsEnt1)
open import Anamorph.Flow.Frame.Slots.Link.Rg1 using (module SlotsRg1)
open import Anamorph.Flow.Frame.Slots.Link.Ai11 using (module SlotsAi11)
open import Anamorph.Flow.Frame.Slots.Link.Ext using (module SlotsExt)
open import Anamorph.Flow.Frame.Slots.Link.Ret using (module SlotsRet)

module SlotsWhole (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → closedOk (fEntry f) (fBlocks f) ≡ True)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsLink cfg F RFof P E progP sc frOf closed push pointed own isC2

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
    (roomS : ∀ k r → case1 k ≡ HM.Just r → ∀ t c xs tv kd → depthOf xs ≡ HM.Just kd → In (+ tv) (callTargets pointed t)
           → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c kd) → RegFile.Room (RFof tv) (HT.snd cr)) where

    open Premised ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV
    open LeaveAll selfPart slotNC clobNV scW pushP spW21 ownEq using (leaveR)

    slotOv : ∀ s n → isSlot s ≡ True → isSlot n ≡ False → n ∉N lcOverlaps cfg s
    slotOv s n hs hn = slotSelf s n hs (λ q → ft (trans (sym hs) (trans (cong isSlot (sym q)) hn)))

    module E1P = SlotsEnt1.Prem cfg F RFof P E progP sc frOf closed push pointed own isC2 pfresh spNS sigNS scW pushP spW21
    module RG  = SlotsRg1.RgP cfg F RFof P E progP sc frOf closed push pointed own isC2 sigNS slotSelf roomS
    module AI  = SlotsAi11.AiP cfg F RFof P E progP sc frOf closed push pointed own isC2 pfresh spNS sigNS scW pushP spW21 ovV fitsV sigNV lkNS mdNS ownEq
    module XR  = SlotsExt.ExtR cfg F RFof P E progP sc frOf closed push pointed own isC2 selfPart ovR clobNV pfresh spNS sigNS scW pushP spW21
    module RT  = SlotsRet.RetP cfg F RFof P E progP sc frOf closed push pointed own isC2 slotOv

    module EN = Ent1 (λ {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C → E1P.es1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (Call1.un1 C))
                     (λ {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C → E1P.em1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (Call1.un1 C))
                     (λ {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C → RG.rg1C {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (Call1.un1 C))
                     (λ {k} {r} {r′} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} {σi} e e′ C → AI.ai11C {k} {r} {r′} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} {σi} e e′ (Call1.un1 C))

    open Linked EN.enterR leaveR XR.extR RT.retR public
