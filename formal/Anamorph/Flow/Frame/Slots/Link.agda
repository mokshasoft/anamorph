-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3, for the whole program (plan 0.16, "The instance"):
-- each function whose check passes has its frame's regions in variables
-- (case 1), every other is left as it is (case 2). Linked on Sem.LinkP,
-- its index the stale set: the bytes of the callers' frames, up the call
-- stack, that the output's memory no longer holds (their regions are
-- variables there). A function of (1) runs as SlotsSound says, its stale
-- set its Dd; one of (2) as Stale says. A callee's stale set: its
-- caller's, and the caller's regions above the call's base but the slots
-- the call passes and takes back (`enterG`); what the input's callee
-- keeps of it, the keep lemma.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; all; List; []; _∷_; _++_; Integer; String; iFoldableList)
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
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp)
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
open import Anamorph.Flow.FixCall using (params; isSlot)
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
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)
open import Anamorph.Flow.Sem.Prog using () renaming (depthOf to depthP)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-pt; push-pt; ps-hb; push-hb)
open import Anamorph.Flow.Sem using (storeAt; st)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (rw-b; module SlotsSound)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem using (mach; Event; Name)
open import Data.Maybe.Base using (_>>=_)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module Syn)
open import Anamorph.Flow.Sem.LinkP using (module LinkP)

open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Entry cp dn using (module SlotsEntry)
open import Anamorph.Flow.Frame.Slots.Link.Jumps cp dn using (module Jumps)
open import Anamorph.Flow.Sem.Tails using (module TailsOf)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Live using (lcAll)
open import Anamorph.Flow.Frame.Slots.Link.Leave cp dn using (module SlotsLeave)
-- ---------------------------------------------------------------------------
-- No run of a function closedOk passes ends in a jump out.

module Closed (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open Graph cfg F RF Wd

  IsOut : Final → Set
  IsOut (fOut _ _) = ⊤
  IsOut (fRet _ _) = ⊥
  IsOut (fEnd _)   = ⊥
  IsOut fCut       = ⊥

  f≢t : False ≡ True → ⊥
  f≢t ()

  mutual
    arm-in : ∀ bs (arms : List (List Integer HT.× Integer)) v a → armFor arms v ≡ HM.Just a → all (λ x → blockAt bs (HT.snd x)) arms ≡ True → blockAt bs a ≡ True
    arm-in bs ((ks HT., t) ∷ arms) v a e h = arm-in2 bs (HP.elem v ks) t arms v a e (&&-l (blockAt bs t) _ h) (&&-r (blockAt bs t) _ h)

    arm-in2 : ∀ bs (b : Bool) t (arms : List (List Integer HT.× Integer)) v a → (HP.if b then HM.Just t else armFor arms v) ≡ HM.Just a
            → blockAt bs t ≡ True → all (λ x → blockAt bs (HT.snd x)) arms ≡ True → blockAt bs a ≡ True
    arm-in2 bs True  t arms v .t refl ht _  = ht
    arm-in2 bs False t arms v a  e    _  ha = arm-in bs arms v a e ha

  else-in : ∀ bs (m : HM.Maybe Integer) other a → orElse m other ≡ HM.Just a
          → (m ≡ HM.Just a → blockAt bs a ≡ True) → HM.maybe True (blockAt bs) other ≡ True → blockAt bs a ≡ True
  else-in bs (HM.Just t) other .t refl k _ = k refl
  else-in bs HM.Nothing (HM.Just o) .o refl k h = h

  go-in : ∀ bs {σ t a} → Go σ t (goTo a) → termIn bs t ≡ True → blockAt bs a ≡ True
  go-in bs gFall h = h
  go-in bs gGoto h = h
  go-in bs (gIfT {g = g} _) h = &&-l (blockAt bs g) _ h
  go-in bs (gIfF {g = g} _) h = &&-r (blockAt bs g) _ h
  go-in bs (gSw {cs = MkCases arms other} {v = v} {a = a} _ k) h =
    else-in bs (armFor arms (+ v)) other a k (λ e → arm-in bs arms (+ v) a e (&&-l _ _ h)) (&&-r (all (λ x → blockAt bs (HT.snd x)) arms) _ h)

  mutual
    no-out : ∀ bs {a σ e fin} → Runs bs a σ e fin → blockAt bs a ≡ True → all (λ b → termIn bs (bTerm b)) bs ≡ True → IsOut fin → ⊥
    no-out bs rCut          _ _ ()
    no-out bs (rStop h x)   _ _ ()
    no-out bs (rStopIn h c) _ _ ()
    no-out bs (rOut h)      m _ _ = f≢t (subst (λ z → isJust z ≡ True) h m)
    no-out bs {a} (rBlock {b = b} h x go th) m al io = no-th bs go th (all-in (λ b → termIn bs (bTerm b)) bs al (lookup-in bStart a bs b h)) al io

    no-th : ∀ bs {σ t nx e fin} → Go σ t nx → Then bs nx σ e fin → termIn bs t ≡ True → all (λ b → termIn bs (bTerm b)) bs ≡ True → IsOut fin → ⊥
    no-th bs go (tTo r) ti al io = no-out bs r (go-in bs go ti) al io
    no-th bs go tRet    _  _  ()
    no-th bs go tEnd    _  _  ()

module SlotsLink (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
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

  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2 public

  module Premised
    -- the register file's, of the regions' names (plan 0.16: the regions'
    -- variables none of its registers, its overlaps or a signature's)
    (ovR   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g x → In g (HT.fst r) → (regName x ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName x))
    (ovV   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g m → In g (HT.fst r) → (m ≡ rgName g → ⊥) → m ∉N lcOverlaps cfg (rgName g))
    (fitsV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → RegFile.Fits (RFof tv) (rgVar g))
    (sigNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → ∀ g → In g (HT.fst r) → (regName p ≡ rgName g → ⊥))
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    -- the regions' names none of the convention's registers (the stack
    -- pointer, the link register, the mode registers)
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    -- the stack pointer's name no slot's
    (spNS : isSlot (regName (pSp P)) ≡ False)
    -- nor the link register's, nor a mode register's
    (lkNS : ∀ l → pLink P ≡ HM.Just l → isSlot (regName l) ≡ False)
    (mdNS : ∀ m v → In (m HT., v) (pModes P) → isSlot (regName m) ≡ False)
    -- the names a function returns in none of its regions' (but slots)
    (retNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ f → lookupM (+ tv) PP.byEntry ≡ HM.Just f
           → ∀ n → HP.elem n (fRets f) ≡ True → isSlot n ≡ False → ∀ gr → In gr (HT.fst r) → n ≡ rgName gr → ⊥)
    -- no slot a machine register: a jump gives its target none (pVirtual, as
    -- flags; the slots are the C code's, D8)
    (virtNS : ∀ n → pVirtual P n ≡ False → isSlot n ≡ False)
    -- a tail call returns at least what its caller returns (Sem.Tails,
    -- of the input program: every pass's link takes it)
    (tails : TailsOf.Of.TailsOK cfg F RFof P E progP) where

    open SlotsEntry.Prem cfg F RFof P pd E progP sc frOf closed push pointed own isC2 ovV fitsV sigNV pfresh spNS lkNS mdNS public


    CaseP : ∀ n tv → G
          → (Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
          → (Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set)
          → (m : HM.Maybe C1) → case1 tv ≡ m
          → ∀ {bs a σ e fin} → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin → Set
    CaseP n tv g DW DK HM.Nothing  _ {bs} run =
      StaleP.BlocksP.AvR cfg F (RFof tv) (PP.callsAt n tv) (Dof g) (λ t c xs {tv = t′} dn → DW (t , c , xs) dn × (StatC tv (t , c , xs) × NegC t′)) (λ t c xs {tv = t′} k → DK (t , c , xs) k × (StatC tv (t , c , xs) × NegC t′)) bs run
    CaseP n tv g DW DK (HM.Just r) e {bs} run =
      FrameFits (s0g g) (HT.fst r) × FrameDisc (s0g g) (flo g) (HT.fst r)
      × RunAcc.BlocksA.AccR cfg F (RFof tv) (PP.callsAt n tv) sc (HT.fst r) (HT.fst (HT.snd r)) (s0g g) (baseOf (s0g g)) (Dof g)
                            (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} dn → DW (t , c , xs) dn × (StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ gs vs c)))
                            (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} k → DK (t , c , xs) k × (StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ gs vs c))) bs run

    RunP : ∀ n tv → G
         → (Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
         → (Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set)
         → ∀ {bs a σ e fin} → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin → Set
    RunP n tv g DW DK {bs} run = Disc.DBlocks.DR n tv g DW bs run × CaseP n tv g DW DK (case1 tv) refl run

    -- ---------------------------------------------------------------------------
    -- The ends, and the external calls

    -- the jumps out (D8, the premise closed): of a function of (2)
    -- only, to the entry of none of (1), a tail call; the states alike
    rwF : Func → HM.Maybe (List Region HT.× FrameIO)
    rwF = rwFrOf sc frOf fBlocks

    TgtOk : Integer → Set
    TgtOk a = ∀ h → lookupM a PP.byEntry ≡ HM.Just h → rwF h ≡ HM.Nothing

    OutR : ℕ → G → Integer → St → St → Set
    OutR tv g a σ τ = Alike tv (Dof g) σ τ × TgtOk a

    rN3 : ∀ (gso : List Region HT.× FrameIO) (m′ : HM.Maybe (List Block))
        → HM.maybe HM.Nothing (λ _ → HM.Just gso) m′ ≡ HM.Nothing
        → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) m′ ≡ HM.Nothing
    rN3 gso HM.Nothing  e = refl
    rN3 gso (HM.Just _) ()

    rN2 : ∀ bs (m : HM.Maybe (List Region HT.× FrameIO))
        → HM.maybe HM.Nothing (λ (gso : List Region HT.× FrameIO) → HM.maybe HM.Nothing (λ _ → HM.Just gso) (slotsRewrite sc (HT.fst gso) (HT.snd gso) bs)) m ≡ HM.Nothing
        → HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) bs)) m ≡ HM.Nothing
    rN2 bs HM.Nothing    e = refl
    rN2 bs (HM.Just gso) e = rN3 gso (slotsRewrite sc (HT.fst gso) (HT.snd gso) bs) e

    rN : ∀ f → rwFrOf sc frOf fBlocks f ≡ HM.Nothing
       → HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (frOf f) ≡ HM.Nothing
    rN f e = rN2 (fBlocks f) (frOf f) e

    -- the function at tv takes no frame: of (2)
    c1N : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → rwF f ≡ HM.Nothing → case1 tv ≡ HM.Nothing
    c1N tv f hf h = trans (cong (HM.maybe HM.Nothing rwOf) hf) (trans (rwOf-def f) (rN f h))

    jn : ∀ {r : C1} → HM.Nothing ≡ HM.Just r → ⊥
    jn ()

    -- so not of (1)
    c1Nn : ∀ tv f r → lookupM (+ tv) PP.byEntry ≡ HM.Just f → case1 tv ≡ HM.Just r → rwF f ≡ HM.Nothing → ⊥
    c1Nn tv f r hf e h = jn (trans (sym (c1N tv f hf h)) e)

    tgtN2 : ∀ a (m : HM.Maybe Func) → lookupM (+ a) PP.byEntry ≡ m → TgtOk (+ a) → case1 a ≡ HM.Nothing
    tgtN2 a HM.Nothing  e t = cong (HM.maybe HM.Nothing rwOf) e
    tgtN2 a (HM.Just h) e t = c1N a h e (t h e)

    tgtN : ∀ a → TgtOk (+ a) → case1 a ≡ HM.Nothing
    tgtN a t = tgtN2 a (lookupM (+ a) PP.byEntry) refl t

    or-T : ∀ b c → b ≡ True → (b || c) ≡ True
    or-T True c refl = refl

    or-FF : ∀ b c → b ≡ False → c ≡ False → (b || c) ≡ False
    or-FF b c refl refl = refl

    or-lF : ∀ b c → (b || c) ≡ False → b ≡ False
    or-lF False c e = refl
    or-lF True  c ()

    -- where a run of the function at tv may jump out to (Jumps)
    jump : ∀ n tv f {σ e fin} → (hf : lookupM (+ tv) PP.byEntry ≡ HM.Just f) → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin
         → Jumps.OutOk cfg F (RFof tv) (PP.callsAt n tv) (proj₁ (closed tv f hf)) fin
    jump n tv f hf r =
      Jumps.out-ok cfg F (RFof tv) (PP.callsAt n tv) (proj₁ (closed tv f hf)) (fBlocks f) r
        (or-T (blockAt (fBlocks f) (fEntry f)) _ (&&-l (blockAt (fBlocks f) (fEntry f)) _ (proj₁ (proj₂ (closed tv f hf)))))
        (&&-r (blockAt (fBlocks f) (fEntry f)) _ (proj₁ (proj₂ (closed tv f hf))))

    -- a run that jumps out: of a function of (2), to a target TgtOk
    outN : ∀ n tv f {σ e a σ1} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
         → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut a σ1) → (rwF f ≡ HM.Nothing) × TgtOk a
    outN n tv f {a = a} hf r = proj₂ (proj₂ (closed tv f hf)) a (jump n tv f hf r)

    -- a body outside the program (reached only by a jump out): none
    ExtTailP : ℕ → G → St → St → Set
    ExtTailP _ _ _ _ = ⊥

    module LP = LinkP cfg F RFof cfg RFof P E progP progQ G Site CallR EntryR OutR RetR RetFR AfterR enterG tailG RunP ExtP ExtTailP
                  using (DoneP; CutP; BodyP; CallsSim; CallsCut; FinR; fr-ret; fr-out; fr-end; fr-cut; ResR; FunSim; Found; found; module Mapped)

    -- ---------------------------------------------------------------------------
    -- The keep lemma: a run whose premise holds keeps K

    ab-of : ∀ (d : Bool) fl y → (DB.if d then fl ℕ.≤ᵇ y else y ℕ.<ᵇ fl) ≡ True → DB.if d then fl ℕ.≤ y else y ℕ.< fl
    ab-of True  fl y h = NP.≤ᵇ⇒≤ fl y (subst DB.T (sym h) tt)
    ab-of False fl y h = NP.<ᵇ⇒< y fl (subst DB.T (sym h) tt)

    above-of : ∀ b y → aboveB b y ≡ True → PP.Above b y
    above-of b y h = ab-of (pDown P) (mod2 PP.spW b) y h

    or-t : ∀ (a b : Bool) → a ≡ True → (a || b) ≡ True
    or-t True b _ = refl

    -- where a body ends, K's bytes as at its start
    KeepsTo : (ℕ → Bool) → St → HM.Maybe St → Set
    KeepsTo K σ HM.Nothing   = ⊤
    KeepsTo K σ (HM.Just σe) = ∀ y → K y ≡ True → bytes σe y ≡ bytes σ y

    keeps-pre : ∀ {K σ σ1} r → (∀ y → K y ≡ True → bytes σ1 y ≡ bytes σ y) → KeepsTo K σ1 r → KeepsTo K σ r
    keeps-pre HM.Nothing   h k = tt
    keeps-pre (HM.Just σe) h k = λ y ky → trans (k y ky) (h y ky)

    -- what each call's result keeps, given (the run's, from its result's premise)
    KD : ℕ → ℕ → G → Set
    KD n tv g = ∀ x {t args avs c σ σ′ ev} → (d : done (PP.callsAt n tv) t args avs c σ σ′ ev) → LP.DoneP n tv g x d
              → CallK tv g x t σ args avs c → ∀ y → Kof (enterG tv g x t σ args avs c) y ≡ True → bytes σ′ y ≡ bytes σ y

    -- the run's premise, as the keep lemma of Stale asks it
    module ToK (n tv : ℕ) (g : G) (kd : KD n tv g) where
      module KK = Keep cfg F (RFof tv) (PP.callsAt n tv) (Kof g)
      open Disc n tv g (LP.DoneP n tv g)
      open Graph cfg F (RFof tv) (PP.callsAt n tv)

      toKS : ∀ {σ s σ′ ev} → (x : DI.Exec1 σ s σ′ ev) → DS x → KK.KS x
      toKS (RunCore.xStore ha he) d = d
      toKS (RunCore.xCall {t = t} {c = c} {args = xs} _ _ dn _) (ck , dw) = KK.kept (λ y ky → kd (t , c , xs) dn dw ck y (or-t (Kof g y) _ ky))
      toKS (RunCore.xAssign _ _) d = tt
      toKS RunCore.xComment      d = tt
      toKS RunCore.xIntrinsic    d = tt

      toKX : ∀ {σ ss σ″ e} → (x : DI.Exec σ ss σ″ e) → DX x → KK.KX x
      toKX RunCore.xNil         d = tt
      toKX (RunCore.xCons x xs) (d , ds) = toKS x d , toKX xs ds

      module TB (bs : List Block) where
        open DBlocks bs
        mutual
          toKR : ∀ {a σ e fin} → (r : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin) → DR r → KK.KBlocks.KR bs r
          toKR rCut          _ = tt
          toKR (rStop h x)   _ = tt
          toKR (rStopIn h c) _ = tt
          toKR (rOut h)      _ = tt
          toKR (rBlock h x go th) (dx , dt) = toKX x dx , toKTh th dt

          toKTh : ∀ {nx σ e fin} → (th : Graph.Then cfg F (RFof tv) (PP.callsAt n tv) bs nx σ e fin) → DTh th → KK.KBlocks.KTh bs th
          toKTh (tTo r) d = toKR r d
          toKTh tRet    _ = tt
          toKTh tEnd    _ = tt

        keepR : ∀ {a σ e fin} → (r : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin) → DR r → KK.FinK σ fin
        keepR r d = KK.KBlocks.keep bs r (toKR r d)

    mutual
      keepB : ∀ n tv g {σ e r} → (b : PP.Body.Body (PP.callsAt n) tv σ e r) → LP.BodyP n tv g b → KeepsTo (Kof g) σ r
      keepB n tv g (PP.Body.bRet {f = f} h r ev) (d , _) = λ y ky → Keep.kept-at (ToK.TB.keepR n tv g (keepD n tv g) (fBlocks f) r d) y ky
      keepB n tv g (PP.Body.bCut h r)    _ = tt
      keepB n tv g (PP.Body.bEnd h r)    _ = tt
      keepB n tv g (PP.Body.bTail {f = f} {a = a} {σ1 = σ1} {r = r′} h r te b2) ((d , _) , p2) =
        keeps-pre r′ (λ y ky → trans (proj₁ te y) (Keep.kept-at (ToK.TB.keepR n tv g (keepD n tv g) (fBlocks f) r d) y ky))
                  (keepB n a (tailG tv g σ1) b2 p2)
      keepB n tv g (PP.Body.bExt h X) ()

      keepD : ∀ n tv g → KD n tv g
      keepD zero    k g x {tv} {args} {avs} {c} {σ} (_ , X , _) (ka , kk , _) ck y ky = trans (proj₁ X y (above-of (PP.callerBase σ args avs) y (ka y ky))) (kk y ky)
      keepD (suc m) k g x {tv} {args} {avs} {c} {σ} (inj₁ (_ , X , _)) (ka , kk , _) ck y ky = trans (proj₁ X y (above-of (PP.callerBase σ args avs) y (ka y ky))) (kk y ky)
      keepD (suc m) k g x {tv} {args} {avs} {c} {σ} (inj₂ (f , h , σi , Ei , σe , b , L)) p (ka , ke) y ky =
        trans (proj₁ L y (above-of (PP.callerBase σ args avs) y (ka y ky)))
              (trans (keepB m tv (enterG k g x tv σ args avs c) b p y ky)
                     (trans (proj₁ Ei y) (ke y ky)))

    -- ---------------------------------------------------------------------------
    -- A function's run, case 2: as Stale says

    cp-at : ∀ n tv g DW DK {bs a σ e fin} (r : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin) m (e : case1 tv ≡ m)
          → CaseP n tv g DW DK (case1 tv) refl r → CaseP n tv g DW DK m e r
    cp-at n tv g DW DK r .(case1 tv) refl p = p

    c1-of : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → case1 tv ≡ rwOf f
    c1-of tv f h = cong (HM.maybe HM.Nothing rwOf) h

    slot-same : ∀ f → rwOf f ≡ HM.Nothing → slotFun f ≡ f
    slot-same f e = cong (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f))) e

    module Case2 (n tv : ℕ) (f : Func) (hf : lookupM (+ tv) PP.byEntry ≡ HM.Just f) (e2 : case1 tv ≡ HM.Nothing)
                 (cs : LP.CallsSim n tv) (ck : LP.CallsCut n tv) (g : G) where
      AW : Expr → Conv → List Arg → ∀ {t gs′ avs c σ σ′ ev} → done (PP.callsAt n tv) t gs′ avs c σ σ′ ev → Set
      AW t c xs {t = t′} dn = LP.DoneP n tv g (t , c , xs) dn × (StatC tv (t , c , xs) × NegC t′)

      AK : Expr → Conv → List Arg → ∀ {t gs′ avs c σ ev} → cut (PP.callsAt n tv) t gs′ avs c σ ev → Set
      AK t c xs {t = t′} k = LP.CutP n tv g (t , c , xs) k × (StatC tv (t , c , xs) × NegC t′)

      cr2 : ∀ {t c′ xs t′ c σ avs τ} → Alike tv (Dof g) σ τ → StatC tv (t , c′ , xs) × NegC t′
          → CallR tv g (t , c′ , xs) t′ c σ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) τ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs)
      cr2 {t} {c′} {xs} {t′} {c} {σ} {avs} {τ} A sc′ =
        subst (λ m → CallAt m tv g (t , c′ , xs) t′ c σ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) τ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs))
              (sym e2) (A , (refl , refl) , sc′ , avs , refl)

      af2 : ∀ {x c σ τ σ′ τ′} → AfterR tv g x c σ τ σ′ τ′ → Alike tv (Dof g) σ′ τ′
      af2 {x} {c} {σ} {τ} {σ′} {τ′} A = subst (λ m → AfterAt m tv g x c σ τ σ′ τ′) e2 A

      af2′ : ∀ {x t′ gs vs c σ τ σ′ ev} → Σ St (λ τ′ → done (PQ.callsAt n tv) t′ gs vs c τ τ′ ev × AfterR tv g x c σ τ σ′ τ′)
           → Σ St (λ τ′ → done (PQ.callsAt n tv) t′ gs vs c τ τ′ ev × Alike tv (Dof g) σ′ τ′)
      af2′ {x} {t′} {gs} {vs} {c} {σ} {τ} {σ′} (τ′ , d , A) = τ′ , d , af2 {x} {c} {σ} {τ} {σ′} {τ′} A

      callA : ∀ {t xs t′ avs c σ τ σ′ ev} → Alike tv (Dof g) σ τ
            → (d : done (PP.callsAt n tv) t′ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c σ σ′ ev) → AW t c xs d
            → Σ St (λ τ′ → done (PQ.callsAt n tv) t′ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c τ τ′ ev × Alike tv (Dof g) σ′ τ′)
      callA {t} {xs} {t′} {avs} {c} {σ} {τ} {σ′} {ev} A d aw =
        af2′ {t , c , xs} {t′} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs} {c} {σ} {τ} {σ′} {ev}
             (cs {g} {t′} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs} {c} {σ} {τ}
                 {x = t , c , xs} (cr2 {t} {c} {xs} {t′} {c} {σ} {avs} {τ} A (proj₂ aw)) d (proj₁ aw))

      cutA : ∀ {t xs t′ avs c σ τ ev} → Alike tv (Dof g) σ τ
           → (k : cut (PP.callsAt n tv) t′ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c σ ev) → AK t c xs k
           → cut (PQ.callsAt n tv) t′ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c τ ev
      cutA {t} {xs} {t′} {avs} {c} {σ} {τ} A k ak =
        ck {g} {t′} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs} {c} {σ} {τ}
           {x = t , c , xs} (cr2 {t} {c} {xs} {t′} {c} {σ} {avs} {τ} A (proj₂ ak)) k (proj₁ ak)

      module SS = StaleS cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) (Dof g) sigNS AW AK callA cutA

      fin2 : ∀ {σ ev fin fin′} → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ ev fin → SS.FinA fin fin′ → LP.FinR tv g (fRets f) fin fin′
      fin2 r (SS.fa-ret {xs} {σ} {τ} A av) = LP.fr-ret (subst (λ m → RetFAt m tv g (fRets f) xs σ xs τ) (sym e2) (A , refl , av))
      fin2 r (SS.fa-out A) = LP.fr-out (A , proj₂ (outN n tv f hf r))
      fin2 r (SS.fa-end A) = LP.fr-end
      fin2 r SS.fa-cut     = LP.fr-cut

      sim2′ : ∀ {σ τ e fin} → (r : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin)
            → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (fBlocks f) (fEntry f) τ e fin′ × SS.FinA fin fin′)
            → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (fBlocks f) (fEntry f) τ e fin′ × LP.FinR tv g (fRets f) fin fin′)
      sim2′ r (fin′ , r′ , F′) = fin′ , r′ , fin2 r F′

      sim2 : ∀ {σ τ e fin} → EntryR tv g σ τ → (r : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin)
           → RunP n tv g (LP.DoneP n tv g) (LP.CutP n tv g) r
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (fBlocks f) (fEntry f) τ e fin′ × LP.FinR tv g (fRets f) fin fin′)
      sim2 {σ} {τ} R r (_ , cp) =
        sim2′ r (SS.Blocks.sim (fBlocks f) (proj₁ (subst (λ m → EntryAt m tv g σ τ) e2 R)) r
                 (cp-at n tv g (LP.DoneP n tv g) (LP.CutP n tv g) r HM.Nothing e2 cp))

    -- ---------------------------------------------------------------------------
    -- A function's run, case 1: as SlotsSound says

    evalR-all : ∀ n tv σ (es : List Expr) → PP.evalR σ es ≡ Run.evalAll cfg F (RFof tv) (PP.callsAt n tv) σ es
    evalR-all n tv σ []       = refl
    evalR-all n tv σ (e ∷ es) = cong (λ z → Meaning.eval (mach F σ) e >>= λ v → z >>= λ vs → just (v ∷ vs)) (evalR-all n tv σ es)

    module Case1 (n tv : ℕ) (f : Func) (hf : lookupM (+ tv) PP.byEntry ≡ HM.Just f) (r : C1) (e1 : case1 tv ≡ HM.Just r)
                 (cs : LP.CallsSim n tv) (ck : LP.CallsCut n tv) (g : G) (ff : FrameFits (s0g g) (HT.fst r)) where
      erw : rwOf f ≡ HM.Just r
      erw = trans (sym (c1-of tv f hf)) e1

      AW : Expr → Conv → List Arg → ∀ {t gs′ avs c σ σ′ ev} → done (PP.callsAt n tv) t gs′ avs c σ σ′ ev → Set
      AW t c xs {t = t′} {gs′ = gs} {avs = vs} {σ = σ} dn = LP.DoneP n tv g (t , c , xs) dn × (StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ gs vs c))

      AK : Expr → Conv → List Arg → ∀ {t gs′ avs c σ ev} → cut (PP.callsAt n tv) t gs′ avs c σ ev → Set
      AK t c xs {t = t′} {gs′ = gs} {avs = vs} {σ = σ} k = LP.CutP n tv g (t , c , xs) k × (StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ gs vs c))

      open SlotsSound cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f) (HT.snd (HT.snd r))
                      (rw-just f r erw) (s0g g) (baseOf (s0g g)) (proj₁ ff) (proj₂ ff) (Dof g)
                      (ovR tv r e1) (ovV tv r e1) (fitsV tv r e1) (sigNV tv r e1) sigNS AW AK

      -- a call: CallsSim's, its relations read as SlotsSound's
      cr1 : ∀ {t c xs ds t′ avs avs′ σ τ} → StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c) → SR ds σ τ → I.evalAll σ (HP.map argVal xs) ≡ just avs
          → I.evalAll σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just avs′
          → CallR tv g (t , c , xs) t′ c σ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) τ
                  (callGs cfg t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′) (callGv cfg (regs σ) t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′)
      cr1 {t} {c} {xs} {ds} {t′} {avs} {avs′} {σ} {τ} (stc , sa , ck1) R h1 h2 =
        subst (λ m → CallAt m tv g (t , c , xs) t′ c σ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) τ
                              (callGs cfg t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′) (callGv cfg (regs σ) t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′))
              (sym e1)
              (stc , refl , (ff , sa , ck1) , (ds , R) , avs , avs′ , trans (evalR-all n tv σ (HP.map argVal xs)) h1 , trans (evalR-all n tv σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs))) h2 , refl , refl , refl , refl)

      af1′ : ∀ {t c xs ds σ τ σ′ τ′} → SR ds σ τ → AfterAt (HM.Just r) tv g (t , c , xs) c σ τ σ′ τ′
           → SR (ds ++ slotRegions (HT.fst r) (HT.fst (HT.snd r)) t c xs) σ′ τ′ × GotV t c xs σ′ τ′
      af1′ {ds = ds} R (fw , gv) = fw ds R , gv

      af1 : ∀ {t c xs ds σ τ σ′ τ′} → SR ds σ τ → AfterR tv g (t , c , xs) c σ τ σ′ τ′
          → SR (ds ++ slotRegions (HT.fst r) (HT.fst (HT.snd r)) t c xs) σ′ τ′ × GotV t c xs σ′ τ′
      af1 {t} {c} {xs} {ds} {σ} {τ} {σ′} {τ′} R A = af1′ {t} {c} {xs} {ds} {σ} {τ} {σ′} {τ′} R (subst (λ m → AfterAt m tv g (t , c , xs) c σ τ σ′ τ′) e1 A)

      af1″ : ∀ {t c xs ds t′ gs vs σ τ σ′ ev} → SR ds σ τ
           → Σ St (λ τ′ → done (PQ.callsAt n tv) t′ gs vs c τ τ′ ev × AfterR tv g (t , c , xs) c σ τ σ′ τ′)
           → Σ St (λ τ′ → done (PQ.callsAt n tv) t′ gs vs c τ τ′ ev × SR (ds ++ slotRegions (HT.fst r) (HT.fst (HT.snd r)) t c xs) σ′ τ′ × GotV t c xs σ′ τ′)
      af1″ {t} {c} {xs} {ds} {t′} {gs} {vs} {σ} {τ} {σ′} {ev} R (τ′ , d , A) = τ′ , d , af1 {t} {c} {xs} {ds} {σ} {τ} {σ′} {τ′} R A

      callS : ∀ t c xs → CallS t c xs
      callS t c xs {ds} {t′} {avs} {avs′} {σ} {τ} {σ′} {ev} R h1 h2 dn aw =
        af1″ {t} {c} {xs} {ds} {t′} {_} {_} {σ} {τ} {σ′} {ev} R (cs {g} {t′} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs}
                   {callGs cfg t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′} {callGv cfg (regs σ) t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′}
                   {c} {σ} {τ} {σ′} {ev} {t , c , xs} (cr1 (proj₂ aw) R h1 h2) dn (proj₁ aw))

      cutS : ∀ t c xs → CutS t c xs
      cutS t c xs {ds} {t′} {avs} {avs′} {σ} {τ} {ev} R h1 h2 k ak =
        ck {g} {t′} {callGs cfg t′ xs avs} {callGv cfg (regs σ) t′ xs avs}
           {callGs cfg t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′} {callGv cfg (regs σ) t′ (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) avs′}
           {c} {σ} {τ} {ev} {t , c , xs} (cr1 (proj₂ ak) R h1 h2) k (proj₁ ak)

      prem : ∀ s → Prem s
      prem (Call t c xs rs) = callS t c xs , cutS t c xs
      prem (Store _ _)      = tt
      prem (Assign _ _)     = tt
      prem (IfGoto _ _)     = tt
      prem (Switch _ _)     = tt
      prem Ret              = tt
      prem (Goto _)         = tt
      prem (Intrinsic _)    = tt
      prem (Comment _)      = tt
      prem (Todo _ _)       = tt

      premL : ∀ ss → PremL ss
      premL []       = tt
      premL (s ∷ ss) = prem s , premL ss

      open Fn (λ b _ → premL (bStmts b))

      fin1 : ∀ {σ e fin fin′} → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin → FinR fin fin′ → LP.FinR tv g (fRets f) fin fin′
      fin1 run f-cut = LP.fr-cut
      fin1 run (f-out R) = ⊥-elim (c1Nn tv f r hf e1 (proj₁ (outN n tv f hf run)))
      fin1 run (f-end R) = LP.fr-end
      fin1 run (f-ret {xs} {ds} {σ} {τ} R evs) =
        LP.fr-ret (subst (λ m → RetFAt m tv g (fRets f) xs σ (HP.map argL (xs ++ lvs)) τ) (sym e1) (ff , (ds , R) , retNV tv r e1 f hf , refl , evs))

      sim1′ : ∀ {σ τ e fin} → (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin)
            → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (HT.snd (HT.snd r)) (fEntry f) τ e fin′ × FinR fin fin′)
            → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (HT.snd (HT.snd r)) (fEntry f) τ e fin′ × LP.FinR tv g (fRets f) fin fin′)
      sim1′ run (fin′ , r′ , F′) = fin′ , r′ , fin1 run F′

      simF : ∀ {σ τ e fin} → SR [] σ τ → (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin) → AccR run
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (HT.snd (HT.snd r)) (fEntry f) τ e fin′ × LP.FinR tv g (fRets f) fin fin′)
      simF R run ac = sim1′ run (sound R run ac)

    sim1b : ∀ n tv f (hf : lookupM (+ tv) PP.byEntry ≡ HM.Just f) r (e1 : case1 tv ≡ HM.Just r) (cs : LP.CallsSim n tv) (ck : LP.CallsCut n tv)
          → ∀ {g σ τ e fin} → EntryR tv g σ τ → (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin)
          → CaseP n tv g (LP.DoneP n tv g) (LP.CutP n tv g) (HM.Just r) e1 run
          → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (HT.snd (HT.snd r)) (fEntry f) τ e fin′ × LP.FinR tv g (fRets f) fin fin′)
    sim1b n tv f hf r e1 cs ck {g} {σ} {τ} R run (ff , _ , ac) =
      Case1.simF n tv f hf r e1 cs ck g ff (proj₁ (subst (λ m → EntryAt m tv g σ τ) e1 R)) run ac

    sim1 : ∀ n tv f (hf : lookupM (+ tv) PP.byEntry ≡ HM.Just f) r (e1 : case1 tv ≡ HM.Just r) (cs : LP.CallsSim n tv) (ck : LP.CallsCut n tv)
         → ∀ {g σ τ e fin} → EntryR tv g σ τ → (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin)
         → RunP n tv g (LP.DoneP n tv g) (LP.CutP n tv g) run
         → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (HT.snd (HT.snd r)) (fEntry f) τ e fin′ × LP.FinR tv g (fRets f) fin fin′)
    sim1 n tv f hf r e1 cs ck {g} {σ} {τ} R run (_ , cp) =
      sim1b n tv f hf r e1 cs ck {g} R run (cp-at n tv g (LP.DoneP n tv g) (LP.CutP n tv g) run (HM.Just r) e1 cp)

    -- ---------------------------------------------------------------------------
    -- Each function's theorem

    slot-c1 : ∀ f r → rwOf f ≡ HM.Just r → slotFun f ≡ MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)
    slot-c1 f r e = cong (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f))) e

    rets-slot : ∀ f (m : HM.Maybe C1) → fRets (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m) ≡ fRets f
    rets-slot f HM.Nothing  = refl
    rets-slot f (HM.Just r) = refl

    entry-slot : ∀ f (m : HM.Maybe C1) → fEntry (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m) ≡ fEntry f
    entry-slot f HM.Nothing  = refl
    entry-slot f (HM.Just r) = refl

    Out1 : ℕ → Func → ℕ → G → St → List Event → Final → Func → Set
    Out1 tv f n g τ ev fin h = Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ ev fin′ × LP.FinR tv g (fRets f) fin fin′)

    fs-at : ∀ tv f (hf : lookupM (+ tv) PP.byEntry ≡ HM.Just f) (m : HM.Maybe C1) → case1 tv ≡ m → LP.FunSim tv f (slotFun f)
    fs-at tv f hf HM.Nothing  q n cs ck {g} {σ} {τ} {ev} {fin} R run p =
      subst (Out1 tv f n g τ ev fin) (sym (slot-same f (trans (sym (c1-of tv f hf)) q))) (Case2.sim2 n tv f hf q cs ck g R run p)
    fs-at tv f hf (HM.Just r) q n cs ck {g} {σ} {τ} {ev} {fin} R run p =
      subst (Out1 tv f n g τ ev fin) (sym (slot-c1 f r (trans (sym (c1-of tv f hf)) q))) (sim1 n tv f hf r q cs ck R run p)

    module MP = LP.Mapped slotFun (λ f → entry-slot f (rwOf f)) refl

    funs : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → LP.Found tv f
    funs tv f hf = LP.found (slotFun f) (MP.found-at tv f hf) (fs-at tv f hf (case1 tv) refl) (rets-slot f (rwOf f))

    -- ---------------------------------------------------------------------------
    -- The ends that cannot happen: a jump out, a body outside the program

    tailE : ∀ {tv g a σ τ σ′} → OutR tv g (+ a) σ τ → PP.TailEnter a σ σ′ → Σ St (λ τ′ → PQ.TailEnter a τ τ′ × EntryR a (tailG tv g σ) σ′ τ′)
    tailE {tv} {g} {a} {σ} {τ} {σ′} (A , t2) (tm , ok , rk , r0 , mi , ps) =
      st (regs σ′) (bytes τ) ,
      ((λ _ → refl) , ok , (λ n i v → trans (rk n i v) (sym (StaleE.a-regs A n (virtNS n v)))) ,
       subst (λ z → PP.ReadsAs PP.sp0R (mod2 PP.spW z) σ′) (sym (StaleE.a-regs A (regName (pSp P)) spNS)) r0 , mi ,
       subst (λ z → pStack P (mod2 PP.spW z) ≡ True) (sym (StaleE.a-regs A (regName (pSp P)) spNS)) ps) ,
      subst (λ m → EntryAt m a (tailG tv g σ) σ′ (st (regs σ′) (bytes τ))) (sym (tgtN a t2))
        (StaleE.alike (λ _ _ → refl)
           (λ y d → trans (StaleE.a-mem A y (or-lF (Dof g y) _ d)) (sym (tm y)))
           (λ y → trans (tm y) (trans (StaleE.a-hbσ A y) (cong (λ z → + mod2 (ℕ.suc cp) z) (sym (tm y)))))
           (StaleE.a-hbτ A) ok ok , r0)

    extTail : ∀ {tv g σ τ σe} → EntryR tv g σ τ → PP.ExtLeave tv (Std []) (ext E tv [] (mod2 PP.spW (PP.spOf σ)) (bytes σ)) (PP.spOf σ) σ σe
            → ExtTailP tv g σ σe
            → Σ St (λ τe → PQ.ExtLeave tv (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × RetR tv g (lcClobbers cfg (Std [])) σe τe)
    extTail R X ()

    -- (2) to (2): the caller's frame none, the callee's regions none;
    -- what it returns among what the callee does (tails)
    tailR2 : ∀ {n tv g f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
           → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
           → (rwF f ≡ HM.Nothing) × TgtOk (+ a)
           → RetR a (tailG tv g σ1) (PP.bodyRets a) σe τe → RetR tv g (fRets f) σe τe
    tailR2 {n} {tv} {g} {f} {σ} {e} {a} {σ1} hf run out (rm , rr , bb) =
      (λ y d ab _ → rm y (or-FF (Dof g y) (framePart tv σ1 y) d
                             (cong (HM.maybe False (λ r → isJust (regionAt (HT.fst r) (+ y ℤ.- + s0Of σ1) (+ 1))))
                                   (c1N tv f hf (proj₁ out))))
                         ab
                         (cong (HM.maybe False (λ r → isJust (regionAt (HT.fst r) (+ y ℤ.- + s0g (tailG tv g σ1)) (+ 1))))
                               (tgtN a (proj₂ out)))) ,
      (λ m i ns → rr m (TailsOf.Of.tail-sub cfg F RFof P E progP tails {n} hf run m i) ns) , bb

    tailR : ∀ {n tv g f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
          → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
          → RetR a (tailG tv g σ1) (PP.bodyRets a) σe τe → RetR tv g (fRets f) σe τe
    tailR {n} {tv} {g} {f} {σ} {e} {a} {σ1} hf run R = tailR2 {n} {tv} {g} {f} {σ} {e} {a} {σ1} hf run (outN n tv f hf run) R

    -- ---------------------------------------------------------------------------
    -- leaveR: a return to the caller (Link/Leave.agda), the callee's facts
    -- from its run's premise

    nj : ∀ {f : Func} → HM.Nothing ≡ HM.Just f → ⊥
    nj ()

    -- the frame facts of case 1's premise
    bfc : ∀ n tv g DW DK r′ (em : case1 tv ≡ HM.Just r′) {bs a σ e fin} (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin)
        → CaseP n tv g DW DK (HM.Just r′) em run → FrameFits (s0g g) (HT.fst r′) × FrameDisc (s0g g) (flo g) (HT.fst r′)
    bfc n tv g DW DK r′ em run (ff , fd , _) = ff , fd

    -- a body that ends in a state: a return (closed: no jump out)
    bodyFC : ∀ n tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ gE {σi ev σe} → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe))
           → LP.BodyP n tv gE b → ∀ r′ → case1 tv ≡ HM.Just r′ → FrameFits (s0g gE) (HT.fst r′) × FrameDisc (s0g gE) (flo gE) (HT.fst r′)
    bodyFC n tv f hf gE (PP.Body.bRet h run ev) (_ , cp) r′ em =
      bfc n tv gE (LP.DoneP n tv gE) (LP.CutP n tv gE) r′ em run (cp-at n tv gE (LP.DoneP n tv gE) (LP.CutP n tv gE) run (HM.Just r′) em cp)
    bodyFC n tv f hf gE (PP.Body.bTail {f = f′} h run te b2) _ r′ em =
      ⊥-elim (c1Nn tv f′ r′ h em (proj₁ (outN n tv f′ h run)))
    bodyFC n tv f hf gE (PP.Body.bExt h X) _ r′ em = ⊥-elim (nj (trans (sym h) hf))

    -- leaveR itself, from Leave.agda's two callers
    module LeaveAll (selfPart : SelfPart cfg)
      (slotNC : ∀ c n → isSlot n ≡ True → PP.clobB c n ≡ False)
      (clobNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ∀ c m → In m (lcClobbers cfg c) → m ≡ rgName g → ⊥)
      (scW    : regW (scSp sc) ≡ regW (pSp P))
      (pushP  : ∀ c → push c ≡ + pPush P c)
      (spW21  : 21 ℕ.≤ PP.spW)
      (ownEq  : ∀ tv r → case1 tv ≡ HM.Just r → fiOwn (HT.fst (HT.snd r)) ≡ own (+ tv)) where

      -- (Leave.agda's theorems are used as functions of all their premises:
      -- its modules applied here would be copied whole)

      own-no : ∀ tv s y → case1 tv ≡ HM.Nothing → ownRegion tv s y ≡ False
      own-no tv s y e = cong (HM.maybe False (λ r → isJust (regionAt (HT.fst r) (+ y ℤ.- + s) (+ 1)))) e

      -- a caller of (2): the callee's regions below its sp0 (NegC)
      ownN : ∀ tv s fl → (m : HM.Maybe C1) → case1 tv ≡ m → NegC tv
           → (∀ r′ → case1 tv ≡ HM.Just r′ → FrameFits s (HT.fst r′) × FrameDisc s fl (HT.fst r′))
           → ∀ y → aboveN fl y ≡ True → ownRegion tv s y ≡ False
      ownN tv s fl HM.Nothing    em neg FC y ab = own-no tv s y em
      ownN tv s fl (HM.Just r′) em neg FC y ab =
        SlotsLeave.ownF-of cfg F RFof P pd E progP sc frOf closed push pointed own isC2 tv r′ em s fl (proj₁ (FC r′ em)) (proj₁ (proj₂ (FC r′ em))) (neg r′ em) y ab

      -- a caller of (2)
      oFN : ∀ n k g x tv f args avs c σ σi ev σe → lookupM (+ tv) PP.byEntry ≡ HM.Just f → NegC tv
          → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g x tv σ args avs c) b
          → ∀ y → aboveB (PP.callerBase σ args avs) y ≡ True → ownRegion tv (PP.entrySp σ args avs c) y ≡ False
      oFN n k g x tv f args avs c σ σi ev σe hf neg b p =
        ownN tv (PP.entrySp σ args avs c) (mod2 PP.spW (PP.callerBase σ args avs)) (case1 tv) refl neg
             (bodyFC n tv f hf (enterG k g x tv σ args avs c) b p)

      leaveN : ∀ n k (e0 : case1 k ≡ HM.Nothing) g x tv f args avs c σ τ σi ev σe τe σ′ → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → Alike k (Dof g) σ τ → NegC tv
             → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g x tv σ args avs c) b
             → RetR tv (enterG k g x tv σ args avs c) (fRets f) σe τe
             → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave k c (fRets f) (PQ.callerBase τ args avs) τ τe τ′ × Alike k (Dof g) σ′ τ′)
      leaveN n k e0 g x tv f args avs c σ τ σi ev σe τe σ′ hf A neg b p RR L =
        proj₁ (SlotsLeave.LeaveR.LN.O cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq k e0 g x tv (fRets f) args avs c σ τ σe τe σ′ A RR L (oFN n k g x tv f args avs c σ σi ev σe hf neg b p))
        , proj₁ (proj₂ (SlotsLeave.LeaveR.LN.O cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq k e0 g x tv (fRets f) args avs c σ τ σe τe σ′ A RR L (oFN n k g x tv f args avs c σ σi ev σe hf neg b p)))
        , SlotsLeave.LeaveR.LN.after cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq k e0 g x tv (fRets f) args avs c σ τ σe τe σ′ A RR L (oFN n k g x tv f args avs c σ σi ev σe hf neg b p)

      -- a caller of (1): the callee keeps K (keepB and the call's CallK)
      keptJ : ∀ n k g x tv args avs c σ σi ev σe σ′ rs → CallK k g x tv σ args avs c → PP.Enter tv σ args avs c σi
            → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g x tv σ args avs c) b
            → PP.Leave k c rs (PP.callerBase σ args avs) σ σe σ′
            → ∀ y → Kof (enterG k g x tv σ args avs c) y ≡ True → bytes σ′ y ≡ bytes σ y
      keptJ n k g x tv args avs c σ σi ev σe σ′ rs (ka , kk) Ei b p L y ky =
        trans (proj₁ L y (above-of (PP.callerBase σ args avs) y (ka y ky)))
              (trans (keepB n tv (enterG k g x tv σ args avs c) b p y ky) (trans (proj₁ Ei y) (kk y ky)))

      leaveJ : ∀ n k r (e : case1 k ≡ HM.Just r) g t c′ xs tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → (C : CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′) → PP.Enter tv σ args avs c σi
             → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g (t , c′ , xs) tv σ args avs c) b
             → RetR tv (enterG k g (t , c′ , xs) tv σ args avs c) (fRets f) σe τe
             → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave k c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterAt (HM.Just r) k g (t , c′ , xs) c σ τ σ′ τ′)
      leaveJ n k r e g t c′ xs tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ hf C Ei b p RR L =
        SlotsLeave.LeaveR.LJ.τ′ cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq k r e g t c′ xs tv c σ args avs τ args′ avs′ (fRets f) σe τe σ′ C RR L
                 (keptJ n k g (t , c′ , xs) tv args avs c σ σi ev σe σ′ (fRets f) (proj₁ (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ C)))))) Ei b p L)
                 (SlotsLeave.LeaveR.ownO-at cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C (bodyFC n tv f hf (enterG k g (t , c′ , xs) tv σ args avs c) b p))
        , proj₁ (proj₂ (SlotsLeave.LeaveR.LJ.O cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq k r e g t c′ xs tv c σ args avs τ args′ avs′ (fRets f) σe τe σ′ C RR L
                 (keptJ n k g (t , c′ , xs) tv args avs c σ σi ev σe σ′ (fRets f) (proj₁ (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ C)))))) Ei b p L)
                 (SlotsLeave.LeaveR.ownO-at cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C (bodyFC n tv f hf (enterG k g (t , c′ , xs) tv σ args avs c) b p))))
        , SlotsLeave.LeaveR.LJ.after cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq k r e g t c′ xs tv c σ args avs τ args′ avs′ (fRets f) σe τe σ′ C RR L
                 (keptJ n k g (t , c′ , xs) tv args avs c σ σi ev σe σ′ (fRets f) (proj₁ (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ C)))))) Ei b p L)
                 (SlotsLeave.LeaveR.ownO-at cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart slotNC ovR clobNV pfresh spNS sigNS scW pushP spW21 ownEq {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C (bodyFC n tv f hf (enterG k g (t , c′ , xs) tv σ args avs c) b p))

      leaveM : ∀ n k g x tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → (m : HM.Maybe C1) → case1 k ≡ m
             → CallAt m k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g x tv σ args avs c) b
             → RetR tv (enterG k g x tv σ args avs c) (fRets f) σe τe
             → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave k c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterAt m k g x c σ τ σ′ τ′)
      leaveM n k g x tv f args avs .args .avs c σ τ σi ev σe τe σ′ hf HM.Nothing e0 (A , (refl , refl) , (stc , neg) , _) Ei b p RR L =
        leaveN n k e0 g x tv f args avs c σ τ σi ev σe τe σ′ hf A neg b p RR L
      leaveM n k g (t , c′ , xs) tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ hf (HM.Just r) e C Ei b p RR L =
        leaveJ n k r e g t c′ xs tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ hf C Ei b p RR L

      leaveR : ∀ {n k g tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ x} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g x tv σ args avs c) b
             → RetR tv (enterG k g x tv σ args avs c) (fRets f) σe τe
             → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave k c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR k g x c σ τ σ′ τ′)
      leaveR {n} {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} {ev} {σe} {τe} {σ′} {x} hf C Ei b p RR L =
        leaveM n k g x tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ hf (case1 k) refl C Ei b p RR L

    module Linked
      (enterR  : ∀ {k g tv args avs args′ avs′ c σ τ σi x} → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
               → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR tv (enterG k g x tv σ args avs c) σi τi))
      (leaveR  : ∀ {n k g tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ x} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
               → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
               → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → LP.BodyP n tv (enterG k g x tv σ args avs c) b
               → RetR tv (enterG k g x tv σ args avs c) (fRets f) σe τe
               → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
               → Σ St (λ τ′ → PQ.Leave k c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR k g x c σ τ σ′ τ′))
      (extR    : ∀ {k g tv args avs args′ avs′ c σ τ σ′ ev x} → CallR k g x tv c σ args avs τ args′ avs′
               → PP.ExtDone k tv args avs c σ σ′ ev → ExtP k g x tv args avs c σ → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
               → Σ St (λ τ′ → PQ.ExtDone k tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′))
      (retR    : ∀ {tv g rs xs xs′ σ τ vs} → RetFR tv g rs xs σ xs′ τ → PP.evalR σ (HP.map argVal xs) ≡ just vs
               → Σ (List ℕ) (λ vs′ → PQ.evalR τ (HP.map argVal xs′) ≡ just vs′
                                   × RetR tv g rs (PP.retSt tv (HP.map argReg xs) vs σ) (PQ.retSt tv (HP.map argReg xs′) vs′ τ))) where

      open LinkP.Theorem cfg F RFof cfg RFof P E progP progQ G Site CallR EntryR OutR RetR RetFR AfterR enterG tailG RunP ExtP ExtTailP funs MP.outside-map
             (λ {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} {x} → enterR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} {x})
             (λ {n} {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} {ev} {σe} {τe} {σ′} {x} →
                leaveR {n} {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} {ev} {σe} {τe} {σ′} {x})
             (λ {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σ′} {ev} {x} → extR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σ′} {ev} {x})
             (λ {tv} {g} {σ} {τ} {σe} → extTail {tv} {g} {σ} {τ} {σe})
             (λ {tv} {g} {rs} {xs} {xs′} {σ} {τ} {vs} → retR {tv} {g} {rs} {xs} {xs′} {σ} {τ} {vs})
             (λ {tv} {g} {a} {σ} {τ} {σ′} → tailE {tv} {g} {a} {σ} {τ} {σ′})
             (λ {n} {tv} {g} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {g} {f} {σ} {e} {a} {σ1} {σe} {τe})
             using (calls; done-step; cut-step; prog-sim) public
