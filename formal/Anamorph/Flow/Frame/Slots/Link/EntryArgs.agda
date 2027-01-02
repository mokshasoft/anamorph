-- framePass step 3's link: a callee of (1) called from (1),
-- entry-args of Link/Entry.agda's FramedCaller. Its regions' variables written from its
-- entry memory, the call's arguments still read as passed: a slot argument
-- of a region's name is that region's bytes (regionsLinked: at its offset;
-- an own slot, so the width passed), every other argument apart from the
-- regions' names.

-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.EntryArgs (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; all; List; []; _∷_; _++_; Integer; String; iFoldableList; iEqChar; iEqList; iIsStringString; IsString; fromString; if_then_else_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (isJust)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; sym; trans; cong; cong₂)
import Data.Bool.Base as DB
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (just)
import Data.Nat.Properties as NP
import Data.List.Base as L
import Data.List.Properties as LProps

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Prim using (eqI; leI; addI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Member using (_∉N_; In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl)
open import Anamorph.Flow.Target using (isSlot; lcOverlaps; lcSigs; LiveCfg; nameOff; params)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; RegFile; Name; callGs; callGv; callRegs; callVals; sigAt; slotRegs; mach)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Sem.Params using (callRegs-in; ParamOf; slot-in)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (nB; &&-l; &&-r; all-in; zback; bytes-nat; bits-nB; le-ok; sub-nat)
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; sumB-cong)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN; byte<; sumB; sumB-lt; ldF; load-sum; low64)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (idx-nB; accIdx)
open import Anamorph.Flow.Frame.Slots.Check cp dn using (gpos-of)
open import Anamorph.Flow.Prop.EqE using (eqI-ok′)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-skip)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.EntryMem cp dn using (module SlotsEntryMem)
open import Anamorph.Flow.Frame.Slots.Link.Entry cp dn using (module SlotsEntry)
open import Anamorph.Flow.Frame.Slots.Link.EntryRegs cp dn using (module SlotsEntryRegs)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (noff-nsp; noff-slot; nslot-noff; sl-map; slot-len)
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn using (any-in; any-intro; app-nil; leI-F; o-eq; T→≡; negU)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module SRDef)

module SlotsEntryArgs (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2
  open SlotsEntryMem cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using (mkA; map-app; in-stk; ev-cons; ev-app; in-app-l; sl-av; module Prem)
  open SlotsEntry cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using () renaming (module Prem to EPrem)
  open SlotsEntryRegs cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using (pq; ai-eq; ai-app; cg-regs; cg-len; sl-app)

  -- ---------------------------------------------------------------------------
  -- Lists of arguments: split, and offsets apart

  ai-split : ∀ A V B X σ → SameLen A V → PQ.ArgsIn (A L.++ B) (V L.++ X) σ → PQ.ArgsIn A V σ × PQ.ArgsIn B X σ
  ai-split []      []      B X σ sl-nil      h       = tt , h
  ai-split (a ∷ A) (v ∷ V) B X σ (sl-cons l) (h , t) = (h , proj₁ (ai-split A V B X σ l t)) , proj₂ (ai-split A V B X σ l t)

  notT : ∀ (a b : Bool) → (not a && b) ≡ True → a ≡ True → ⊥
  notT True b () _

  eqR : ∀ a → eqI a a ≡ True
  eqR (+ m)      = T→≡ _ (NP.≡⇒≡ᵇ m m refl)
  eqR ℤ.-[1+ m ] = T→≡ _ (NP.≡⇒≡ᵇ m m refl)

  zc : ∀ a b d → a ℤ.- d ≡ b ℤ.- d → a ≡ b
  zc a b d h = trans (sym (zback d a)) (trans (cong (λ z → d ℤ.+ z) h) (zback d b))

  jinjZ : ∀ {a b : Integer} → HM.Just a ≡ HM.Just b → a ≡ b
  jinjZ refl = refl

  mJ : ∀ (m : HM.Maybe Integer) o → (m HP.== HM.Just o) ≡ True → m ≡ HM.Just o
  mJ (HM.Just (+ a))      (+ b)      h = cong HM.Just (eqI-ok′ (+ a) (+ b) h)
  mJ (HM.Just ℤ.-[1+ a ]) ℤ.-[1+ b ] h = cong HM.Just (eqI-ok′ ℤ.-[1+ a ] ℤ.-[1+ b ] h)
  mJ (HM.Just (+ a))      ℤ.-[1+ b ] ()
  mJ (HM.Just ℤ.-[1+ a ]) (+ b)      ()
  mJ HM.Nothing           o          ()

  or-F-l : ∀ (a b : Bool) → a ≡ False → (a || b) ≡ True → b ≡ True
  or-F-l False b _ h = h

  -- offsets apart: two of a list with one offset, the same
  uniq-eq : ∀ (M : List (Integer HT.× Reg)) a b → offsetsUniq M ≡ True → In a M → In b M → HT.fst a ≡ HT.fst b → a ≡ b
  uniq-eq (x ∷ M) a b u in-here      in-here      e = refl
  uniq-eq (x ∷ M) a b u in-here      (in-there j) e =
    ⊥-elim (notT (any (λ y → eqI (HT.fst y) (HT.fst x)) M) (offsetsUniq M) u
                 (any-intro (λ y → eqI (HT.fst y) (HT.fst x)) M b j (subst (λ z → eqI z (HT.fst x) ≡ True) e (eqR (HT.fst x)))))
  uniq-eq (x ∷ M) a b u (in-there i) in-here      e =
    ⊥-elim (notT (any (λ y → eqI (HT.fst y) (HT.fst x)) M) (offsetsUniq M) u
                 (any-intro (λ y → eqI (HT.fst y) (HT.fst x)) M a i (subst (λ z → eqI z (HT.fst x) ≡ True) (sym e) (eqR (HT.fst x)))))
  uniq-eq (x ∷ M) a b u (in-there i) (in-there j) e = uniq-eq M a b (&&-r (not (any (λ y → eqI (HT.fst y) (HT.fst x)) M)) _ u) i j e

  -- a name's comparison, false: apart
  ft : True ≡ False → ⊥
  ft ()

  neq : ∀ (x y : String) → (x HP.== y) ≡ False → x ≡ y → ⊥
  neq x y h refl = ft (trans (sym (eqS-refl x)) h)

  -- ---------------------------------------------------------------------------
  -- The premises

  module AiP
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS : isSlot (regName (pSp P)) ≡ False)
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    (scW : regW (scSp sc) ≡ regW (pSp P))
    (pushP : ∀ c → push c ≡ + pPush P c)
    (spW21 : 21 ℕ.≤ PP.spW)
    (ovV   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g m → In g (HT.fst r) → (m ≡ rgName g → ⊥) → m ∉N lcOverlaps cfg (rgName g))
    (fitsV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → RegFile.Fits (RFof tv) (rgVar g))
    (sigNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → ∀ g → In g (HT.fst r) → (regName p ≡ rgName g → ⊥))
    (lkNS : ∀ l → pLink P ≡ HM.Just l → isSlot (regName l) ≡ False)
    (mdNS : ∀ m v → In (m HT., v) (pModes P) → isSlot (regName m) ≡ False)
    (ownEq : ∀ tv r → case1 tv ≡ HM.Just r → fiOwn (HT.fst (HT.snd r)) ≡ own (+ tv)) where

    open Prem pfresh spNS sigNS scW pushP spW21 using (module Call; cb-dir)
    open EPrem ovV fitsV sigNV pfresh spNS lkNS mdNS using (putVars; pv-ok; pv-frame; rv<)

    -- -------------------------------------------------------------------------
    -- One argument through the regions' writes

    module PV (tv : ℕ) (r′ : C1) (e′ : case1 tv ≡ HM.Just r′) (bs : Region → ℕ) (σi : St) where

      gs′ : List Region
      gs′ = HT.fst r′

      SubG : List Region → Set
      SubG gs = ∀ g → In g gs → In g gs′

      gpos : ∀ g → In g gs′ → 0 ℕ.< nB (rgW g)
      gpos g i = gpos-of (fBlocks (proj₁ (c1-rok tv r′ e′))) gs′ g (proj₂ (proj₂ (c1-rok tv r′ e′))) i

      -- a region of the argument's name: of its width, its bytes the value
      HR : Reg → ℕ → List Region → Set
      HR b x gs = ∀ g → In g gs → rgName g ≡ regName b → (rgW g ≡ regW b) × (regionV (bytes σi) (bs g) (nB (rgW g)) ≡ x)

      pvB2 : ∀ g gs (sub : SubG (g ∷ gs)) b x (ρ : Name → ℤ) (μ μ′ : ℕ → ℤ) → PP.OkAt tv ρ → HR b x (g ∷ gs)
           → PQ.ReadsAs b x (st (putVars tv gs bs σi ρ) μ′) → (q : Bool) → (regName b HP.== rgName g) ≡ q
           → PQ.ReadsAs b x (st (putVars tv (g ∷ gs) bs σi ρ) μ′)
      pvB2 g gs sub b x ρ μ μ′ ok H ih True eq =
        subst₂ (λ n w → mod2 (bits w) (RegFile.write (RFof tv) (rgVar g) (regionV (bytes σi) (bs g) (nB (rgW g))) (putVars tv gs bs σi ρ) n) ≡ x)
               (sym (eqS (regName b) (rgName g) eq)) (proj₁ (H g in-here (sym (eqS (regName b) (rgName g) eq))))
               (trans (RegFile.write-read (RFof tv) (rgVar g) _ (putVars tv gs bs σi ρ) (pv-ok tv gs bs σi ρ ok) (fitsV tv r′ e′ g (sub g in-here))
                                          (rv< (bytes σi) (bs g) (rgW g) (gpos g (sub g in-here))))
                      (proj₂ (H g in-here (sym (eqS (regName b) (rgName g) eq)))))
      pvB2 g gs sub b x ρ μ μ′ ok H ih False eq =
        trans (cong (mod2 (bits (regW b)))
                    (RegFile.frame (RFof tv) (rgVar g) _ (putVars tv gs bs σi ρ) (regName b) (ovV tv r′ e′ g (regName b) (sub g in-here) (neq (regName b) (rgName g) eq))))
              ih

      pvB : ∀ gs (sub : SubG gs) b x (ρ : Name → ℤ) (μ μ′ : ℕ → ℤ) → PP.OkAt tv ρ → HR b x gs
          → PQ.ReadsAs b x (st ρ μ) → PQ.ReadsAs b x (st (putVars tv gs bs σi ρ) μ′)
      pvB []       sub b x ρ μ μ′ ok H rd = rd
      pvB (g ∷ gs) sub b x ρ μ μ′ ok H rd =
        pvB2 g gs sub b x ρ μ μ′ ok H (pvB gs (λ h i → sub h (in-there i)) b x ρ μ μ′ ok (λ h i → H h (in-there i)) rd)
             (regName b HP.== rgName g) refl

    -- -------------------------------------------------------------------------
    -- At a call of (1) to a function of (1)

    nisj : ∀ (m : HM.Maybe Integer) → not (isJust m) ≡ True → m ≡ HM.Nothing
    nisj HM.Nothing _ = refl

    in-map2 : ∀ (a : Reg) x (xs : List Arg) → Σ Arg (λ x′ → In x′ xs × (a ≡ argReg x′)) → Σ Arg (λ x′ → In x′ (x ∷ xs) × (a ≡ argReg x′))
    in-map2 a x xs (x′ , i , e) = x′ , in-there i , e

    in-map : ∀ (a : Reg) (xs : List Arg) → In a (HP.map argReg xs) → Σ Arg (λ x → In x xs × (a ≡ argReg x))
    in-map a (x ∷ xs) in-here      = x , in-here , refl
    in-map a (x ∷ xs) (in-there i) = in-map2 a x xs (in-map a xs i)

    evsl2 : ∀ σ e (es : List Expr) {w : List ℕ}
          → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) e ≡ just v) × ((PP.evalR σ es ≡ just vs) × (w ≡ v ∷ vs))))
          → (∀ {vs} → PP.evalR σ es ≡ just vs → SameLen es vs) → SameLen (e ∷ es) w
    evsl2 σ e es (v , vs , _ , h , refl) ih = sl-cons (ih h)

    evsl : ∀ σ (es : List Expr) {vs : List ℕ} → PP.evalR σ es ≡ just vs → SameLen es vs
    evsl σ []       refl = sl-nil
    evsl σ (e ∷ es) h    = evsl2 σ e es (ev-cons _ _ h) (evsl σ es)

    module AC (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (gG : G) (t : Expr) (c : Conv) (xs : List Arg) (tv : ℕ) (r′ : C1) (e′ : case1 tv ≡ HM.Just r′)
              (σ τ σi : St) (ve ve′ : List ℕ) (stc : StatC k (t , c , xs)) (sa : SlotAcc r (s0g gG) (t , c , xs) σ)
              (ds : List String) (R : SRk k (HT.fst r) (s0g gG) (Dof gG) ds σ τ)
              (h1 : PP.evalR σ (HP.map argVal xs) ≡ just ve)
              (h2 : PP.evalR σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just ve′)
              (tin : In (+ tv) (callTargets pointed t))
              (nw : NoWrapS r (t , c , xs) σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c)
              (memE : ∀ a → bytes σi a ≡ PP.enterMem tv σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c a)
              (ρ : Name → ℤ) (okρ : PP.OkAt tv ρ) where

      so : FrameIO
      so = HT.fst (HT.snd r)

      sig : HM.Maybe (List Reg)
      sig = sigAt (lcSigs cfg) tv

      A : List Reg
      A = HP.map argReg xs

      args : List Reg
      args = callGs cfg tv xs ve

      avs : List ℕ
      avs = callGv cfg (regs σ) tv xs ve

      sE : ℕ
      sE = PP.entrySp σ args avs c

      ρ2 : Name → ℤ
      ρ2 = putVars tv (HT.fst r′) (baseOf sE) σi ρ

      sj : (noStkArgs xs ≡ True) × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) (depthOf xs) ≡ True)
      sj = subst (λ m → HM.maybe ⊤ (λ r″ → (noStkArgs xs ≡ True)
                         × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r″)) t c) (depthOf xs) ≡ True)) m)
                 e (proj₂ stc)

      aN2 : ∀ a → Σ Arg (λ x → In x xs × (a ≡ argReg x)) → nameOff (regName a) ≡ HM.Nothing
      aN2 a (x , i , refl) = nisj (nameOff (regName (argReg x))) (all-in (λ x′ → not (isJust (nameOff (regName (argReg x′))))) xs (proj₁ sj) i)

      aN : ∀ a → In a A → nameOff (regName a) ≡ HM.Nothing
      aN a i = aN2 a (in-map a xs i)

      -- the input's arguments: no slot's, no region's name
      argN2 : ∀ p → In p A ⊎ ParamOf sig p → nameOff (regName p) ≡ HM.Nothing
      argN2 p (inj₁ ia)            = aN p ia
      argN2 p (inj₂ (ps , es , ip)) = nslot-noff (regName p) (sigNS tv ps p es ip)

      argR3 : ∀ p → Σ Arg (λ x → In x xs × (p ≡ argReg x)) → ∀ gr → In gr (HT.fst r′) → regName p ≡ rgName gr → ⊥
      argR3 p (x , i , refl) gr gi eq = proj₁ stc x i tv r′ e′ gr gi eq

      argR2 : ∀ p → In p A ⊎ ParamOf sig p → ∀ gr → In gr (HT.fst r′) → regName p ≡ rgName gr → ⊥
      argR2 p (inj₁ ia)            gr gi eq = argR3 p (in-map p xs ia) gr gi eq
      argR2 p (inj₂ (ps , es , ip)) gr gi eq = sigNV tv r′ e′ tv ps p es ip gr gi eq

      -- the input's arguments' names: as they were
      argsKeep : ∀ (μ μ′ : ℕ → ℤ) p → In p args → regs (st ρ μ) (regName p) ≡ regs (st ρ2 μ′) (regName p)
      argsKeep μ μ′ p i =
        sym (pv-frame tv r′ e′ (HT.fst r′) (λ h j → j) (baseOf sE) σi ρ (regName p) (λ gr gi eq → argR2 p (callRegs-in sig A ve p i) gr gi eq))

      -- the input's memory at the callee's entry, off its slot arguments: the push's
      psSkip : ∀ (μ : ℕ → ℤ) a → SameLen args avs → PP.putSlots sE args avs μ a ≡ μ a
      psSkip μ a sl =
        subst₂ (λ G Z → PP.putSlots sE G Z μ a ≡ μ a) (LProps.++-identityʳ args) (LProps.++-identityʳ avs)
               (ps-skip PP.spW sE args [] avs [] μ a (λ p i → argN2 p (callRegs-in sig A ve p i)) sl)

      module PVc = PV tv r′ e′ (baseOf sE) σi

      module J (kd : Integer) (hk : depthOf xs ≡ HM.Just kd) where

        L : List (Integer HT.× Reg)
        L = fiStk so t c kd

        module CL = Call k r e gG t c xs tv σ kd hk ve h1 stc sa

        SF : ∀ cr → In cr L → CL.SlotF cr
        SF cr i = CL.slotF cr i

        c3 = CL.c3

        uq : offsetsUniq L ≡ True
        uq = &&-l (offsetsUniq L) _ (&&-r (all (slotFits push kd c) L) _ (&&-r (all (slotSide kd) L) _ c3))

        covers : all (λ e″ → all (coversOwn (L ++ fiGot so t c kd)) (own e″)) (callTargets pointed t) ≡ True
        covers =
          &&-r (HP.null L || ptrOk pointed isC2 t) _
            (&&-r (offsetsUniq L) _ (&&-r (all (slotFits push kd c) L) _ (&&-r (all (slotSide kd) L) _ c3)))

        inL : ∀ oc → In oc (L ++ fiGot so t c kd) → In oc L
        inL oc oi = subst (In oc) (trans (cong (L ++_) CL.gotNil) (app-nil L)) oi

        -- the slot's offset in the callee: at or above its sp0
        oNat2 : ∀ cr (i : In cr L) → dn ≡ True → Σ ℕ (λ e1 → HT.fst cr ≡ kd ℤ.+ + e1) → Σ ℕ (λ e1 → CL.SlotF.sf-o (SF cr i) ≡ + e1 ℤ.+ + pPush P c)
        oNat2 cr i e2 (e1 , hf) =
          e1 , o-eq kd (HT.fst cr) e1 (pPush P c) (CL.SlotF.sf-o (SF cr i)) hf
                    (trans (CL.SlotF.sf-oeq (SF cr i)) (cong (λ q → HT.fst cr ℤ.- q) (cb-dir True e2 kd c)))

        oNat : ∀ cr (i : In cr L) → dn ≡ True → Σ ℕ (λ e1 → CL.SlotF.sf-o (SF cr i) ≡ + e1 ℤ.+ + pPush P c)
        oNat cr i e2 = oNat2 cr i e2 (sub-nat kd (HT.fst cr) (le-ok (CL.sideD cr i e2)))

        -- the stack growing up: the slot's offset in the callee below its sp0
        offU2 : ∀ cr (i : In cr L) → dn ≡ False → Σ ℕ (λ e′ → kd ≡ (HT.fst cr ℤ.+ + nB (regW (HT.snd cr))) ℤ.+ + e′) → CL.SlotF.sf-o (SF cr i) ℤ.< + 0
        offU2 cr i e2 (e′ , hk) =
          negU (HT.fst cr) kd (nB (regW (HT.snd cr))) e′ (pPush P c) (CL.SlotF.sf-o (SF cr i)) hk
               (trans (CL.SlotF.sf-oeq (SF cr i)) (cong (λ q → HT.fst cr ℤ.- q) (cb-dir False e2 kd c))) (CL.SlotF.sf-pos (SF cr i))

        offU : ∀ cr (i : In cr L) → dn ≡ False → CL.SlotF.sf-o (SF cr i) ℤ.< + 0
        offU cr i e2 = offU2 cr i e2 (CL.kdU cr (sub-nat (HT.fst cr ℤ.+ bytesOf (regW (HT.snd cr))) kd (le-ok (CL.sideU cr i e2))))

        -- a region at an offset at or above sp0: not wholly below it
        endF2 : ∀ gr → 0 ℕ.< nB (rgW gr) → ∀ e1 P′ → rgOff gr ≡ + e1 ℤ.+ + P′ → leI (rgEnd gr) (+ 0) ≡ False
        endF2 gr pos e1 P′ ho =
          leI-F (rgEnd gr) (+ 0)
            (subst (+ 0 ℤ.<_)
                   (sym (trans (cong₂ ℤ._+_ ho (bytes-nat (rgW gr)))
                               (trans (cong (ℤ._+ + nB (rgW gr)) (sym (ℤP.pos-+ e1 P′))) (sym (ℤP.pos-+ (e1 ℕ.+ P′) (nB (rgW gr)))))))
                   (ℤ.+<+ (NP.<-≤-trans pos (NP.m≤n+m (nB (rgW gr)) (e1 ℕ.+ P′)))))

        -- the region of the slot's name: at the slot's offset
        offE : ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr) → rgOff gr ≡ CL.SlotF.sf-o (SF cr i)
        offE cr i gr gi ng =
          sym (eqI-ok′ (CL.SlotF.sf-o (SF cr i)) (rgOff gr)
                 (subst (λ m → HP.maybe True (λ o → eqI o (rgOff gr)) m ≡ True) (trans (cong nameOff ng) (CL.SlotF.sf-no (SF cr i))) (nm-off tv r′ e′ gr gi)))

        -- a region at the offset of a slot passed to the callee: not its own
        -- (a caller's slot), either way the stack grows
        locFg : ∀ (d : Bool) → dn ≡ d → ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr) → localAt (rgOff gr) (bytesOf (rgW gr)) ≡ False
        locFg True e2 cr i gr gi ng =
          subst (λ b → (if b then leI (addI (rgOff gr) (bytesOf (rgW gr))) (+ 0) else leI (+ 0) (rgOff gr)) ≡ False) (sym e2)
                (endF2 gr (PVc.gpos gr gi) (proj₁ (oNat cr i e2)) (pPush P c) (trans (offE cr i gr gi ng) (proj₂ (oNat cr i e2))))
        locFg False e2 cr i gr gi ng =
          subst (λ b → (if b then leI (addI (rgOff gr) (bytesOf (rgW gr))) (+ 0) else leI (+ 0) (rgOff gr)) ≡ False) (sym e2)
                (leI-F (+ 0) (rgOff gr) (subst (ℤ._< + 0) (sym (offE cr i gr gi ng)) (offU cr i e2)))

        locF : ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr) → localAt (rgOff gr) (bytesOf (rgW gr)) ≡ False
        locF = locFg dn refl

        -- its width: the slot's (an own slot, covered by the one passed)
        wid4 : ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr) → ∀ (cw : Integer HT.× W)
             → eqI (HT.fst cw) (rgOff gr) ≡ True → eqW (HT.snd cw) (rgW gr) ≡ True
             → Σ (Integer HT.× Reg) (λ oc → In oc (L ++ fiGot so t c kd) × ((nameOff (regName (HT.snd oc)) HP.== HM.Just (HT.fst cw) && eqW (regW (HT.snd oc)) (HT.snd cw)) ≡ True))
             → rgW gr ≡ regW (HT.snd cr)
        wid4 cr i gr gi ng cw pa pw (oc , oi , pq) =
          trans (sym (eqW-sound _ _ pw))
                (trans (sym (eqW-sound _ _ (&&-r (nameOff (regName (HT.snd oc)) HP.== HM.Just (HT.fst cw)) _ pq)))
                       (cong (λ z → regW (HT.snd z))
                             (uniq-eq L oc cr uq (inL oc oi) i
                                (zc (HT.fst oc) (HT.fst cr) (calleeBase push kd c)
                                    (trans (sym (CL.SlotF.sf-oeq (SF oc (inL oc oi))))
                                       (trans (jinjZ (trans (sym (CL.SlotF.sf-no (SF oc (inL oc oi)))) (mJ _ _ (&&-l _ _ pq))))
                                          (trans (eqI-ok′ _ _ pa)
                                             (trans (offE cr i gr gi ng) (CL.SlotF.sf-oeq (SF cr i))))))))))

        wid3 : ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr)
             → Σ (Integer HT.× W) (λ cw → In cw (fiOwn (HT.fst (HT.snd r′))) × ((eqI (HT.fst cw) (rgOff gr) && eqW (HT.snd cw) (rgW gr)) ≡ True))
             → rgW gr ≡ regW (HT.snd cr)
        wid3 cr i gr gi ng (cw , ci , pm) =
          wid4 cr i gr gi ng cw (&&-l _ _ pm) (&&-r (eqI (HT.fst cw) (rgOff gr)) _ pm)
            (any-in (λ oc → nameOff (regName (HT.snd oc)) HP.== HM.Just (HT.fst cw) && eqW (regW (HT.snd oc)) (HT.snd cw)) (L ++ fiGot so t c kd)
               (all-in (coversOwn (L ++ fiGot so t c kd)) (own (+ tv))
                  (all-in (λ e″ → all (coversOwn (L ++ fiGot so t c kd)) (own e″)) (callTargets pointed t) covers tin)
                  (subst (In cw) (ownEq tv r′ e′) ci)))

        wid : ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr) → rgW gr ≡ regW (HT.snd cr)
        wid cr i gr gi ng =
          wid3 cr i gr gi ng
            (any-in (λ cw → eqI (HT.fst cw) (rgOff gr) && eqW (HT.snd cw) (rgW gr)) (fiOwn (HT.fst (HT.snd r′)))
               (or-F-l _ _ (locF cr i gr gi ng)
                       (or-own tv r′ e′ gr gi)))

        slA : SameLen args avs
        slA = cg-len sig (regs σ) A ve (sl-av xs (evsl σ (HP.map argVal xs) h1))

        -- the callee's input memory at a slot's byte: the caller's
        bytesEq : ∀ cr (i : In cr L) j → j ℕ.< nB (regW (HT.snd cr)) → bytes σi (CL.yOf cr i ℕ.+ j) ≡ bytes σ (CL.yOf cr i ℕ.+ j)
        bytesEq cr i j j< =
          trans (memE (CL.yOf cr i ℕ.+ j)) (trans (psSkip _ (CL.yOf cr i ℕ.+ j) slA) (CL.pushMiss (CL.yOf cr i ℕ.+ j) (cr , i , j , j< , refl)))

        -- a load's value: its bytes' number
        ldV : ∀ cr (i : In cr L) → let W′ = regW (HT.snd cr) ; y = CL.yOf cr i in
              mod2 (bits W′) (ldF (bytes σ) y (accIdx W′)) ≡ sumB (λ j → byteN (bytes σ) (y ℕ.+ j)) (nB W′)
        ldV cr i =
          trans (cong (mod2 (bits (regW (HT.snd cr))))
                      (trans (cong (λ z → ldF (bytes σ) (CL.yOf cr i) (L.upTo z)) (idx-nB (regW (HT.snd cr)) (CL.SlotF.sf-pos (SF cr i))))
                             (load-sum (bytes σ) (CL.yOf cr i) (nB (regW (HT.snd cr))) (λ j _ → SRDef.s-hbσ R _))))
            (trans (mod2-id (bits (regW (HT.snd cr)))
                            (subst (λ z → sumB (λ j → byteN (bytes σ) (mod2 64 (+ CL.yOf cr i ℤ.+ + j))) (nB (regW (HT.snd cr))) ℕ.< 2 ℕ.^ z)
                                   (sym (bits-nB (regW (HT.snd cr)) (CL.SlotF.sf-pos (SF cr i))))
                                   (sumB-lt _ (nB (regW (HT.snd cr))) (λ j → byte< (bytes σ) _))))
                   (sumB-cong _ _ (nB (regW (HT.snd cr)))
                      (λ j j< → cong (byteN (bytes σ)) (low64 (CL.yOf cr i) j (NP.<-≤-trans (NP.+-monoʳ-< (CL.yOf cr i) j<) (CL.SlotF.sf-lim (SF cr i)))))))

        -- the region's base: the slot's address (no wrap)
        baseE2 : ∀ cr (i : In cr L) gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr)
               → Σ ℕ (λ n → (+ sE ℤ.+ CL.SlotF.sf-o (SF cr i) ≡ + n) × (n ℕ.+ nB (regW (HT.snd cr)) ℕ.≤ 2 ℕ.^ PP.spW))
               → baseOf sE gr ≡ CL.yOf cr i
        baseE2 cr i gr gi ng (n , hn , lim) =
          trans (cong (λ z → ℤ.∣ + sE ℤ.+ z ∣) (offE cr i gr gi ng))
                (trans (cong ℤ.∣_∣ hn)
                       (sym (trans (sym (CL.SlotF.sf-at (SF cr i)))
                                   (trans (cong (mod2 PP.spW) hn) (mod2-id PP.spW (NP.<-≤-trans (NP.m<m+n n (CL.SlotF.sf-pos (SF cr i))) lim))))))

        val : ∀ cr (i : In cr L) v → Meaning.eval (mach F σ) (argVal (mkA cr)) ≡ just v
            → ∀ gr → In gr (HT.fst r′) → rgName gr ≡ regName (HT.snd cr) → regionV (bytes σi) (baseOf sE gr) (nB (rgW gr)) ≡ v
        val cr i v hv gr gi ng =
          trans (cong₂ (λ b w → regionV (bytes σi) b (nB w))
                       (baseE2 cr i gr gi ng (nw kd hk cr i (CL.SlotF.sf-o (SF cr i)) (CL.SlotF.sf-no (SF cr i)))) (wid cr i gr gi ng))
                (trans (sumB-cong _ _ (nB (regW (HT.snd cr))) (λ j j< → cong (mod2 (ℕ.suc cp)) (bytesEq cr i j j<)))
                       (sym (trans (CL.hv-of cr i v hv) (ldV cr i))))

        -- the slot arguments: through the regions' writes
        pvBs2 : ∀ cr M (sub : ∀ c′ → In c′ (cr ∷ M) → In c′ L) {vb}
              → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) (argVal (mkA cr)) ≡ just v) × ((CL.EvM M vs) × (vb ≡ v ∷ vs))))
              → (∀ vs → CL.EvM M vs → ∀ (μ μ′ : ℕ → ℤ) → PQ.ArgsIn (CL.hs M) vs (st ρ μ) → PQ.ArgsIn (CL.hs M) vs (st ρ2 μ′))
              → ∀ (μ μ′ : ℕ → ℤ) → PQ.ArgsIn (CL.hs (cr ∷ M)) vb (st ρ μ) → PQ.ArgsIn (CL.hs (cr ∷ M)) vb (st ρ2 μ′)
        pvBs2 cr M sub (v , vs , hv , er , refl) ih μ μ′ (a , as) =
          subst (λ z → DB.if z then ⊤ else PQ.ReadsAs (HT.snd cr) v (st ρ2 μ′))
                (sym (noff-nsp (regName (HT.snd cr)) _ (CL.SlotF.sf-no (SF cr (sub cr in-here)))))
                (PVc.pvB (HT.fst r′) (λ h j → j) (HT.snd cr) v ρ μ μ′ okρ
                   (λ gr gi ng → wid cr (sub cr in-here) gr gi ng , val cr (sub cr in-here) v hv gr gi ng)
                   (subst (λ z → DB.if z then ⊤ else PQ.ReadsAs (HT.snd cr) v (st ρ μ))
                          (noff-nsp (regName (HT.snd cr)) _ (CL.SlotF.sf-no (SF cr (sub cr in-here)))) a))
          , ih vs er μ μ′ as

        pvBs : ∀ M (sub : ∀ c′ → In c′ M → In c′ L) vb → CL.EvM M vb → ∀ (μ μ′ : ℕ → ℤ)
             → PQ.ArgsIn (CL.hs M) vb (st ρ μ) → PQ.ArgsIn (CL.hs M) vb (st ρ2 μ′)
        pvBs []       sub vb hev μ μ′ h = tt
        pvBs (cr ∷ M) sub vb hev μ μ′ h =
          pvBs2 cr M sub (ev-cons _ _ hev) (λ vs er → pvBs M (λ c′ j → sub c′ (in-there j)) vs er) μ μ′ h

        bS2 : ∀ h → Σ (Integer HT.× Reg) (λ cr → In cr L × (h ≡ HT.snd cr)) → isSlot (regName h) ≡ True
        bS2 h (cr , i , refl) = noff-slot (regName (HT.snd cr)) _ (CL.SlotF.sf-no (SF cr i))

        bS : ∀ h → In h (CL.hs L) → isSlot (regName h) ≡ True
        bS h i = bS2 h (in-stk h L mkA (λ _ → refl) i)

        -- the arguments: the input's, then the slot arguments
        Args′ : List Reg
        Args′ = callGs cfg tv (xs ++ stkArgs sc so t c xs) ve′

        Avs′ : List ℕ
        Avs′ = callGv cfg (regs σ) tv (xs ++ stkArgs sc so t c xs) ve′

        gJ2 : ∀ vb → ve′ ≡ ve ++ vb → CL.EvM L vb → ∀ (μ′ : ℕ → ℤ)
            → (Args′ ≡ args L.++ CL.hs L) → (Avs′ ≡ avs L.++ vb)
            → PQ.ArgsIn args avs (st ρ μ′) × PQ.ArgsIn (CL.hs L) vb (st ρ μ′)
            → PQ.ArgsIn Args′ Avs′ (st ρ2 μ′)
        gJ2 vb q hev μ′ eqA eqV (pa , pb) =
          subst₂ (λ G Z → PQ.ArgsIn G Z (st ρ2 μ′)) (sym eqA) (sym eqV)
            (ai-app args avs (CL.hs L) vb (st ρ2 μ′) slA (ai-eq args avs (st ρ μ′) (st ρ2 μ′) (argsKeep μ′ μ′) pa) (pvBs L (λ c′ j → j) vb hev μ′ μ′ pb))

        cgJ : ∀ vb → CL.EvM L vb
            → (callRegs sig (A ++ CL.hs L) (ve ++ vb) ≡ args L.++ CL.hs L) × (callVals sig (regs σ) (A ++ CL.hs L) (ve ++ vb) ≡ avs L.++ vb)
        cgJ vb hev = cg-regs tv sig refl (sigNS tv) (regs σ) A ve (CL.hs L) vb (sl-av xs (evsl σ (HP.map argVal xs) h1)) (sl-av (HP.map mkA L) (evsl σ _ hev)) bS

        stkJ : stkArgs sc so t c xs ≡ HP.map mkA L
        stkJ = cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk

        gJ : Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((CL.EvM L vb) × SameLen (HP.map argVal xs) ve))
           → ∀ (μ′ : ℕ → ℤ) → (∀ μ → PQ.ArgsIn Args′ Avs′ (st ρ μ)) → PQ.ArgsIn Args′ Avs′ (st ρ2 μ′)
        gJ (vb , q , hev , slx) μ′ A0 =
          gJ2 vb q hev μ′
            (trans (cong₂ (λ S′ v′ → callGs cfg tv (xs ++ S′) v′) stkJ q) (trans (cong (λ G′ → callRegs sig G′ (ve ++ vb)) (map-app argReg xs (HP.map mkA L))) (proj₁ (cgJ vb hev))))
            (trans (cong₂ (λ S′ v′ → callGv cfg (regs σ) tv (xs ++ S′) v′) stkJ q) (trans (cong (λ G′ → callVals sig (regs σ) G′ (ve ++ vb)) (map-app argReg xs (HP.map mkA L))) (proj₂ (cgJ vb hev))))
            (ai-split args avs (CL.hs L) vb (st ρ μ′) slA
               (subst₂ (λ G Z → PQ.ArgsIn G Z (st ρ μ′))
                  (trans (cong₂ (λ S′ v′ → callGs cfg tv (xs ++ S′) v′) stkJ q) (trans (cong (λ G′ → callRegs sig G′ (ve ++ vb)) (map-app argReg xs (HP.map mkA L))) (proj₁ (cgJ vb hev))))
                  (trans (cong₂ (λ S′ v′ → callGv cfg (regs σ) tv (xs ++ S′) v′) stkJ q) (trans (cong (λ G′ → callVals sig (regs σ) G′ (ve ++ vb)) (map-app argReg xs (HP.map mkA L))) (proj₂ (cgJ vb hev))))
                  (A0 μ′)))

      -- no stack depth: no slot argument
      Args0 : List Reg
      Args0 = callGs cfg tv (xs ++ stkArgs sc so t c xs) ve′

      Avs0 : List ℕ
      Avs0 = callGv cfg (regs σ) tv (xs ++ stkArgs sc so t c xs) ve′

      slA0 : SameLen args avs
      slA0 = cg-len sig (regs σ) A ve (sl-av xs (evsl σ (HP.map argVal xs) h1))

      eq0 : depthOf xs ≡ HM.Nothing → ∀ vb → ve′ ≡ ve ++ vb → PP.evalR σ [] ≡ just vb
          → (Args0 ≡ args L.++ []) × (Avs0 ≡ avs L.++ [])
      eq0 hk vb q refl =
        trans (cong₂ (λ S′ v′ → callGs cfg tv (xs ++ S′) v′) (cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk) q)
              (trans (cong (λ G′ → callRegs sig G′ (ve ++ [])) (map-app argReg xs []))
                     (proj₁ (cg-regs tv sig refl (sigNS tv) (regs σ) A ve [] [] (sl-av xs (evsl σ (HP.map argVal xs) h1)) sl-nil (λ h ()))))
        , trans (cong₂ (λ S′ v′ → callGv cfg (regs σ) tv (xs ++ S′) v′) (cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk) q)
                (trans (cong (λ G′ → callVals sig (regs σ) G′ (ve ++ [])) (map-app argReg xs []))
                       (proj₂ (cg-regs tv sig refl (sigNS tv) (regs σ) A ve [] [] (sl-av xs (evsl σ (HP.map argVal xs) h1)) sl-nil (λ h ()))))

      gN2 : ∀ (μ′ : ℕ → ℤ) → (Args0 ≡ args L.++ []) × (Avs0 ≡ avs L.++ [])
          → (∀ μ → PQ.ArgsIn Args0 Avs0 (st ρ μ)) → PQ.ArgsIn Args0 Avs0 (st ρ2 μ′)
      gN2 μ′ (eqA , eqV) A0 =
        subst₂ (λ G Z → PQ.ArgsIn G Z (st ρ2 μ′)) (sym eqA) (sym eqV)
          (ai-app args avs [] [] (st ρ2 μ′) slA0
             (ai-eq args avs (st ρ μ′) (st ρ2 μ′) (argsKeep μ′ μ′)
                (proj₁ (ai-split args avs [] [] (st ρ μ′) slA0 (subst₂ (λ G Z → PQ.ArgsIn G Z (st ρ μ′)) eqA eqV (A0 μ′)))))
             tt)

      gN : depthOf xs ≡ HM.Nothing
         → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ [] ≡ just vb) × SameLen (HP.map argVal xs) ve))
         → ∀ (μ′ : ℕ → ℤ) → (∀ μ → PQ.ArgsIn Args0 Avs0 (st ρ μ)) → PQ.ArgsIn Args0 Avs0 (st ρ2 μ′)
      gN hk (vb , q , hev , slx) μ′ A0 = gN2 μ′ (eq0 hk vb q hev) A0

      h2S : ∀ S → stkArgs sc so t c xs ≡ S → PP.evalR σ (HP.map argVal xs ++ HP.map argVal S) ≡ just ve′
      h2S S hS = subst (λ z → PP.evalR σ z ≡ just ve′) (trans (cong (λ S′ → HP.map argVal (xs ++ S′)) hS) (map-app argVal xs S)) h2

      gM : ∀ (m : HM.Maybe Integer) → depthOf xs ≡ m → ∀ (μ′ : ℕ → ℤ) → (∀ μ → PQ.ArgsIn Args0 Avs0 (st ρ μ)) → PQ.ArgsIn Args0 Avs0 (st ρ2 μ′)
      gM (HM.Just kd) hk =
        J.gJ kd hk (ev-app σ (HP.map argVal xs) (HP.map argVal (HP.map mkA (fiStk so t c kd))) (h2S _ (cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk)) h1)
      gM HM.Nothing   hk = gN hk (ev-app σ (HP.map argVal xs) [] (h2S [] (cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk)) h1)

    -- entry-args, of a call's CallAt (with the written file's Ok, entry-regs's)
    ai11C : ∀ {k r r′ g t c′ xs tv c σ args avs τ args′ avs′ σi} → case1 k ≡ HM.Just r → case1 tv ≡ HM.Just r′
          → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
          → ∀ (ρ : Name → ℤ) → PP.OkAt tv ρ → (∀ μ → PQ.ArgsIn args′ avs′ (st ρ μ))
          → PQ.ArgsIn args′ avs′ (st (putVars tv (HT.fst r′) (baseOf (PP.entrySp σ args avs c)) σi ρ) (PQ.enterMem tv τ args′ avs′ c))
    ai11C {k} {r} {r′} {g} {t} {c′} {xs} {tv} {c} {σ} {τ = τ} {σi = σi} e e′
          (stc , refl , (ff , sa , ck , slin , tin , nw , _) , (ds , R) , ve , ve′ , h1 , h2 , refl , refl , refl , refl) en ρ okρ A0 =
      AC.gM k r e g t c xs tv r′ e′ σ τ σi ve ve′ stc sa ds R h1 h2 (tin r′ e′) nw (proj₁ en) ρ okρ (depthOf xs) refl _ A0

