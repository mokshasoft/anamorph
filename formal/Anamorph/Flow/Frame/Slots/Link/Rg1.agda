-- framePass step 3's link (plan 0.16 §3): the callee's registers at a call
-- of a function of (1), rg1 of Link/Entry.agda's Ent1. The output's
-- callee is given the input's registers with each slot argument written:
-- a slot argument reads as passed (room in its name in the callee's file),
-- every other name as the input's.

-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Rg1 (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; all; List; []; _∷_; _++_; Integer; String; iFoldableList; iEqChar; iIsStringString; IsString; fromString)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; sym; trans; cong; cong₂)
import Data.Bool.Base as DB
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (just)
import Data.Nat.Properties as NP

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Prim using (eqI; leI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs)
open import Anamorph.Flow.Sem using (St; st; regs; Floats; RegFile; Name; callGs; callGv; callRegs; callVals; sigAt; slotRegs; slotVals; paramVal; mach)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Sem.Params using (callRegs-in; ParamOf)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.FixCall using (params; isSlot; nameOff)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (&&-l; &&-r; all-in; zback)
open import Anamorph.Flow.Prop.EqE using (eqI-ok′)
open import Haskell.Data.Maybe using (isJust)
open import Data.Maybe.Base using (Maybe) renaming (map to mapM)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Ent1 cp dn using (module SlotsEnt1)
import Data.List.Base as L
import Data.List.Properties as LProps
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (hl-app; slotRegs-app; slotVals-app; slot-len; sl-map; sr-all; sv-all; map-pv; noff-slot; noff-nsp)
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn using (any-intro; T→≡; tf)

module SlotsRg1 (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2
  open SlotsEnt1 cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using (mkA; map-app; in-stk; sl-av; ev-cons; ev-app; nk-of; in-app-l)

  -- ---------------------------------------------------------------------------
  -- Lists of registers written, read and appended

  -- names pairwise apart
  Distinct : List Reg → Set
  Distinct []      = ⊤
  Distinct (b ∷ B) = (∀ b′ → In b′ B → regName b′ ≡ regName b → ⊥) × Distinct B

  -- each value in its register's width
  Below : List Reg → List ℕ → Set
  Below (b ∷ B) (x ∷ X) = (x ℕ.< 2 ℕ.^ bits (regW b)) × Below B X
  Below (b ∷ B) []      = ⊤
  Below []      _       = ⊤

  sl-app : ∀ {A B : Set} (xs : List A) (ys : List B) (zs : List A) (ws : List B) → SameLen xs ys → SameLen zs ws → SameLen (xs L.++ zs) (ys L.++ ws)
  sl-app [] [] zs ws sl-nil l = l
  sl-app (x ∷ xs) (y ∷ ys) zs ws (sl-cons l) m = sl-cons (sl-app xs ys zs ws l m)


  -- the input's arguments' reads, in the output's program
  pq : ∀ B X σ → PP.ArgsIn B X σ → PQ.ArgsIn B X σ
  pq (b ∷ B) (x ∷ X) σ (h , t) = h , pq B X σ t
  pq (b ∷ B) []      σ _       = tt
  pq []      X       σ _       = tt

  -- reads from two files alike at the registers' names: the same
  ai-hd : ∀ g x (σ1 σ2 : St) → regs σ1 (regName g) ≡ regs σ2 (regName g)
        → DB.if regName g HP.== "@sp" then ⊤ else PQ.ReadsAs g x σ1 → DB.if regName g HP.== "@sp" then ⊤ else PQ.ReadsAs g x σ2
  ai-hd g x σ1 σ2 eq a = subst (λ z → DB.if regName g HP.== "@sp" then ⊤ else (mod2 (bits (regW g)) z ≡ x)) eq a

  ai-eq : ∀ B X (σ1 σ2 : St) → (∀ g → In g B → regs σ1 (regName g) ≡ regs σ2 (regName g)) → PQ.ArgsIn B X σ1 → PQ.ArgsIn B X σ2
  ai-eq (b ∷ B) (x ∷ X) σ1 σ2 h (a , t) = ai-hd b x σ1 σ2 (h b in-here) a , ai-eq B X σ1 σ2 (λ g i → h g (in-there i)) t
  ai-eq (b ∷ B) []      σ1 σ2 h _       = tt
  ai-eq []      X       σ1 σ2 h _       = tt

  ai-app : ∀ A V B X σ → SameLen A V → PQ.ArgsIn A V σ → PQ.ArgsIn B X σ → PQ.ArgsIn (A L.++ B) (V L.++ X) σ
  ai-app []      []      B X σ sl-nil      _       b = b
  ai-app (a ∷ A) (v ∷ V) B X σ (sl-cons l) (h , t) b = h , ai-app A V B X σ l t b

  module Wr (RF : RegFile cfg) where
    open RegFile RF using (write; write-ok; frame; write-room; Room) renaming (Ok to OkR)

    -- each register written its value, the last one first
    wrs : List Reg → List ℕ → (Name → ℤ) → (Name → ℤ)
    wrs (b ∷ B) (x ∷ X) ρ = write b x (wrs B X ρ)
    wrs (b ∷ B) []      ρ = ρ
    wrs []      X       ρ = ρ

    wrs-ok : ∀ B X ρ → OkR ρ → OkR (wrs B X ρ)
    wrs-ok (b ∷ B) (x ∷ X) ρ o = write-ok b x (wrs B X ρ) (wrs-ok B X ρ o)
    wrs-ok (b ∷ B) []      ρ o = o
    wrs-ok []      X       ρ o = o

    wrs-fr : ∀ B X ρ n → (∀ b → In b B → n ∉N lcOverlaps cfg (regName b)) → wrs B X ρ n ≡ ρ n
    wrs-fr (b ∷ B) (x ∷ X) ρ n h = trans (frame b x (wrs B X ρ) n (h b in-here)) (wrs-fr B X ρ n (λ b′ i → h b′ (in-there i)))
    wrs-fr (b ∷ B) []      ρ n h = refl
    wrs-fr []      X       ρ n h = refl

    rd-hd : ∀ b x B X ρ μ → OkR ρ → (regName b HP.== "@sp") ≡ False → Room b → x ℕ.< 2 ℕ.^ bits (regW b)
          → DB.if regName b HP.== "@sp" then ⊤ else PQ.ReadsAs b x (st (write b x (wrs B X ρ)) μ)
    rd-hd b x B X ρ μ ok nsp rm lt =
      subst (λ z → DB.if z then ⊤ else (mod2 (bits (regW b)) (write b x (wrs B X ρ) (regName b)) ≡ x)) (sym nsp)
            (write-room b x (wrs B X ρ) (wrs-ok B X ρ ok) rm lt)

    -- each register written reads as its value
    rd : ∀ B X ρ μ → OkR ρ → Distinct B → (∀ b → In b B → (regName b HP.== "@sp") ≡ False) → (∀ b → In b B → Room b) → Below B X
       → (∀ b n → In b B → (n ≡ regName b → ⊥) → n ∉N lcOverlaps cfg (regName b))
       → PQ.ArgsIn B X (st (wrs B X ρ) μ)
    rd (b ∷ B) (x ∷ X) ρ μ ok (nb , dB) nsp rm (lt , bl) ov =
      rd-hd b x B X ρ μ ok (nsp b in-here) (rm b in-here) lt
      , ai-eq B X (st (wrs B X ρ) μ) (st (write b x (wrs B X ρ)) μ)
              (λ g i → sym (frame b x (wrs B X ρ) (regName g) (ov b (regName g) in-here (nb g i))))
              (rd B X ρ μ ok dB (λ b′ i → nsp b′ (in-there i)) (λ b′ i → rm b′ (in-there i)) bl (λ b′ n i → ov b′ n (in-there i)))
    rd (b ∷ B) []      ρ μ ok d nsp rm bl ov = tt
    rd []      X       ρ μ ok d nsp rm bl ov = tt

  -- ---------------------------------------------------------------------------
  -- A call's output arguments: the input's, then the slot arguments

  cg-regs : ∀ tv (sig : HM.Maybe (List Reg)) → sigAt (lcSigs cfg) tv ≡ sig
          → (∀ ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
          → ∀ (ρ : Name → ℤ) A V B X → SameLen A V → SameLen B X → (∀ h → In h B → isSlot (regName h) ≡ True)
          → (callRegs sig (A ++ B) (V ++ X) ≡ callRegs sig A V L.++ B) × (callVals sig ρ (A ++ B) (V ++ X) ≡ callVals sig ρ A V L.++ X)
  cg-regs tv HM.Nothing   es ns ρ A V B X la lb hs = hl-app A B , hl-app V X
  cg-regs tv (HM.Just ps) es ns ρ A V B X la lb hs =
    trans (cong (params ps L.++_) (trans (slotRegs-app A V B X la) (trans (cong (slotRegs A V ++_) (sr-all B X lb hs)) (hl-app (slotRegs A V) B))))
          (sym (LProps.++-assoc (params ps) (slotRegs A V) B))
    , trans (cong₂ L._++_ (map-pv ρ A V B X la hs (params ps) (λ p i → ns ps p es i))
                          (trans (slotVals-app A V B X la) (trans (cong (slotVals A V ++_) (sv-all B X lb hs)) (hl-app (slotVals A V) X))))
            (sym (LProps.++-assoc (HP.map (paramVal ρ A V) (params ps)) (slotVals A V) X))

  cg-len : ∀ (sig : HM.Maybe (List Reg)) (ρ : Name → ℤ) A V → SameLen A V → SameLen (callRegs sig A V) (callVals sig ρ A V)
  cg-len HM.Nothing   ρ A V l = l
  cg-len (HM.Just ps) ρ A V l = sl-app (params ps) (HP.map (paramVal ρ A V) (params ps)) (slotRegs A V) (slotVals A V) (sl-map _ (params ps)) (slot-len A V l)

  -- ---------------------------------------------------------------------------
  -- The registers given, from the facts of the slot arguments

  nj : ∀ {o : Integer} → HM.Nothing ≡ HM.Just o → ⊥
  nj ()

  ft : False ≡ True → ⊥
  ft ()

  module RgP
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    -- a slot's name overlaps no other name (Model: no rows hold one)
    (slotSelf : ∀ s n → isSlot s ≡ True → (n ≡ s → ⊥) → n ∉N lcOverlaps cfg s)
    -- each slot a call of (1) passes has room in the name in every
    -- function's file (its width of the name at least the slot's, or none)
    (roomS : ∀ k r → case1 k ≡ HM.Just r → ∀ t c xs tv kd → (∀ r′ → case1 tv ≡ HM.Just r′ → In (+ tv) (callTargets pointed t)) → depthOf xs ≡ HM.Just kd
           → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c kd) → RegFile.Room (RFof tv) (HT.snd cr)) where

    module Core (tv : ℕ) (ρ0 : Name → ℤ) (A : List Reg) (V : List ℕ) (B : List Reg) (X : List ℕ)
                (la : SameLen A V) (lb : SameLen B X)
                (aN : ∀ a → In a A → nameOff (regName a) ≡ HM.Nothing)
                (bJ : ∀ b → In b B → Σ Integer (λ o → nameOff (regName b) ≡ HM.Just o))
                (dB : Distinct B) (rm : ∀ b → In b B → RegFile.Room (RFof tv) b) (bl : Below B X)
                (σi : St) (ok : PP.OkAt tv (regs σi))
                (ai : PP.ArgsIn (callRegs (sigAt (lcSigs cfg) tv) A V) (callVals (sigAt (lcSigs cfg) tv) ρ0 A V) σi) where

      open Wr (RFof tv)

      sig : HM.Maybe (List Reg)
      sig = sigAt (lcSigs cfg) tv

      bS : ∀ b → In b B → isSlot (regName b) ≡ True
      bS b i = noff-slot (regName b) (proj₁ (bJ b i)) (proj₂ (bJ b i))

      ρ : Name → ℤ
      ρ = wrs B X (regs σi)

      -- a name apart from each slot argument's: as the input's
      apartN : ∀ n → (∀ b → In b B → n ≡ regName b → ⊥) → ρ n ≡ regs σi n
      apartN n h = wrs-fr B X (regs σi) n (λ b i → slotSelf (regName b) n (bS b i) (h b i))

      nonSlot : ∀ n → isSlot n ≡ False → ρ n ≡ regs σi n
      nonSlot n ns = apartN n (λ b i e → ft (trans (sym (subst (λ z → isSlot z ≡ False) e ns)) (bS b i)))

      -- the input's arguments: of no slot argument's name
      argA : ∀ g b → In b B → regName g ≡ regName b → In g A ⊎ ParamOf sig g → ⊥
      argA g b j e (inj₁ ia) = nj (trans (sym (aN g ia)) (trans (cong nameOff e) (proj₂ (bJ b j))))
      argA g b j e (inj₂ (ps , es , ip)) = ft (trans (sym (sigNS tv ps g es ip)) (trans (cong isSlot e) (bS b j)))

      argApart : ∀ g → In g (callRegs sig A V) → ∀ b → In b B → regName g ≡ regName b → ⊥
      argApart g i b j e = argA g b j e (callRegs-in sig A V g i)

      out : ∀ μ → PQ.ArgsIn (callRegs sig (A ++ B) (V ++ X)) (callVals sig ρ0 (A ++ B) (V ++ X)) (st ρ μ)
      out μ =
        subst₂ (λ G Z → PQ.ArgsIn G Z (st ρ μ))
               (sym (proj₁ (cg-regs tv sig refl (sigNS tv) ρ0 A V B X la lb bS)))
               (sym (proj₂ (cg-regs tv sig refl (sigNS tv) ρ0 A V B X la lb bS)))
               (ai-app (callRegs sig A V) (callVals sig ρ0 A V) B X (st ρ μ) (cg-len sig ρ0 A V la)
                  (ai-eq (callRegs sig A V) (callVals sig ρ0 A V) σi (st ρ μ) (λ g i → sym (apartN (regName g) (argApart g i)))
                         (pq (callRegs sig A V) (callVals sig ρ0 A V) σi ai))
                  (rd B X (regs σi) μ ok dB (λ b i → noff-nsp (regName b) (proj₁ (bJ b i)) (proj₂ (bJ b i))) rm bl
                      (λ b n i ne → slotSelf (regName b) n (bS b i) ne)))

    coreG : ∀ tv (ρ0 : Name → ℤ) A V B X → SameLen A V → SameLen B X
          → (∀ a → In a A → nameOff (regName a) ≡ HM.Nothing) → (∀ b → In b B → Σ Integer (λ o → nameOff (regName b) ≡ HM.Just o))
          → Distinct B → (∀ b → In b B → RegFile.Room (RFof tv) b) → Below B X
          → (σi : St) → PP.OkAt tv (regs σi) → PP.ArgsIn (callRegs (sigAt (lcSigs cfg) tv) A V) (callVals (sigAt (lcSigs cfg) tv) ρ0 A V) σi
          → Σ (Name → ℤ) (λ ρ → PP.OkAt tv ρ × ((∀ n → isSlot n ≡ False → ρ n ≡ regs σi n)
                                × (∀ μ → PQ.ArgsIn (callRegs (sigAt (lcSigs cfg) tv) (A ++ B) (V ++ X)) (callVals (sigAt (lcSigs cfg) tv) ρ0 (A ++ B) (V ++ X)) (st ρ μ))))
    coreG tv ρ0 A V B X la lb aN bJ dB rm bl σi ok ai =
      Core.ρ tv ρ0 A V B X la lb aN bJ dB rm bl σi ok ai
      , Wr.wrs-ok (RFof tv) B X (regs σi) ok
      , Core.nonSlot tv ρ0 A V B X la lb aN bJ dB rm bl σi ok ai
      , Core.out tv ρ0 A V B X la lb aN bJ dB rm bl σi ok ai

    -- -------------------------------------------------------------------------
    -- At a call of a function of (1)

    nisj : ∀ (m : HM.Maybe Integer) → not (isJust m) ≡ True → m ≡ HM.Nothing
    nisj HM.Nothing _ = refl

    in-map2 : ∀ (a : Reg) x (xs : List Arg) → Σ Arg (λ x′ → In x′ xs × (a ≡ argReg x′)) → Σ Arg (λ x′ → In x′ (x ∷ xs) × (a ≡ argReg x′))
    in-map2 a x xs (x′ , i , e) = x′ , in-there i , e

    in-map : ∀ (a : Reg) (xs : List Arg) → In a (HP.map argReg xs) → Σ Arg (λ x → In x xs × (a ≡ argReg x))
    in-map a (x ∷ xs) in-here      = x , in-here , refl
    in-map a (x ∷ xs) (in-there i) = in-map2 a x xs (in-map a xs i)

    eqR : ∀ a → eqI a a ≡ True
    eqR (+ m)        = T→≡ _ (NP.≡⇒≡ᵇ m m refl)
    eqR ℤ.-[1+ m ]   = T→≡ _ (NP.≡⇒≡ᵇ m m refl)

    zc : ∀ a b d → a ℤ.- d ≡ b ℤ.- d → a ≡ b
    zc a b d h = trans (sym (zback d a)) (trans (cong (λ z → d ℤ.+ z) h) (zback d b))

    jinjZ : ∀ {a b : Integer} → HM.Just a ≡ HM.Just b → a ≡ b
    jinjZ refl = refl

    so-m : ∀ (m : HM.Maybe Integer) q → HP.maybe False (λ n → eqI n q) m ≡ True → Σ ℤ (λ o → (m ≡ HM.Just o) × (o ≡ q))
    so-m (HM.Just o) q h = o , refl , eqI-ok′ o q h

    evsl : ∀ σ (es : List Expr) {vs : List ℕ} → PP.evalR σ es ≡ just vs → SameLen es vs
    evsl2 : ∀ σ e (es : List Expr) {w : List ℕ}
          → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) e ≡ just v) × ((PP.evalR σ es ≡ just vs) × (w ≡ v ∷ vs))))
          → SameLen (e ∷ es) w
    evsl σ []       refl = sl-nil
    evsl σ (e ∷ es) h    = evsl2 σ e es (ev-cons _ _ h)
    evsl2 σ e es (v , vs , _ , h , refl) = sl-cons (evsl σ es h)

    -- a load's value: in its width
    ldB : ∀ w (g : ℕ → ℤ) (m : Maybe ℕ) {v : ℕ} → mapM (λ x → mod2 w (g x)) m ≡ just v → v ℕ.< 2 ℕ.^ w
    ldB w g (just x) refl = mod2-< w (g x)

    ldM : ∀ σ w a {v : ℕ} → Meaning.eval (mach F σ) (MemE w a) ≡ just v → v ℕ.< 2 ℕ.^ bits w
    ldM σ w a h = ldB (bits w) (Meaning.load (mach F σ) (bits w)) (Meaning.eval (mach F σ) a) h

    module RC (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (t : Expr) (c : Conv) (xs : List Arg) (tv : ℕ) (σ σi : St) (ve ve′ : List ℕ)
              (stc : StatC k (t , c , xs)) (tin : TgtIn tv t)
              (h1 : PP.evalR σ (HP.map argVal xs) ≡ just ve)
              (h2 : PP.evalR σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just ve′)
              (ok : PP.OkAt tv (regs σi)) (ai : PP.ArgsIn (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) σi)
              -- (the program's check, for the target: room in its file)
              (roomS : ∀ kd → depthOf xs ≡ HM.Just kd → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c kd) → RegFile.Room (RFof tv) (HT.snd cr)) where

      so : FrameIO
      so = HT.fst (HT.snd r)

      SJ : Set
      SJ = (noStkArgs xs ≡ True) × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) (depthOf xs) ≡ True)

      sj : SJ
      sj = subst (λ m → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True)
                         × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c) (depthOf xs) ≡ True)) m)
                 e (proj₂ stc)

      aN2 : ∀ a → Σ Arg (λ x → In x xs × (a ≡ argReg x)) → nameOff (regName a) ≡ HM.Nothing
      aN2 a (x , i , refl) = nisj (nameOff (regName (argReg x))) (all-in (λ x′ → not (isJust (nameOff (regName (argReg x′))))) xs (proj₁ sj) i)

      aN : ∀ a → In a (HP.map argReg xs) → nameOff (regName a) ≡ HM.Nothing
      aN a i = aN2 a (in-map a xs i)

      Goal : Set
      Goal = Σ (Name → ℤ) (λ ρ → PP.OkAt tv ρ × ((∀ n → isSlot n ≡ False → ρ n ≡ regs σi n)
                            × (∀ μ → PQ.ArgsIn (callGs cfg tv (xs ++ stkArgs sc so t c xs) ve′) (callGv cfg (regs σ) tv (xs ++ stkArgs sc so t c xs) ve′) (st ρ μ))))

      fin2 : ∀ (S : List Arg) vb → stkArgs sc so t c xs ≡ S → ve′ ≡ ve ++ vb
           → Σ (Name → ℤ) (λ ρ → PP.OkAt tv ρ × ((∀ n → isSlot n ≡ False → ρ n ≡ regs σi n)
                 × (∀ μ → PQ.ArgsIn (callRegs (sigAt (lcSigs cfg) tv) (HP.map argReg xs ++ HP.map argReg S) (ve ++ vb))
                                    (callVals (sigAt (lcSigs cfg) tv) (regs σ) (HP.map argReg xs ++ HP.map argReg S) (ve ++ vb)) (st ρ μ))))
           → Goal
      fin2 S vb hS hv (ρ , o , ns , out) =
        ρ , o , ns ,
        λ μ → subst₂ (λ S′ v′ → PQ.ArgsIn (callGs cfg tv (xs ++ S′) v′) (callGv cfg (regs σ) tv (xs ++ S′) v′) (st ρ μ)) (sym hS) (sym hv)
                (subst (λ G′ → PQ.ArgsIn (callRegs (sigAt (lcSigs cfg) tv) G′ (ve ++ vb)) (callVals (sigAt (lcSigs cfg) tv) (regs σ) G′ (ve ++ vb)) (st ρ μ))
                       (sym (map-app argReg xs S)) (out μ))

      fin : ∀ (S : List Arg) vb → stkArgs sc so t c xs ≡ S → ve′ ≡ ve ++ vb → SameLen (HP.map argVal xs) ve → SameLen (HP.map argReg S) vb
          → (∀ b → In b (HP.map argReg S) → Σ Integer (λ o → nameOff (regName b) ≡ HM.Just o))
          → Distinct (HP.map argReg S) → (∀ b → In b (HP.map argReg S) → RegFile.Room (RFof tv) b) → Below (HP.map argReg S) vb → Goal
      fin S vb hS hv slx sls bJ dB rm bl =
        fin2 S vb hS hv (coreG tv (regs σ) (HP.map argReg xs) ve (HP.map argReg S) vb (sl-av xs slx) sls aN bJ dB rm bl σi ok ai)

      h2S : ∀ S → stkArgs sc so t c xs ≡ S → PP.evalR σ (HP.map argVal xs ++ HP.map argVal S) ≡ just ve′
      h2S S hS = subst (λ z → PP.evalR σ z ≡ just ve′) (trans (cong (λ S′ → HP.map argVal (xs ++ S′)) hS) (map-app argVal xs S)) h2

      stkE : ∀ (m : HM.Maybe Integer) → depthOf xs ≡ m → stkArgs sc so t c xs ≡ HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′)) m
      stkE m hk = cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk

      -- no stack depth: no slot argument
      gN : depthOf xs ≡ HM.Nothing
         → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ [] ≡ just vb) × SameLen (HP.map argVal xs) ve)) → Goal
      gN hk (vb , q , refl , slx) = fin [] [] (stkE HM.Nothing hk) q slx sl-nil (λ b ()) tt (λ b ()) tt

      module J (kd : Integer) (hk : depthOf xs ≡ HM.Just kd) where

        L : List (Integer HT.× Reg)
        L = fiStk so t c kd

        cso : callSlotsOk push pointed own isC2 so t c kd ≡ True
        cso = subst (λ d → HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) d ≡ True) hk (proj₂ sj)

        c2 : (HP.null (fiGot so t c kd) && (all (slotSide kd) L && (all (slotFits push kd c) L
               && (offsetsUniq L && ((HP.null L || ptrOk pointed isC2 t) && all (λ e′ → all (coversOwn (L ++ fiGot so t c kd)) (own e′)) (callTargets pointed t)))))) ≡ True
        c2 = &&-r (all (slotName1 push kd c) (L ++ fiGot so t c kd)) _ cso

        uq : offsetsUniq L ≡ True
        uq = &&-l (offsetsUniq L) _ (&&-r (all (slotFits push kd c) L) _ (&&-r (all (slotSide kd) L) _ (&&-r (HP.null (fiGot so t c kd)) _ c2)))

        -- a slot's name: its offset from the callee's sp0
        nm : ∀ cr → In cr L → Σ ℤ (λ o → (nameOff (regName (HT.snd cr)) ≡ HM.Just o) × (o ≡ HT.fst cr ℤ.- calleeBase push kd c))
        nm cr i = so-m (nameOff (regName (HT.snd cr))) (HT.fst cr ℤ.- calleeBase push kd c)
                       (all-in (slotName1 push kd c) (L ++ fiGot so t c kd) (&&-l (all (slotName1 push kd c) (L ++ fiGot so t c kd)) _ cso)
                               (in-app-l L (fiGot so t c kd) i))

        sameOff : ∀ cr cr′ → In cr L → In cr′ L → regName (HT.snd cr′) ≡ regName (HT.snd cr) → HT.fst cr′ ≡ HT.fst cr
        sameOff cr cr′ i i′ eq =
          zc (HT.fst cr′) (HT.fst cr) (calleeBase push kd c)
             (trans (sym (proj₂ (proj₂ (nm cr′ i′))))
                    (trans (jinjZ (trans (sym (proj₁ (proj₂ (nm cr′ i′)))) (trans (cong nameOff eq) (proj₁ (proj₂ (nm cr i))))))
                           (proj₂ (proj₂ (nm cr i)))))

        notT : ∀ (a b : Bool) → (not a && b) ≡ True → a ≡ True → ⊥
        notT True b () _

        dist2 : ∀ cr M → (∀ c′ → In c′ (cr ∷ M) → In c′ L) → offsetsUniq (cr ∷ M) ≡ True → ∀ b′ → Σ (Integer HT.× Reg) (λ cr′ → In cr′ M × (b′ ≡ HT.snd cr′))
              → regName b′ ≡ regName (HT.snd cr) → ⊥
        dist2 cr M sub u b′ (cr′ , i , refl) eq =
          notT (any (λ x → eqI (HT.fst x) (HT.fst cr)) M) (offsetsUniq M) u
               (any-intro (λ x → eqI (HT.fst x) (HT.fst cr)) M cr′ i
                  (subst (λ z → eqI z (HT.fst cr) ≡ True) (sym (sameOff cr cr′ (sub cr in-here) (sub cr′ (in-there i)) eq)) (eqR (HT.fst cr))))

        dist : ∀ M → (∀ c′ → In c′ M → In c′ L) → offsetsUniq M ≡ True → Distinct (HP.map argReg (HP.map mkA M))
        dist []       sub u = tt
        dist (cr ∷ M) sub u =
          (λ b′ i eq → dist2 cr M sub u b′ (in-stk b′ M mkA (λ _ → refl) i) eq)
          , dist M (λ c′ i → sub c′ (in-there i)) (&&-r (not (any (λ x → eqI (HT.fst x) (HT.fst cr)) M)) _ u)

        bel2 : ∀ cr M {vb} → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) (argVal (mkA cr)) ≡ just v)
                                                    × ((PP.evalR σ (HP.map argVal (HP.map mkA M)) ≡ just vs) × (vb ≡ v ∷ vs))))
             → (∀ vs → PP.evalR σ (HP.map argVal (HP.map mkA M)) ≡ just vs → Below (HP.map argReg (HP.map mkA M)) vs)
             → Below (HP.map argReg (HP.map mkA (cr ∷ M))) vb
        bel2 cr M (v , vs , ev , er , refl) ih =
          ldM σ (regW (HT.snd cr)) (spPlus sc (HT.fst cr)) ev
          , ih vs er

        bel : ∀ M vb → PP.evalR σ (HP.map argVal (HP.map mkA M)) ≡ just vb → Below (HP.map argReg (HP.map mkA M)) vb
        bel []       vb h = tt
        bel (cr ∷ M) vb h = bel2 cr M (ev-cons _ _ h) (bel M)

        rmB2 : ∀ b → Σ (Integer HT.× Reg) (λ cr → In cr L × (b ≡ HT.snd cr)) → RegFile.Room (RFof tv) b
        rmB2 b (cr , i , refl) = roomS kd hk cr i

        rmB : ∀ b → In b (HP.map argReg (HP.map mkA L)) → RegFile.Room (RFof tv) b
        rmB b i = rmB2 b (in-stk b L mkA (λ _ → refl) i)

        gJ : Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ (HP.map argVal (HP.map mkA L)) ≡ just vb) × SameLen (HP.map argVal xs) ve)) → Goal
        gJ (vb , q , hev , slx) =
          fin (HP.map mkA L) vb (stkE (HM.Just kd) hk) q slx (sl-av (HP.map mkA L) (evsl σ _ hev))
              (λ b i → nk-of so t c kd cso b i) (dist L (λ c′ i → i) uq) rmB (bel L vb hev)

      gM : ∀ (m : HM.Maybe Integer) → depthOf xs ≡ m → Goal
      gM (HM.Just kd) hk = J.gJ kd hk (ev-app σ (HP.map argVal xs) (HP.map argVal (HP.map mkA (fiStk so t c kd))) (h2S _ (stkE (HM.Just kd) hk)) h1)
      gM HM.Nothing   hk = gN hk (ev-app σ (HP.map argVal xs) [] (h2S [] (stkE HM.Nothing hk)) h1)

    -- rg1, of a call's CallAt
    rg1C : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
         → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
         → (σi : St) → PP.OkAt tv (regs σi) → PP.ArgsIn args avs σi
         → Σ (Name → ℤ) (λ ρ → PP.OkAt tv ρ × ((∀ n → isSlot n ≡ False → ρ n ≡ regs σi n) × (∀ μ → PQ.ArgsIn args′ avs′ (st ρ μ))))
    rg1C {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} e (stc , refl , (ff , sa , ck , slin , tin , _) , (ds , R) , ve , ve′ , h1 , h2 , refl , refl , refl , refl) σi ok ai =
      RC.gM k r e t c xs tv σ σi ve ve′ stc tin h1 h2 ok ai (λ kd hk cr i → roomS k r e t c xs tv kd tin hk cr i) (depthOf xs) refl

