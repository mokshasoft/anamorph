-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a, statements (plan 0.16, "How step 3 is built"):
-- from related states, a statement the check passes, run in the input,
-- has its rewrite run in the output to related states, the same events.
-- What a call must do: done in the input's world from related states, it
-- is done in the output's, ending related (it keeps the regions' bytes and
-- variables: the frame's address never escapes); cut alike. The registers
-- a call is given and gives are none of the regions' variables.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Stmt (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; elem; if_then_else_; List; []; _∷_; String; _==_; id; iFoldableList)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]; map₁)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _^_; _≤_; _<_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
import Data.List.Base as DL

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Range using (range)
open import Anamorph.Word using (mod2)
open import Agda.Builtin.String using (primStringToList)
open import Anamorph.Word.Insert using (insert)
open import Anamorph.Prim using (mulI; subI; ltI; eqI)
open import Haskell.Data.Maybe using (isJust)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs)
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Prop using (mapStmtE)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Params using (ParamOf; callRegs-in)
open import Anamorph.Flow.Frame.Sp using (SpCfg; sp0Name; slotOff)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; stIn)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module Syn; module AccDef; accIdx; f-t)
open import Anamorph.Flow.Frame.Slots.Store cp dn

open import Data.Product.Base using () renaming (_,_ to _,ᵖ_)

-- ---------------------------------------------------------------------------
-- Lists and the results left in slots

in-app : ∀ {A : Set} {y : A} (xs ys : List A) → In y (xs HP.++ ys) → In y xs ⊎ In y ys
in-app []       ys i            = inj₂ i
in-app (x ∷ xs) ys in-here      = inj₁ in-here
in-app (x ∷ xs) ys (in-there i) = map₁ in-there (in-app xs ys i)

pick-in : ∀ b (h : Region) r {g} → pick b h r ≡ HM.Just g → (h ≡ g) ⊎ (r ≡ HM.Just g)
pick-in True  h r refl = inj₁ refl
pick-in False h r e    = inj₂ e

regionIs-in : ∀ (gs : List Region) c w g → regionIs gs c w ≡ HM.Just g → In g gs
regionIs-in []       c w g ()
regionIs-in (h ∷ gs) c w g e =
  [ (λ q → subst (λ k → In k (h ∷ gs)) q in-here) , (λ e′ → in-there (regionIs-in gs c w g e′)) ]
    (pick-in (eqI (rgOff h) c && eqW (rgW h) w) h (regionIs gs c w) e)

RegOf : List Region → Res → Set
RegOf gs x = Σ Region (λ g → In g gs × resVar x ≡ rgVar g)

one-in : ∀ (gs : List Region) (r : Reg) (m : HM.Maybe Region) → (∀ g → m ≡ HM.Just g → In g gs)
       → ∀ x → In x (HP.maybe [] (λ g → MkRes r (rgVar g) ∷ []) m) → RegOf gs x
one-in gs r HM.Nothing  f x ()
one-in gs r (HM.Just g) f .(MkRes r (rgVar g)) in-here = g , f g refl , refl

gotAll-in : ∀ (gs : List Region) (crs : List (HP.Integer HT.× Reg)) x → In x (gotAll gs crs) → RegOf gs x
gotAll-in gs []         x ()
gotAll-in gs (cr ∷ crs) x i =
  [ one-in gs (HT.snd cr) (regionIs gs (HT.fst cr) (regW (HT.snd cr))) (regionIs-in gs (HT.fst cr) (regW (HT.snd cr))) x
  , gotAll-in gs crs x ] (in-app (gotOne gs cr) (gotAll gs crs) i)

gotM-in : ∀ (gs : List Region) (f : HP.Integer → List (HP.Integer HT.× Reg)) (m : HM.Maybe HP.Integer) x
        → In x (HP.maybe [] (λ k → gotAll gs (f k)) m) → RegOf gs x
gotM-in gs f HM.Nothing  x ()
gotM-in gs f (HM.Just k) x i = gotAll-in gs (f k) x i

gotRes-in : ∀ (gs : List Region) so t c (xs : List Arg) x → In x (gotRes gs so t c xs) → RegOf gs x
gotRes-in gs so t c xs x i = gotM-in gs (fiGot so t c) (depthOf xs) x i

-- What a run must give of its statements (of the data only).
module StmtAcc (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (s0 : ℕ) (base : Region → ℕ) (Dd : ℕ → Bool)
  (AccW : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set) where

  open AccDef cfg F RF sc gs s0 base Dd public
  module IA = Run cfg F RF Wld

  AccL : St → List Expr → Set
  AccL σ []       = ⊤
  AccL σ (e ∷ es) = Acc σ e × AccL σ es

  AccS : St → Stmt → Set
  AccS σ (Store a e)      = AccAt σ (widthOf e) a (slotOff sc a) × (Acc σ a × Acc σ e)
  AccS σ (Assign r e)     = Acc σ e
  AccS σ (Call t c xs rs) = Acc σ t × AccL σ (HP.map argVal (xs HP.++ stkArgs sc so t c xs))
                          × Σ (List ℕ) (λ vs → IA.evalAll σ (HP.map argVal (xs HP.++ stkArgs sc so t c xs)) ≡ just vs)
  AccS σ (IfGoto c _)     = Acc σ c
  AccS σ (Switch e _)     = Acc σ e
  AccS σ Ret              = ⊤
  AccS σ (Goto _)         = ⊤
  AccS σ (Intrinsic _)    = ⊤
  AccS σ (Comment _)      = ⊤
  AccS σ (Todo _ _)       = ⊤

  -- What the run gives of a statement's call.
  AccE : ∀ {σ s σ′ ev} → IA.Exec1 σ s σ′ ev → Set
  AccE (RunCore.xCall {t = t} {c = c} {args = xs} _ _ dn _) = AccW t c xs dn
  AccE (RunCore.xAssign _ _)    = ⊤
  AccE (RunCore.xStore _ _)     = ⊤
  AccE RunCore.xComment         = ⊤
  AccE RunCore.xIntrinsic       = ⊤

  AccE1 : ∀ {σ s ev} → IA.Cut1 σ s ev → Set
  AccE1 (RunCore.xCallCut {t = t} {c = c} {args = xs} _ _ k) = AccK t c xs k

module StmtSim (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld Wld′ : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (s0 : ℕ) (base : Region → ℕ)
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  (Dd : ℕ → Bool)
  (nsp      : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥))
  (gpos     : ∀ g → In g gs → 0 < nB (rgW g))
  (uniq     : ∀ g h → In g gs → In h gs → rgName g ≡ rgName h → g ≡ h)
  (sep      : ∀ g h → In g gs → In h gs → (rgName g ≡ rgName h → ⊥) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g))
  (ovR      : ∀ g r → In g gs → (regName r ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName r))
  (ovV      : ∀ g n → In g gs → (n ≡ rgName g → ⊥) → n ∉N lcOverlaps cfg (rgName g))
  (fitsV    : ∀ g → In g gs → RegFile.Fits RF (rgVar g))
  -- a signature's parameters none of the regions' variables
  (sigNV    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → ∀ g → In g gs → (regName p ≡ rgName g → ⊥))
  -- and none of a slot's name
  (sigNS    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
  -- what the run gives of each call's result (the link's: the callee's
  -- run under the stack discipline, an external call's footprint)
  (AccW : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set) where

  open StoreRel cfg F RF sc gs s0 base base-at base-lim Dd nsp gpos uniq sep ovR ovV fitsV public
  open StmtAcc cfg F RF Wld sc gs so s0 base Dd AccW AccK public hiding (module IA; ev; AccAt; Acc)
  open Syn sc gs public using (L; wd-loads; slot-loads)
  open Results cfg RF using (putRes; put-same; put-frame; put-bytes; put-ok; resVal)
  module I = Run cfg F RF Wld
  module O = Run cfg F RF Wld′

  -- ---------------------------------------------------------------------------
  -- What the run and the calls must give

  -- The output's call is also given the slots its callee reads (step 3c),
  -- their values the input's bytes there.
  -- The results a callee leaves in the caller's slots: each region's
  -- variable is given the value the callee wrote there.
  GotV : Expr → Conv → List Arg → St → St → Set
  GotV t c xs σ′ τ′ = ∀ x → In x (gotRes gs so t c xs) → ∀ g → In g gs → resVar x ≡ rgVar g → resVal τ′ x ≡ valR σ′ g

  CallS : Expr → Conv → List Arg → Set
  CallS t c xs = ∀ {ds tv avs avs′ σ τ σ′ ev} → SR ds σ τ → I.evalAll σ (HP.map argVal xs) ≡ just avs
          → I.evalAll σ (HP.map argVal (xs HP.++ stkArgs sc so t c xs)) ≡ just avs′
          → (dn : World.done Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ σ′ ev) → AccW t c xs dn
          → Σ St (λ τ′ → World.done Wld′ tv (callGs cfg tv (xs HP.++ stkArgs sc so t c xs) avs′)
                                       (callGv cfg (regs σ) tv (xs HP.++ stkArgs sc so t c xs) avs′) c τ τ′ ev × SR (ds HP.++ slotRegions gs so t c xs) σ′ τ′ × GotV t c xs σ′ τ′)

  CutS : Expr → Conv → List Arg → Set
  CutS t c xs = ∀ {ds tv avs avs′ σ τ ev} → SR ds σ τ → I.evalAll σ (HP.map argVal xs) ≡ just avs
          → I.evalAll σ (HP.map argVal (xs HP.++ stkArgs sc so t c xs)) ≡ just avs′
          → (k : World.cut Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ ev) → AccK t c xs k
          → World.cut Wld′ tv (callGs cfg tv (xs HP.++ stkArgs sc so t c xs) avs′) (callGv cfg (regs σ) tv (xs HP.++ stkArgs sc so t c xs) avs′) c τ ev

  -- A call's: its world's.
  Prem : Stmt → Set
  Prem (Call t c xs rs) = CallS t c xs × CutS t c xs
  Prem (Store _ _)      = ⊤
  Prem (Assign _ _)     = ⊤
  Prem (IfGoto _ _)     = ⊤
  Prem (Switch _ _)     = ⊤
  Prem Ret              = ⊤
  Prem (Goto _)         = ⊤
  Prem (Intrinsic _)    = ⊤
  Prem (Comment _)      = ⊤
  Prem (Todo _ _)       = ⊤

  -- ---------------------------------------------------------------------------
  -- Stores

  st-plain : ∀ {ds σ τ} → SR ds σ τ → ∀ a′ e x v → ev τ a′ ≡ just x → ev τ (L e) ≡ just v
           → (∀ i → In i (accIdx (widthOf e)) → OutD (mod2 64 (+ x ℤ.+ + i)))
           → Σ St (λ τ′ → O.Exec1 τ (Store a′ (L e)) τ′ [] × SR ds (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) τ′)
  st-plain {ds} {σ} {τ} R a′ e x v ha he out =
    st (regs τ) (storeAt cp (bits (widthOf e)) x v (bytes τ)) ,
    subst (λ u → O.Exec1 τ (Store a′ (L e)) (st (regs τ) (storeAt cp (bits u) x v (bytes τ))) []) (wd-loads e) (O.xStore ha he) ,
    store-out R (widthOf e) x v out

  -- The regions dead after a store into one, and its check (deadStore's,
  -- storeLive's): a store of the whole makes it live, a part merges into
  -- a live one.
  dsR : List String → W → HM.Maybe Region → List String
  dsR ds w r = HP.maybe ds (λ g → if eqW w (rgW g) then dropName (rgName g) ds else ds) r

  lvR : List String → W → HM.Maybe Region → Bool
  lvR ds w r = HP.maybe True (λ g → eqW w (rgW g) || not (elem (rgName g) ds)) r

  wk-if : ∀ {σ τ} ds n b → SR (dropName n ds) σ τ → SR (if b then dropName n ds else ds) σ τ
  wk-if ds n True  R = R
  wk-if ds n False R = sr-weak R (λ m h → filt-F (λ k → not (k == n)) m ds h)

  sr-map : ∀ {τ σ′ ds es} {s′ : Stmt} {e} → (∀ {τ′} → SR ds σ′ τ′ → SR es σ′ τ′)
         → Σ St (λ τ′ → O.Exec1 τ s′ τ′ e × SR ds σ′ τ′) → Σ St (λ τ′ → O.Exec1 τ s′ τ′ e × SR es σ′ τ′)
  sr-map f (τ′ , x , R) = τ′ , x , f R

  store-reg : ∀ {ds σ τ} → SR ds σ τ → ∀ g c e x v → In g gs → (iv : Inside c (nB (widthOf e)) g) → + s0 ℤ.+ c ≡ + x → 0 < nB (widthOf e)
            → ev τ (L e) ≡ just v → v < 2 ^ bits (widthOf e) → (eqW (widthOf (L e)) (rgW g) || not (elem (rgName g) ds)) ≡ True
            → Σ St (λ τ′ → O.Exec1 τ (storeOf g c (L e)) τ′ []
                         × SR (if eqW (widthOf (L e)) (rgW g) then dropName (rgName g) ds else ds) (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) τ′)
  store-reg {ds} {σ} {τ} R g c e x v gi iv es pos hv v< lv =
    st (RegFile.write RF (rgVar g) (insert ((ℕ.suc cp) * in-d iv) ((ℕ.suc cp) * nB (widthOf (L e))) v (valR σ g)) (regs τ)) (bytes τ) ,
    O.xAssign (trans (cong (λ z → ev τ (merged g z (L e))) (sh-eq g c (in-d iv) (in-at iv)))
                     (Merged.merged-ev R g (in-d iv) (L e) v gi hv
                        (subst (λ u → v < 2 ^ bits u) (sym (wd-loads e)) v<)
                        (subst (λ u → in-d iv + nB u ≤ nB (rgW g)) (sym (wd-loads e)) (in-le iv))
                        (subst (λ u → 0 < nB u) (sym (wd-loads e)) pos)
                        (eqW (widthOf (L e)) (rgW g)) refl lv))
              (fitsV g gi) ,
    wk-if ds (rgName g) (eqW (widthOf (L e)) (rgW g)) (subst₂ (λ M V → SR (dropName (rgName g) ds) (st (regs σ) M) (st (RegFile.write RF (rgVar g) V (regs τ)) (bytes τ)))
           (sym (trans (sa-in (widthOf e) x v (bytes σ) pos) (cong (λ z → stIn (bytes σ) z (nB (widthOf e)) v) (addr-at g c (in-d iv) x gi (in-at iv) es))))
           (cong (λ u → insert ((ℕ.suc cp) * in-d iv) ((ℕ.suc cp) * nB u) v (valR σ g)) (sym (wd-loads e)))
           (InRegion.store-var g gi (in-d iv) (nB (widthOf e)) v (in-le iv) R))

  -- The rewrite of a store, by where its address is.
  stO : Expr → Expr → HM.Maybe ℤ → Stmt
  stO a e m = HP.maybe (Store (L a) (L e)) id (HP.maybe HM.Nothing (λ c → HP.maybe HM.Nothing (λ g → HM.Just (storeOf g c (L e))) (regionAt gs c (bytesOf (widthOf (L e))))) m)

  stJ : Expr → Expr → ℤ → HM.Maybe Region → Stmt
  stJ a e c r = HP.maybe (Store (L a) (L e)) id (HP.maybe HM.Nothing (λ g → HM.Just (storeOf g c (L e))) r)

  store-r : ∀ {ds σ τ} → SR ds σ τ → ∀ a e x v c → slotOff sc a ≡ HM.Just c → (r : HM.Maybe Region) → regionAt gs c (bytesOf (widthOf (L e))) ≡ r
          → (typedE a && memOk sc gs c (bytesOf (widthOf e))) ≡ True → typedE e ≡ True
          → + s0 ℤ.+ c ≡ + x → x + nB (widthOf e) ≤ 2 ^ 64 → ev σ a ≡ just x → ev τ (L a) ≡ just x → ev σ e ≡ just v → ev τ (L e) ≡ just v
          → (regionAt gs c (bytesOf (widthOf e)) ≡ HM.Nothing → ∀ i → In i (accIdx (widthOf e)) → Dd (mod2 64 (+ x ℤ.+ + i)) ≡ False)
          → lvR ds (widthOf (L e)) r ≡ True
          → Σ St (λ τ′ → O.Exec1 τ (stJ a e c r) τ′ [] × SR (dsR ds (widthOf (L e)) r) (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) τ′)
  store-r {ds} {σ} {τ} R a e x v c ec HM.Nothing er ok te es lim ha hτ he hv dd lv =
    st-plain R (L a) e x v hτ hv
      (λ i t → out-apart-r (widthOf e) c x es lim (nB-pos (widthOf e) (&&-l _ _ (or-r (ltI (+ 0) (bytesOf (widthOf e))) (ltI (+ 0) (bytesOf (widthOf e)) && (sideOk sc c (bytesOf (widthOf e)) && all (apart c (bytesOf (widthOf e))) gs)) (subst (λ r → ((ltI (+ 0) (bytesOf (widthOf e)) && isJust r) || (ltI (+ 0) (bytesOf (widthOf e)) && (sideOk sc c (bytesOf (widthOf e)) && all (apart c (bytesOf (widthOf e))) gs))) ≡ True) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er) (&&-r (typedE a) _ ok)))))
                 (&&-r (sideOk sc c (bytesOf (widthOf e))) _ (&&-r (ltI (+ 0) (bytesOf (widthOf e))) _ (or-r (ltI (+ 0) (bytesOf (widthOf e))) (ltI (+ 0) (bytesOf (widthOf e)) && (sideOk sc c (bytesOf (widthOf e)) && all (apart c (bytesOf (widthOf e))) gs)) (subst (λ r → ((ltI (+ 0) (bytesOf (widthOf e)) && isJust r) || (ltI (+ 0) (bytesOf (widthOf e)) && (sideOk sc c (bytesOf (widthOf e)) && all (apart c (bytesOf (widthOf e))) gs))) ≡ True) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er) (&&-r (typedE a) _ ok))))) i t
             , dd (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er) i t)
  store-r {ds} {σ} {τ} R a e x v c ec (HM.Just g) er ok te es lim ha hτ he hv dd lv =
    store-reg R g c e x v
      (proj₁ (regionAt-ok gs c (bytesOf (widthOf e)) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er)))
      (inside-ok c (nB (widthOf e)) g (subst (λ z → inside c z g ≡ True) (bytes-nat (widthOf e))
                 (proj₂ (regionAt-ok gs c (bytesOf (widthOf e)) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er)))))
      es (nB-pos (widthOf e) (pos-or (ltI (+ 0) (bytesOf (widthOf e))) _ _ (&&-r (typedE a) _ ok))) hv
      (range (mach F σ) (typedE-ok e te) he) lv

  store-m : ∀ {ds σ τ} → SR ds σ τ → ∀ a e x v → (m : HM.Maybe ℤ) → slotOff sc a ≡ m
          → HP.maybe (exprOkS sc gs a) (λ c → typedE a && memOk sc gs c (bytesOf (widthOf e))) m ≡ True → typedE e ≡ True → exprOkS sc gs e ≡ True
          → HP.maybe (readsLive sc gs ds a) (λ c → lvR ds (widthOf (L e)) (regionAt gs c (bytesOf (widthOf (L e))))) m ≡ True → readsLive sc gs ds e ≡ True
          → AccAt σ (widthOf e) a m → Acc σ a → Acc σ e → ev σ a ≡ just x → ev σ e ≡ just v
          → Σ St (λ τ′ → O.Exec1 τ (stO a e m) τ′ []
                       × SR (HP.maybe ds (λ c → dsR ds (widthOf (L e)) (regionAt gs c (bytesOf (widthOf (L e))))) m) (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) τ′)
  store-m {ds} {σ} {τ} R a e x v HM.Nothing em ok te oe la le acc aa ae ha he =
    st-plain R (L a) e x v (trans (At.sim-e R a ok la aa) ha) (trans (At.sim-e R e oe le ae) he) (acc x ha)
  store-m {ds} {σ} {τ} R a e x v (HM.Just c) em ok te oe la le (x′ , ex′ , es , lim , dd) aa ae ha he =
    store-r R a e x v c em (regionAt gs c (bytesOf (widthOf (L e)))) refl ok te
            (subst (λ z → + s0 ℤ.+ c ≡ + z) (sem-just-inj (trans (sym ex′) ha)) es)
            (subst (λ z → z + nB (widthOf e) ≤ 2 ^ 64) (sem-just-inj (trans (sym ex′) ha)) lim)
            ha (trans (At.sim-e R a (slot-ok a em) (slot-live ds a em) aa) ha) he (trans (At.sim-e R e oe le ae) he)
            (subst (λ z → regionAt gs c (bytesOf (widthOf e)) ≡ HM.Nothing → ∀ i → In i (accIdx (widthOf e)) → Dd (mod2 64 (+ z ℤ.+ + i)) ≡ False) (sem-just-inj (trans (sym ex′) ha)) dd) la

  -- ---------------------------------------------------------------------------
  -- Calls

  dep-c : ∀ {ds σ τ} → SR ds σ τ → ∀ b → depthAt gs b ≡ True → ev τ (L b) ≡ ev σ b
  dep-c R (Const w k) h = refl

  arg-by : ∀ {ds σ τ} → SR ds σ τ → ∀ x → depthOk gs x ≡ True → readsLive sc gs ds (argVal x) ≡ True → Acc σ (argVal x)
         → ((regName (argReg x) == primStringToList "@sp") ≡ True) ⊎ (exprOkS sc gs (argVal x) ≡ True) → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  arg-by R x d l a (inj₁ e) = dep-c R (argVal x) (trans (sym (if-T′ (regName (argReg x) == primStringToList "@sp") e)) d)
  arg-by R x d l a (inj₂ o) = At.sim-e R (argVal x) o l a

  arg-c : ∀ {ds σ τ} → SR ds σ τ → ∀ x → argOkS sc gs x ≡ True → readsLive sc gs ds (argVal x) ≡ True → Acc σ (argVal x)
        → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  arg-c R x h l a = arg-by R x (&&-l (depthOk gs x) _ h) l a (||-or _ _ (&&-r (depthOk gs x) _ h))

  args-c : ∀ {ds σ τ} → SR ds σ τ → ∀ (xs : List Arg) → all (argOkS sc gs) xs ≡ True → all (λ x → readsLive sc gs ds (argVal x)) xs ≡ True
         → AccL σ (HP.map argVal xs)
         → O.evalAll τ (HP.map argVal (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs)) ≡ I.evalAll σ (HP.map argVal xs)
  args-c R []       h l a = refl
  args-c R (x ∷ xs) h l (a , as) =
    cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs)) (arg-c R x (&&-l _ _ h) (&&-l _ _ l) a) (args-c R xs (&&-r _ _ h) (&&-r _ _ l) as)

  argR-map : ∀ xs → HP.map argReg (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs) ≡ HP.map argReg xs
  argR-map []       = refl
  argR-map (x ∷ xs) = cong (argReg x ∷_) (argR-map xs)

  tgt-of : ∀ {σ} t tv → ev σ t ≡ just tv → TgtVal t tv
  tgt-of t tv h w k refl = sym (sem-just-inj h)

  par-nv : ∀ tv r → ParamOf (sigAt (lcSigs cfg) tv) r → NotVar (regName r)
  par-nv tv r (ps ,ᵖ (e ,ᵖ i)) = sigNV tv ps r e i

  call-nv′ : ∀ {xs} tv r → In r (HP.map argReg xs) ⊎ ParamOf (sigAt (lcSigs cfg) tv) r → (∀ r → In r (HP.map argReg xs) → NotVar (regName r)) → NotVar (regName r)
  call-nv′ tv r (inj₁ i) an = an r i
  call-nv′ tv r (inj₂ p) an = par-nv tv r p

  call-nv : ∀ t xs → (∀ r → In r (HP.map argReg xs) → NotVar (regName r)) → CallP NotVar cfg t xs
  call-nv t xs an tv avs tg r i = call-nv′ tv r (callRegs-in (sigAt (lcSigs cfg) tv) (HP.map argReg xs) avs r i) an

  -- (what a call gives reads the caller's registers only at the
  -- signature's parameters it does not pass: no region's variables)
  gv-eq : ∀ {ds σ τ} → SR ds σ τ → ∀ xs tv avs
        → callGv cfg (regs σ) tv xs avs ≡ callGv cfg (regs τ) tv (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs) avs
  gv-eq {ds} {σ} {τ} R xs tv avs =
    trans (callVals-cong (sigAt (lcSigs cfg) tv) (regs σ) (regs τ) (HP.map argReg xs) avs
             (λ ps e p i _ → cong (mod2 (bits (regW p))) (sym (s-regs R (regName p) (sigNV tv ps p e i) (sigNS tv ps p e i)))))
          (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs τ) z avs) (sym (argR-map xs)))

  gs-eq : ∀ xs tv avs → callGs cfg tv xs avs ≡ callGs cfg tv (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs) avs
  gs-eq xs tv avs = cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (sym (argR-map xs))

  -- After the call, its results set alike.
  after-sr : ∀ {ds σ τ} → SR ds σ τ → ∀ rs → (∀ r → In r rs → NotVar (regName (resReg r)) × (isSlot (regName (resReg r)) ≡ False)) → (∀ r → In r rs → NotVar (regName (resVar r)))
           → SR ds (putRes σ rs σ) (putRes τ rs τ)
  after-sr {ds} {σ} {τ} R rs rn vn =
    sr (λ n nv ns → put-same (λ m → NotVar m × (isSlot m ≡ False)) τ σ rs τ σ (λ r i → s-regs R _ (proj₁ (rn r i)) (proj₂ (rn r i))) (λ m q → s-regs R m (proj₁ q) (proj₂ q)) n (nv , ns))
       (λ y o → trans (cong (λ f → f y) (put-bytes τ rs τ)) (trans (s-mem R y o) (sym (cong (λ f → f y) (put-bytes σ rs σ)))))
       (λ g gi lv → trans (cong (mod2 (bits (rgW g))) (put-frame τ rs τ (rgName g) (λ r i → ovR g (resVar r) gi (vn r i g gi))))
                       (trans (s-var R g gi lv) (sym (cong (λ μ → regionV μ (base g) (nB (rgW g))) (put-bytes σ rs σ)))))
       (λ g gi j j< → subst (λ μ → μ (base g + j) ≡ + byteN μ (base g + j)) (sym (put-bytes σ rs σ)) (s-byte R g gi j j<))
       (put-ok σ rs σ (s-okσ R)) (put-ok τ rs τ (s-okτ R))
       (λ a → subst (λ μ → μ a ≡ + byteN μ a) (sym (put-bytes σ rs σ)) (s-hbσ R a))
       (λ a → subst (λ μ → μ a ≡ + byteN μ a) (sym (put-bytes τ rs τ)) (s-hbτ R a))

  res-nv : ∀ (rs : List Res) → all (resCode gs) rs ≡ True → ∀ r → In r rs → NotVar (regName (resVar r))
  res-nv rs h r i = plain-nv (resVar r) (&&-l (plainReg gs (resVar r)) _ (all-in (resCode gs) rs h i))

  rr-nv : ∀ (rs : List Res) → all (resCode gs) rs ≡ True → ∀ r → In r rs → NotVar (regName (resReg r)) × (isSlot (regName (resReg r)) ≡ False)
  rr-nv rs h r i = plain-nv (resReg r) (&&-r (plainReg gs (resVar r)) _ (all-in (resCode gs) rs h i)) ,
                   plain-ns (resReg r) (&&-r (plainReg gs (resVar r)) _ (all-in (resCode gs) rs h i))

  -- ---------------------------------------------------------------------------
  -- A statement

  -- Results put in turn, and a region's variable set to its value.
  put-app : ∀ σc (rs ys : List Res) σ → putRes σc (rs HP.++ ys) σ ≡ putRes σc ys (putRes σc rs σ)
  put-app σc []       ys σ = refl
  put-app σc (r ∷ rs) ys σ = put-app σc rs ys _

  GotH : St → St → List Res → Set
  GotH σ τc ys = ∀ x → In x ys → Σ Region (λ g → In g gs × resVar x ≡ rgVar g × resVal τc x ≡ valR σ g)

  got1 : ∀ {ds σ τ} τc y → SR ds σ τ → Σ Region (λ g → In g gs × resVar y ≡ rgVar g × resVal τc y ≡ valR σ g)
       → SR (dropName (regName (resVar y)) ds) σ (st (RegFile.write RF (resVar y) (resVal τc y) (regs τ)) (bytes τ))
  got1 {ds} {σ} {τ} τc y R (g , gi , ev , vv) =
    subst₂ (λ V X → SR (dropName (regName V) ds) σ (st (RegFile.write RF V X (regs τ)) (bytes τ))) (sym ev) (sym vv)
           (assign-var R g gi (bytes σ) (λ _ _ → refl) (λ _ _ _ → refl) (s-byte R) (s-hbσ R))

  got-sr : ∀ {ds σ τ} τc (ys : List Res) → SR ds σ τ → GotH σ τc ys → SR (dropAll (HP.map (λ x → regName (resVar x)) ys) ds) σ (putRes τc ys τ)
  got-sr τc []       R H = R
  got-sr τc (y ∷ ys) R H = got-sr τc ys (got1 τc y R (H y in-here)) (λ x i → H x (in-there i))

  got-h : ∀ {σ′ τ′} t c (xs : List Arg) (rs : List Res) → GotV t c xs σ′ τ′ → GotH (putRes σ′ rs σ′) τ′ (gotRes gs so t c xs)
  got-h {σ′} {τ′} t c xs rs G x i =
    proj₁ (gotRes-in gs so t c xs x i) , proj₁ (proj₂ (gotRes-in gs so t c xs x i)) , proj₂ (proj₂ (gotRes-in gs so t c xs x i)) ,
    trans (G x i (proj₁ (gotRes-in gs so t c xs x i)) (proj₁ (proj₂ (gotRes-in gs so t c xs x i))) (proj₂ (proj₂ (gotRes-in gs so t c xs x i))))
          (cong (λ μ → regionV μ (base (proj₁ (gotRes-in gs so t c xs x i))) (nB (rgW (proj₁ (gotRes-in gs so t c xs x i)))))
                (sym (put-bytes σ′ rs σ′)))

  fits-got : ∀ t c (xs : List Arg) (rs : List Res) → (∀ x → In x rs → RegFile.Fits RF (resVar x))
           → ∀ x → In x (rs HP.++ gotRes gs so t c xs) → RegFile.Fits RF (resVar x)
  fits-got t c xs rs fr x i =
    [ fr x , (λ j → subst (RegFile.Fits RF) (sym (proj₂ (proj₂ (gotRes-in gs so t c xs x j))))
                          (fitsV (proj₁ (gotRes-in gs so t c xs x j)) (proj₁ (proj₂ (gotRes-in gs so t c xs x j))))) ]
      (in-app rs (gotRes gs so t c xs) i)

  -- The call's check, by conjunct.
  ok-t : ∀ t c (xs : List Arg) (rs : List Res) → stmtOkS sc gs so (Call t c xs rs) ≡ True → exprOkS sc gs t ≡ True
  ok-t t c xs rs ok = &&-l (exprOkS sc gs t) _ ok

  ok-a : ∀ t c (xs : List Arg) (rs : List Res) → stmtOkS sc gs so (Call t c xs rs) ≡ True → all (argOkS sc gs) (xs HP.++ stkArgs sc so t c xs) ≡ True
  ok-a t c xs rs ok = &&-l (all (argOkS sc gs) (xs HP.++ stkArgs sc so t c xs)) _ (&&-r (exprOkS sc gs t) _ ok)

  ok-r : ∀ t c (xs : List Arg) (rs : List Res) → stmtOkS sc gs so (Call t c xs rs) ≡ True → all (resCode gs) rs ≡ True
  ok-r t c xs rs ok = &&-l (all (resCode gs) rs) _ (&&-r (all (argOkS sc gs) (xs HP.++ stkArgs sc so t c xs)) _ (&&-r (exprOkS sc gs t) _ ok))

  -- a store's check, at the output's width (its value's: Syn's wd-loads)
  lm-of : ∀ ds a e → storeLive sc gs ds a e ≡ True
        → HP.maybe (readsLive sc gs ds a) (λ c → lvR ds (widthOf (L e)) (regionAt gs c (bytesOf (widthOf (L e))))) (slotOff sc a) ≡ True
  lm-of ds a e h = subst (λ w → HP.maybe (readsLive sc gs ds a) (λ c → lvR ds w (regionAt gs c (bytesOf w))) (slotOff sc a) ≡ True) (sym (wd-loads e)) (&&-l _ _ h)

  ds-of : ∀ {σ′ τ′} ds a e → SR (HP.maybe ds (λ c → dsR ds (widthOf (L e)) (regionAt gs c (bytesOf (widthOf (L e))))) (slotOff sc a)) σ′ τ′
        → SR (deadStore sc gs ds a e) σ′ τ′
  ds-of {σ′} {τ′} ds a e R = subst (λ w → SR (HP.maybe ds (λ c → dsR ds w (regionAt gs c (bytesOf w))) (slotOff sc a)) σ′ τ′) (wd-loads e) R

  sim1 : ∀ {ds σ τ s σ′ ev} → SR ds σ τ → stmtOkS sc gs so s ≡ True → stmtLive sc gs so ds s ≡ True → AccS σ s → Prem s → (x : I.Exec1 σ s σ′ ev) → AccE x
       → Σ St (λ τ′ → O.Exec1 τ (slotStmt sc gs so s) τ′ ev × SR (slotDead sc gs so ds s) σ′ τ′)
  sim1 {ds} {σ} {τ} R ok lv acc pm (RunCore.xAssign {r = r} {e = e} {v = v} h fr) _ =
    st (RegFile.write RF r v (regs τ)) (bytes τ) ,
    O.xAssign (trans (At.sim-e R e (&&-r _ _ ok) lv acc) h) fr ,
    assign-code R r v (plain-nv r (&&-l _ _ ok))
  sim1 {ds} {σ} {τ} R ok lv (aa , ac , ae) pm (RunCore.xStore {a = a} {e = e} {x = x} {v = v} ha he) _ =
    sr-map (ds-of ds a e)
      (store-m R a e x v (slotOff sc a) refl (&&-l (addrOkS sc gs a e) _ ok) (&&-l (typedE e) _ (&&-r (addrOkS sc gs a e) _ ok)) (&&-r (typedE e) _ (&&-r (addrOkS sc gs a e) _ ok))
               (lm-of ds a e lv) (&&-r _ _ lv) aa ac ae ha he)
  sim1 {ds} {σ} {τ} R ok lv (at , aas , avs′ , hy) (cs , ct) (RunCore.xCall {σ′ = σ′} {t = t} {c = c} {args = xs} {rs = rs} {tv = tv} {avs = avs} ht hx dn fr) aw =
    putRes (proj₁ (cs R hx hy dn aw)) (rs HP.++ gotRes gs so t c xs) (proj₁ (cs R hx hy dn aw)) ,
    O.xCall (trans (At.sim-e R t (ok-t t c xs rs ok) (&&-l _ _ lv) at) ht)
            (trans (args-c R (xs HP.++ stkArgs sc so t c xs) (ok-a t c xs rs ok) (&&-r _ _ lv) aas) hy)
            (subst₂ (λ G V → World.done Wld′ tv G V c τ (proj₁ (cs R hx hy dn aw)) _) (gs-eq (xs HP.++ stkArgs sc so t c xs) tv avs′)
                    (gv-eq R (xs HP.++ stkArgs sc so t c xs) tv avs′)
                    (proj₁ (proj₂ (cs R hx hy dn aw))))
            (fits-got t c xs rs fr) ,
    subst (SR (slotDead sc gs so ds (Call t c xs rs)) (putRes σ′ rs σ′)) (sym (put-app (proj₁ (cs R hx hy dn aw)) rs (gotRes gs so t c xs) (proj₁ (cs R hx hy dn aw))))
          (got-sr (proj₁ (cs R hx hy dn aw)) (gotRes gs so t c xs)
                  (after-sr (proj₁ (proj₂ (proj₂ (cs R hx hy dn aw)))) rs (rr-nv rs (ok-r t c xs rs ok)) (res-nv rs (ok-r t c xs rs ok)))
                  (got-h {σ′} {proj₁ (cs R hx hy dn aw)} t c xs rs (proj₂ (proj₂ (proj₂ (cs R hx hy dn aw))))))
  sim1 {ds} {σ} {τ} R ok lv acc pm RunCore.xComment _   = τ , RunCore.xComment , R
  sim1 {ds} {σ} {τ} R ok lv acc pm RunCore.xIntrinsic _ = τ , RunCore.xIntrinsic , R

  cut1 : ∀ {ds σ τ s ev} → SR ds σ τ → stmtOkS sc gs so s ≡ True → stmtLive sc gs so ds s ≡ True → AccS σ s → Prem s → (k : I.Cut1 σ s ev) → AccE1 k → O.Cut1 τ (slotStmt sc gs so s) ev
  cut1 {ds} {σ} {τ} R ok lv (at , aas , avs′ , hy) (cs , ct) (RunCore.xCallCut {t = t} {c = c} {args = xs} {rs = rs} {tv = tv} {avs = avs} ht hx k) ak =
    O.xCallCut (trans (At.sim-e R t (ok-t t c xs rs ok) (&&-l _ _ lv) at) ht)
               (trans (args-c R (xs HP.++ stkArgs sc so t c xs) (ok-a t c xs rs ok) (&&-r _ _ lv) aas) hy)
               (subst₂ (λ G V → World.cut Wld′ tv G V c τ _) (gs-eq (xs HP.++ stkArgs sc so t c xs) tv avs′)
                       (gv-eq R (xs HP.++ stkArgs sc so t c xs) tv avs′)
                       (ct R hx hy k ak))
