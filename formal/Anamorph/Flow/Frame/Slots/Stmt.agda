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
module Anamorph.Flow.Frame.Slots.Stmt where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; List; []; _∷_; String; _==_; id; iFoldableList)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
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
open import Anamorph.Prim using (mulI; subI; ltI)
open import Haskell.Data.Maybe using (isJust)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Prop using (mapStmtE)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Params using (ParamOf; callRegs-in)
open import Anamorph.Flow.Frame.Sp using (SpCfg; sp0Name; slotOff)
open import Anamorph.Flow.Frame.Slots
open import Anamorph.Flow.Frame.Slots.Ints
open import Anamorph.Flow.Frame.Slots.Region using (regionV; stIn)
open import Anamorph.Flow.Frame.Slots.Bytes using (byteN)
open import Anamorph.Flow.Frame.Slots.Expr using (module Syn; accIdx)
open import Anamorph.Flow.Frame.Slots.Store

open import Data.Product.Base using () renaming (_,_ to _,ᵖ_)

module StmtSim (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wld Wld′ : World) (sc : SpCfg) (gs : List Region)
  (s0 : ℕ) (base : Region → ℕ)
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  (nsp      : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥))
  (gpos     : ∀ g → In g gs → 0 < nB (rgW g))
  (uniq     : ∀ g h → In g gs → In h gs → rgName g ≡ rgName h → g ≡ h)
  (sep      : ∀ g h → In g gs → In h gs → (rgName g ≡ rgName h → ⊥) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g))
  (ovR      : ∀ g r → In g gs → (regName r ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName r))
  (ovV      : ∀ g n → In g gs → (n ≡ rgName g → ⊥) → n ∉N lcOverlaps cfg (rgName g))
  (fitsV    : ∀ g → In g gs → RegFile.Fits RF (rgVar g))
  -- a signature's parameters none of the regions' variables
  (sigNV    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → ∀ g → In g gs → (regName p ≡ rgName g → ⊥)) where

  open StoreRel cfg F RF sc gs s0 base base-at base-lim nsp gpos uniq sep ovR ovV fitsV public
  open Syn sc gs public using (L; wd-loads; slot-loads)
  open Results cfg RF using (putRes; put-same; put-frame; put-bytes; put-ok)
  module I = Run cfg F RF Wld
  module O = Run cfg F RF Wld′

  -- ---------------------------------------------------------------------------
  -- What the run and the calls must give

  AccL : St → List Expr → Set
  AccL σ []       = ⊤
  AccL σ (e ∷ es) = Acc σ e × AccL σ es

  AccS : St → Stmt → Set
  AccS σ (Store a e)      = AccAt σ (widthOf e) a (slotOff sc a) × (Acc σ a × Acc σ e)
  AccS σ (Assign r e)     = Acc σ e
  AccS σ (Call t c xs rs) = Acc σ t × AccL σ (HP.map argVal xs)
  AccS σ (IfGoto c _)     = Acc σ c
  AccS σ (Switch e _)     = Acc σ e
  AccS σ Ret              = ⊤
  AccS σ (Goto _)         = ⊤
  AccS σ (Intrinsic _)    = ⊤
  AccS σ (Comment _)      = ⊤
  AccS σ (Todo _ _)       = ⊤

  CallS : Conv → Set
  CallS c = ∀ {tv rg avs σ τ σ′ ev} → SR σ τ → World.done Wld tv rg avs c σ σ′ ev
          → Σ St (λ τ′ → World.done Wld′ tv rg avs c τ τ′ ev × SR σ′ τ′)

  CutS : Conv → Set
  CutS c = ∀ {tv rg avs σ τ ev} → SR σ τ → World.cut Wld tv rg avs c σ ev → World.cut Wld′ tv rg avs c τ ev

  -- A call's: its world's.
  Prem : Stmt → Set
  Prem (Call _ c xs rs) = CallS c × CutS c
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

  st-plain : ∀ {σ τ} → SR σ τ → ∀ a′ e x v → ev τ a′ ≡ just x → ev τ (L e) ≡ just v
           → (∀ i → In i (accIdx (widthOf e)) → Out (mod2 64 (+ x ℤ.+ + i)))
           → Σ St (λ τ′ → O.Exec1 τ (Store a′ (L e)) τ′ [] × SR (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) τ′)
  st-plain {σ} {τ} R a′ e x v ha he out =
    st (regs τ) (storeAt (bits (widthOf e)) x v (bytes τ)) ,
    subst (λ u → O.Exec1 τ (Store a′ (L e)) (st (regs τ) (storeAt (bits u) x v (bytes τ))) []) (wd-loads e) (O.xStore ha he) ,
    store-out R (widthOf e) x v out

  store-reg : ∀ {σ τ} → SR σ τ → ∀ g c e x v → In g gs → (iv : Inside c (nB (widthOf e)) g) → + s0 ℤ.+ c ≡ + x → 0 < nB (widthOf e)
            → ev τ (L e) ≡ just v → v < 2 ^ bits (widthOf e)
            → Σ St (λ τ′ → O.Exec1 τ (storeOf g c (L e)) τ′ [] × SR (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) τ′)
  store-reg {σ} {τ} R g c e x v gi iv es pos hv v< =
    st (RegFile.write RF (rgVar g) (insert (8 * in-d iv) (8 * nB (widthOf (L e))) v (valR σ g)) (regs τ)) (bytes τ) ,
    O.xAssign (trans (cong (λ z → ev τ (merged g z (L e))) (sh-eq g c (in-d iv) (in-at iv)))
                     (Merged.merged-ev R g (in-d iv) (L e) v gi hv
                        (subst (λ u → v < 2 ^ bits u) (sym (wd-loads e)) v<)
                        (subst (λ u → in-d iv + nB u ≤ nB (rgW g)) (sym (wd-loads e)) (in-le iv))
                        (subst (λ u → 0 < nB u) (sym (wd-loads e)) pos)
                        (eqW (widthOf (L e)) (rgW g)) refl))
              (fitsV g gi) ,
    subst₂ (λ M V → SR (st (regs σ) M) (st (RegFile.write RF (rgVar g) V (regs τ)) (bytes τ)))
           (sym (trans (sa-in (widthOf e) x v (bytes σ) pos) (cong (λ z → stIn (bytes σ) z (nB (widthOf e)) v) (addr-at g c (in-d iv) x gi (in-at iv) es))))
           (cong (λ u → insert (8 * in-d iv) (8 * nB u) v (valR σ g)) (sym (wd-loads e)))
           (InRegion.store-var g gi (in-d iv) (nB (widthOf e)) v (in-le iv) R)

  -- The rewrite of a store, by where its address is.
  stO : Expr → Expr → HM.Maybe ℤ → Stmt
  stO a e m = HP.maybe (Store (L a) (L e)) id (HP.maybe HM.Nothing (λ c → HP.maybe HM.Nothing (λ g → HM.Just (storeOf g c (L e))) (regionAt gs c (bytesOf (widthOf (L e))))) m)

  stJ : Expr → Expr → ℤ → HM.Maybe Region → Stmt
  stJ a e c r = HP.maybe (Store (L a) (L e)) id (HP.maybe HM.Nothing (λ g → HM.Just (storeOf g c (L e))) r)

  ap-of : ∀ c w → (ltI (+ 0) (bytesOf w) && (isJust (regionAt gs c (bytesOf w)) || all (apart c (bytesOf w)) gs)) ≡ True
        → regionAt gs c (bytesOf w) ≡ HM.Nothing → all (apart c (bytesOf w)) gs ≡ True
  ap-of c w h e = &&-r _ _ (subst (λ r → (ltI (+ 0) (bytesOf w) && (isJust r || all (apart c (bytesOf w)) gs)) ≡ True) e h)

  store-r : ∀ {σ τ} → SR σ τ → ∀ a e x v c → slotOff sc a ≡ HM.Just c → (r : HM.Maybe Region) → regionAt gs c (bytesOf (widthOf (L e))) ≡ r
          → (typedE a && accessOk gs c (bytesOf (widthOf e))) ≡ True → typedE e ≡ True
          → + s0 ℤ.+ c ≡ + x → x + nB (widthOf e) ≤ 2 ^ 64 → ev σ a ≡ just x → ev σ e ≡ just v → ev τ (L e) ≡ just v
          → Σ St (λ τ′ → O.Exec1 τ (stJ a e c r) τ′ [] × SR (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) τ′)
  store-r {σ} {τ} R a e x v c ec HM.Nothing er ok te es lim ha he hv =
    st-plain R (L a) e x v (trans (cong (ev τ) (slot-loads a ec)) (trans (At.chain-eq R a ec) ha)) hv
             (out-apart-at (widthOf e) c x es lim (nB-pos (widthOf e) (&&-l (ltI (+ 0) (bytesOf (widthOf e))) _ (&&-r (typedE a) _ ok)))
                           (ap-of c (widthOf e) (&&-r (typedE a) _ ok) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er)))
  store-r {σ} {τ} R a e x v c ec (HM.Just g) er ok te es lim ha he hv =
    store-reg R g c e x v
      (proj₁ (regionAt-ok gs c (bytesOf (widthOf e)) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er)))
      (inside-ok c (nB (widthOf e)) g (subst (λ z → inside c z g ≡ True) (bytes-nat (widthOf e))
                 (proj₂ (regionAt-ok gs c (bytesOf (widthOf e)) (trans (cong (λ u → regionAt gs c (bytesOf u)) (sym (wd-loads e))) er)))))
      es (nB-pos (widthOf e) (&&-l (ltI (+ 0) (bytesOf (widthOf e))) _ (&&-r (typedE a) _ ok))) hv
      (range (mach F σ) (typedE-ok e te) he)

  store-m : ∀ {σ τ} → SR σ τ → ∀ a e x v → (m : HM.Maybe ℤ) → slotOff sc a ≡ m
          → HP.maybe (exprOkS sc gs a) (λ c → typedE a && accessOk gs c (bytesOf (widthOf e))) m ≡ True → typedE e ≡ True → exprOkS sc gs e ≡ True
          → AccAt σ (widthOf e) a m → Acc σ a → Acc σ e → ev σ a ≡ just x → ev σ e ≡ just v
          → Σ St (λ τ′ → O.Exec1 τ (stO a e m) τ′ [] × SR (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) τ′)
  store-m {σ} {τ} R a e x v HM.Nothing em ok te oe acc aa ae ha he =
    st-plain R (L a) e x v (trans (At.sim-e R a ok aa) ha) (trans (At.sim-e R e oe ae) he) (acc x ha)
  store-m {σ} {τ} R a e x v (HM.Just c) em ok te oe (x′ , ex′ , es , lim) aa ae ha he =
    store-r R a e x v c em (regionAt gs c (bytesOf (widthOf (L e)))) refl ok te
            (subst (λ z → + s0 ℤ.+ c ≡ + z) (sem-just-inj (trans (sym ex′) ha)) es)
            (subst (λ z → z + nB (widthOf e) ≤ 2 ^ 64) (sem-just-inj (trans (sym ex′) ha)) lim)
            ha he (trans (At.sim-e R e oe ae) he)

  -- ---------------------------------------------------------------------------
  -- Calls

  dep-c : ∀ {σ τ} → SR σ τ → ∀ b → depthAt gs b ≡ True → ev τ (L b) ≡ ev σ b
  dep-c R (Const w k) h = refl

  arg-by : ∀ {σ τ} → SR σ τ → ∀ x → depthOk gs x ≡ True → Acc σ (argVal x)
         → ((regName (argReg x) == primStringToList "@sp") ≡ True) ⊎ (exprOkS sc gs (argVal x) ≡ True) → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  arg-by R x d a (inj₁ e) = dep-c R (argVal x) (trans (sym (if-T′ (regName (argReg x) == primStringToList "@sp") e)) d)
  arg-by R x d a (inj₂ o) = At.sim-e R (argVal x) o a

  arg-c : ∀ {σ τ} → SR σ τ → ∀ x → argOkS sc gs x ≡ True → Acc σ (argVal x)
        → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  arg-c R x h a = arg-by R x (&&-l (depthOk gs x) _ h) a (||-or _ _ (&&-r (depthOk gs x) _ h))

  args-c : ∀ {σ τ} → SR σ τ → ∀ (xs : List Arg) → all (argOkS sc gs) xs ≡ True
         → AccL σ (HP.map argVal xs)
         → O.evalAll τ (HP.map argVal (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs)) ≡ I.evalAll σ (HP.map argVal xs)
  args-c R []       h a = refl
  args-c R (x ∷ xs) h (a , as) =
    cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs)) (arg-c R x (&&-l _ _ h) a) (args-c R xs (&&-r _ _ h) as)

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

  gv-eq : ∀ {σ τ} → SR σ τ → ∀ t xs tv avs → ev σ t ≡ just tv → (∀ r → In r (HP.map argReg xs) → NotVar (regName r))
        → callGv cfg (regs σ) tv xs avs ≡ callGv cfg (regs τ) tv (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs) avs
  gv-eq {σ} {τ} R t xs tv avs ht an =
    trans (sym (callGv-P NotVar cfg t xs tv avs (regs τ) (regs σ) (call-nv t xs an) (tgt-of t tv ht) (s-regs R)))
          (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs τ) z avs) (sym (argR-map xs)))

  gs-eq : ∀ xs tv avs → callGs cfg tv xs avs ≡ callGs cfg tv (HP.map (λ a → MkArg (argReg a) (L (argVal a))) xs) avs
  gs-eq xs tv avs = cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (sym (argR-map xs))

  -- After the call, its results set alike.
  after-sr : ∀ {σ τ} → SR σ τ → ∀ rs → (∀ r → In r rs → NotVar (regName (resReg r))) → (∀ r → In r rs → NotVar (regName (resVar r)))
           → SR (putRes σ rs σ) (putRes τ rs τ)
  after-sr {σ} {τ} R rs rn vn =
    sr (put-same NotVar τ σ rs τ σ (λ r i → s-regs R _ (rn r i)) (s-regs R))
       (λ y o → trans (cong (λ f → f y) (put-bytes τ rs τ)) (trans (s-mem R y o) (sym (cong (λ f → f y) (put-bytes σ rs σ)))))
       (λ g gi → trans (cong (mod2 (bits (rgW g))) (put-frame τ rs τ (rgName g) (λ r i → ovR g (resVar r) gi (vn r i g gi))))
                       (trans (s-var R g gi) (sym (cong (λ μ → regionV μ (base g) (nB (rgW g))) (put-bytes σ rs σ)))))
       (λ g gi j j< → subst (λ μ → μ (base g + j) ≡ + byteN μ (base g + j)) (sym (put-bytes σ rs σ)) (s-byte R g gi j j<))
       (put-ok σ rs σ (s-okσ R)) (put-ok τ rs τ (s-okτ R))

  res-nv : ∀ (rs : List Res) → all (resCode gs) rs ≡ True → ∀ r → In r rs → NotVar (regName (resVar r))
  res-nv rs h r i = codeR-nv (resVar r) (&&-l (codeReg gs (resVar r)) _ (all-in (resCode gs) rs h i))

  rr-nv : ∀ (rs : List Res) → all (resCode gs) rs ≡ True → ∀ r → In r rs → NotVar (regName (resReg r))
  rr-nv rs h r i = codeR-nv (resReg r) (&&-r (codeReg gs (resVar r)) _ (all-in (resCode gs) rs h i))

  arg-nv : ∀ (xs : List Arg) → all (argCode gs) xs ≡ True → ∀ r → In r (HP.map argReg xs) → NotVar (regName r)
  arg-nv (x ∷ xs) h .(argReg x) in-here      = codeR-nv (argReg x) (&&-l (argCode gs x) _ h)
  arg-nv (x ∷ xs) h r           (in-there i) = arg-nv xs (&&-r (argCode gs x) _ h) r i

  -- ---------------------------------------------------------------------------
  -- A statement

  sim1 : ∀ {σ τ s σ′ ev} → SR σ τ → stmtOkS sc gs s ≡ True → AccS σ s → Prem s → I.Exec1 σ s σ′ ev
       → Σ St (λ τ′ → O.Exec1 τ (slotStmt sc gs s) τ′ ev × SR σ′ τ′)
  sim1 {σ} {τ} R ok acc pm (RunCore.xAssign {r = r} {e = e} {v = v} h fr) =
    st (RegFile.write RF r v (regs τ)) (bytes τ) ,
    O.xAssign (trans (At.sim-e R e (&&-r _ _ ok) acc) h) fr ,
    assign-code R r v (codeR-nv r (&&-l _ _ ok))
  sim1 {σ} {τ} R ok (aa , ac , ae) pm (RunCore.xStore {a = a} {e = e} {x = x} {v = v} ha he) =
    (store-m R a e x v (slotOff sc a) refl (&&-l (addrOkS sc gs a e) _ ok) (&&-l (typedE e) _ (&&-r (addrOkS sc gs a e) _ ok)) (&&-r (typedE e) _ (&&-r (addrOkS sc gs a e) _ ok)) aa ac ae ha he)
  sim1 {σ} {τ} R ok (at , aas) (cs , ct) (RunCore.xCall {σ′ = σ′} {t = t} {c = c} {args = xs} {rs = rs} {tv = tv} {avs = avs} ht hx dn fr) =
    putRes (proj₁ (cs R dn)) rs (proj₁ (cs R dn)) ,
    O.xCall (trans (At.sim-e R t (&&-l (exprOkS sc gs t) _ ok) at) ht)
            (trans (args-c R xs (&&-l (all (argOkS sc gs) xs) _ (&&-r (exprOkS sc gs t) _ ok)) aas) hx)
            (subst₂ (λ G V → World.done Wld′ tv G V c τ (proj₁ (cs R dn)) _) (gs-eq xs tv avs)
                    (gv-eq R t xs tv avs ht (arg-nv xs (&&-l (all (argCode gs) xs) _ (&&-r (all (argOkS sc gs) xs) _ (&&-r (exprOkS sc gs t) _ ok)))))
                    (proj₁ (proj₂ (cs R dn))))
            fr ,
    after-sr (proj₂ (proj₂ (cs R dn))) rs
             (rr-nv rs (&&-r (all (argCode gs) xs) _ (&&-r (all (argOkS sc gs) xs) _ (&&-r (exprOkS sc gs t) _ ok))))
             (res-nv rs (&&-r (all (argCode gs) xs) _ (&&-r (all (argOkS sc gs) xs) _ (&&-r (exprOkS sc gs t) _ ok))))
  sim1 {σ} {τ} R ok acc pm RunCore.xComment   = τ , RunCore.xComment , R
  sim1 {σ} {τ} R ok acc pm RunCore.xIntrinsic = τ , RunCore.xIntrinsic , R

  cut1 : ∀ {σ τ s ev} → SR σ τ → stmtOkS sc gs s ≡ True → AccS σ s → Prem s → I.Cut1 σ s ev → O.Cut1 τ (slotStmt sc gs s) ev
  cut1 {σ} {τ} R ok (at , aas) (cs , ct) (RunCore.xCallCut {t = t} {c = c} {args = xs} {tv = tv} {avs = avs} ht hx k) =
    O.xCallCut (trans (At.sim-e R t (&&-l (exprOkS sc gs t) _ ok) at) ht)
               (trans (args-c R xs (&&-l (all (argOkS sc gs) xs) _ (&&-r (exprOkS sc gs t) _ ok)) aas) hx)
               (subst₂ (λ G V → World.cut Wld′ tv G V c τ _) (gs-eq xs tv avs)
                       (gv-eq R t xs tv avs ht (arg-nv xs (&&-l (all (argCode gs) xs) _ (&&-r (all (argOkS sc gs) xs) _ (&&-r (exprOkS sc gs t) _ ok)))))
                       (ct R k))
