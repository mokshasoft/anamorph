-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- The modes' pass (Prop.agda's selectChecked): where a
-- mode register says which register is meant (the C28x's ARP), the value
-- the modes' dataflow knows for it is put in. Every run of the function
-- from its entry is a run of what the pass gives, with the same calls and
-- the same end, in a state that reads the same.
--
-- What holds of the modes along a run is propagation's (GraphSim's MEnt):
-- the pass is proved under the same premises, with a state propagation
-- would run alongside (it is not run, only said to exist).
module Anamorph.Flow.Prop.Select where

open import Anamorph.Flow.Sem.Same using (module SameW)
import Data.Product.Base as P
open import Anamorph.Flow.Prop.Emit using (Suf; foldl-suf)
open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse; length)
open import Haskell.Prim using (magic)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar; iLawfulEqInteger)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (reverse) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ; ++-assoc; unfold-reverse; reverse-++)
open import Relation.Binary.PropositionalEquality using (subst₂; sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP
open import Haskell.Data.Maybe using (fromMaybe)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Range using (range; widthOf-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Simplify using (cnst)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; simplifyT-t; cnst-t)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value as V
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Target using (byAddr; lcMachine; lcOverlaps; lcSigs; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (callGv-same; module RunL; storeAt-same)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Assign using (Links; l-overlaps; module Assign)
open import Anamorph.Flow.Prop.Stmts using (in-fromList; in-concatMap; one-in; module Stmts)
open import Anamorph.Flow.Prop.Flags using (module Flags)
open import Anamorph.Flow.Prop.Block using (rev-same)
open import Anamorph.Flow.Prop.BlockSim
open import Anamorph.Flow.Prop.GraphSim
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Prim.Names.NameMaps
import Anamorph.Prim.Names.Maps as MP

module Select (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
              (FK : Copy.FreshOK cfg pc F RF Wd′) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
              (SP : ∀ {asg env σ₁ σ₂} → Rels.Keeps cfg pc F RF asg env σ₁ σ₂ → Rels.Keeps cfg pc F RF asg (withSplits pc env) σ₁ σ₂)
              (LK : Links cfg pc) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  open Graph cfg F RF Wd
  module OG = Graph cfg F RF Wd′
  open Stmts cfg pc F RF Wd Wd′ FK FO pm SP LK using (CallOK; StmtIn; ResOK; ArgsNF; Typed; t-w; t-ty; c-ok₁; c-ok₂; c-keep₁; c-keep₂; c-step; c-cut; c-reg; c-mode; Gives; g-mem; g-dep; ResAfter; kept-free; mode-free; args-nf-gs)
  open BlockSim cfg pc F RF Wd Wd′ FK FO pm SP LK using (TermIn; InvF)
  open GraphSim cfg pc F RF Wd Wd′ FK FO pm SP LK
  open PropValues cfg pc F RF FO pm using (CA)
  open Flags cfg pc F RF Wd′ using (exec-++)
  open Assign cfg pc F RF Wd′ FK FO pm SP LK using (InAssign; a-ty)

  -- -------------------------------------------------------------------------
  -- Two states that read the same

  record Same (σ τ : St) : Set where
    constructor mkSame
    field
      s-regs : ∀ n → regs σ n ≡ regs τ n
      s-mem  : SameMem σ τ
      s-ok₁  : Ok (regs σ)
      s-ok₂  : Ok (regs τ)
  open Same public

  same-refl : ∀ {σ} → Ok (regs σ) → Same σ σ
  same-refl o = mkSame (λ n → refl) (λ a → refl) o o

  -- The results set: the same.
  same-after : ∀ {σ τ} rs → Same σ τ → Same (afterCall rs σ) (afterCall rs τ)
  same-after {σ} {τ} rs S =
    mkSame (λ n → put-same (λ _ → HP.⊤) σ τ rs σ τ (λ r _ → s-regs S (regName (resReg r))) (λ m _ → s-regs S m) n HP.tt)
           (λ a → trans (cong (λ b → b a) (put-bytes σ rs σ)) (trans (s-mem S a) (sym (cong (λ b → b a) (put-bytes τ rs τ)))))
           (put-ok σ rs σ (s-ok₁ S)) (put-ok τ rs τ (s-ok₂ S))

  ev-same : ∀ {σ τ} → Same σ τ → ∀ e → evalS σ e ≡ evalS τ e
  ev-same {σ} {τ} S e = eval-same F σ τ (s-mem S) e (λ n _ → s-regs S n)

  evs-same : ∀ {σ τ} → Same σ τ → ∀ es → evalAll σ es ≡ evalAll τ es
  evs-same S []       = refl
  evs-same S (e ∷ es) = cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs)) (ev-same S e) (evs-same S es)

  -- -------------------------------------------------------------------------
  -- What the pass keeps of a binding: a constant, at its register

  record SB (k : String) (b : Bind) (σ : St) : Set where
    constructor sb-ok
    field
      sb-key : regName (bReg b) ≡ k
      sb-ty  : bVal b ∶ regW (bReg b)
      sb-c   : isConstE (bVal b) ≡ True
      sb-val : ev σ (bVal b) ≡ ev σ (RegE (bReg b))
  open SB public

  SOK : Env → St → Set
  SOK env σ = ∀ k b → Has k b env → SB k b σ

  -- A binding whose register reads as it did.
  sb-move : ∀ {k b σ σ′} → SB k b σ → regs σ′ (regName (bReg b)) ≡ regs σ (regName (bReg b)) → SB k b σ′
  sb-move {k} {b} {σ} {σ′} B q =
    sb-ok (sb-key B) (sb-ty B) (sb-c B)
      (trans (const-ev σ′ σ (bVal b) (sb-c B)) (trans (sb-val B) (cong (λ x → just (mod2 (bits (regW (bReg b))) x)) (sym q))))

  -- What forget keeps: what was there, of a name not forgotten.
  forget-in : ∀ {k} {b : Bind} (ns : List String) (env : Env) → Has k b (forget ns env) → Has k b env × elem k ns ≡ False
  forget-in {k} {b} ns env h =
    in-filter (λ kv → not (elem (HT.fst kv) ns)) (HT._,_ k b) env h ,
    not-T (in-filter-pass (λ kv → not (elem (HT.fst kv) ns)) (HT._,_ k b) env h)

  -- -------------------------------------------------------------------------
  -- An expression substituted from the bindings and simplified: its value

  module SubM {env : Env} {σ : St} (E : SOK env σ) where

    fe : Reg → HM.Maybe Expr
    fe x = lookupE x env

    record PT (r : Reg) (x : Expr) : Set where
      constructor pt-ok
      field
        pw  : widthOf x ≡ regW r
        pty : x ∶ regW r
        pv  : ev σ x ≡ ev σ (RegE r)
    open PT public

    bound : ∀ r b → SB (regName r) b σ → regW r ≡ regW (bReg b) → PT r (bVal b)
    bound r b B w =
      pt-ok (trans (widthOf-sound (sb-ty B)) (sym w)) (subst (bVal b ∶_) (sym w) (sb-ty B))
            (trans (sb-val B) (cong₂ (λ u n → just (mod2 (bits u) (regs σ n))) (sym w) (sb-key B)))

    pt-w : ∀ r b → lookupNM (regName r) env ≡ HM.Just b → eqW (regW r) (regW (bReg b)) ≡ True ⊎ eqW (regW r) (regW (bReg b)) ≡ False
         → PT r (fromMaybe (RegE r) (lookupAt r (HM.Just b)))
    pt-w r b eq (inj₁ t) =
      subst (λ x → PT r (fromMaybe (RegE r) x)) (sym (if-T t))
        (bound r b (E (regName r) b (lookup-has (regName r) env b eq)) (eqW-sound (regW r) (regW (bReg b)) t))
    pt-w r b eq (inj₂ f) = subst (λ x → PT r (fromMaybe (RegE r) x)) (sym (if-F f)) (pt-ok refl tReg refl)

    pt-at : ∀ r (m : HM.Maybe Bind) → lookupNM (regName r) env ≡ m → PT r (fromMaybe (RegE r) (lookupAt r m))
    pt-at r HM.Nothing  eq = pt-ok refl tReg refl
    pt-at r (HM.Just b) eq = pt-w r b eq (bool (eqW (regW r) (regW (bReg b))))

    ptr : ∀ r → PT r (val fe r)
    ptr r = pt-at r (lookupNM (regName r) env) refl

    sub-t : ∀ {w} e → e ∶ w → substE pc env e ∶ w
    sub-t e te = simplifyT-t (mach F σ) (pcMachine pc) (CA σ) (substWith fe e) (subst-t fe e te (λ r t → pty (ptr r)))

    sub-v : ∀ {w v} e → e ∶ w → ev σ e ≡ just v → ev σ (substE pc env e) ≡ just v
    sub-v e te h =
      run (V.simplifyT-ok (mach F σ) (fl FO σ) (pcMachine pc) (CA σ) (substWith fe e) (subst-t fe e te (λ r t → pty (ptr r))))
          (trans (Values.eval-subst fe F σ σ (λ a → refl) e (λ r t → pw (ptr r)) (λ r t → pv (ptr r))) h)

    sub-w : ∀ {w} e → e ∶ w → widthOf (substE pc env e) ≡ widthOf e
    sub-w e te = trans (widthOf-sound (sub-t e te)) (sym (widthOf-sound te))

    -- The arguments of a call
    bind-just : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) {y : B} → (m >>= f) ≡ just y → Σ A (λ x → m ≡ just x × f x ≡ just y)
    bind-just (just x) f h = x , refl , h
    bind-just nothing  f ()

    sArg : Arg → Arg
    sArg a = MkArg (argReg a) (substE pc env (argVal a))

    mutual
      args-v : ∀ (xs : List Arg) {avs} → (∀ e → In e (HP.map argVal xs) → Typed e) → evalAll σ (HP.map argVal xs) ≡ just avs
             → evalAll σ (HP.map argVal (HP.map sArg xs)) ≡ just avs
      args-v []       TY h = h
      args-v (x ∷ xs) TY h = args-c x xs TY (bind-just (evalS σ (argVal x)) _ h)

      args-c : ∀ (x : Arg) (xs : List Arg) {avs} → (∀ e → In e (HP.map argVal (x ∷ xs)) → Typed e)
             → Σ ℕ (λ v → evalS σ (argVal x) ≡ just v × (evalAll σ (HP.map argVal xs) >>= λ vs → just (v ∷ vs)) ≡ just avs)
             → evalAll σ (HP.map argVal (HP.map sArg (x ∷ xs))) ≡ just avs
      args-c x xs TY (v , hv , h2) = args-d x xs TY v hv (bind-just (evalAll σ (HP.map argVal xs)) _ h2)

      args-d : ∀ (x : Arg) (xs : List Arg) {avs} → (∀ e → In e (HP.map argVal (x ∷ xs)) → Typed e) → (v : ℕ) → evalS σ (argVal x) ≡ just v
             → Σ (List ℕ) (λ vs → evalAll σ (HP.map argVal xs) ≡ just vs × just (v ∷ vs) ≡ just avs)
             → evalAll σ (HP.map argVal (HP.map sArg (x ∷ xs))) ≡ just avs
      args-d x xs TY v hv (vs , hvs , h3) =
        trans (cong₂ (λ p q → p >>= λ v′ → q >>= λ vs′ → just (v′ ∷ vs′))
                     (sub-v (argVal x) (t-ty (TY (argVal x) in-here)) hv)
                     (args-v xs (λ e t → TY e (in-there t)) hvs))
              h3

  -- -------------------------------------------------------------------------
  -- The statements: the state of the pass, as they run

  record SimS (σ τ0 : St) (e : List Event) (s0 : State) : Set where
    constructor sims
    field
      s-τ    : St
      s-ran  : O.Exec τ0 (HP.reverse (fst s0)) s-τ e
      s-same : Same σ s-τ
      s-env  : SOK (snd s0) σ
  open SimS public

  rev-cons : ∀ (x : Stmt) (xs : List Stmt) → HP.reverse (x ∷ xs) ≡ HP.reverse xs ++ˡ (x ∷ [])
  rev-cons x xs = trans (rev-same (x ∷ xs)) (trans (unfold-reverse x xs) (cong (_++ˡ (x ∷ [])) (sym (rev-same xs))))

  -- A statement the pass gives, run as the original ran.
  emit : ∀ {σ σ′ τ0 e0 e τ′} (s0 : State) (S : SimS σ τ0 e0 s0) (s′ : Stmt) (env′ : Env)
       → O.Exec1 (s-τ S) s′ τ′ e → Same σ′ τ′ → SOK env′ σ′ → SimS σ′ τ0 (e0 ++ˡ e) (HT._,_ (s′ ∷ fst s0) env′)
  emit {τ0 = τ0} {e0} {e} {τ′} s0 S s′ env′ x Sm E =
    sims τ′
      (subst (λ l → O.Exec τ0 l τ′ (e0 ++ˡ e)) (sym (rev-cons s′ (fst s0)))
             (subst (O.Exec τ0 (HP.reverse (fst s0) ++ˡ (s′ ∷ [])) τ′) (cong (e0 ++ˡ_) (++-identityʳ e)) (exec-++ (s-ran S) (xCons x xNil))))
      Sm E

  -- None given: the state reads as it did.
  skip : ∀ {σ σ′ τ0 e0} (s0 : State) (S : SimS σ τ0 e0 s0) (env′ : Env) → Same σ′ (s-τ S) → SOK env′ σ′
       → SimS σ′ τ0 (e0 ++ˡ []) (HT._,_ (fst s0) env′)
  skip {τ0 = τ0} {e0} s0 S env′ Sm E = sims (s-τ S) (subst (O.Exec τ0 (HP.reverse (fst s0)) (s-τ S)) (sym (++-identityʳ e0)) (s-ran S)) Sm E

  -- A write, on two states that read the same.
  same-set : ∀ {σ τ} (r : Reg) (v : ℕ) → Same σ τ → Same (setReg r v σ) (setReg r v τ)
  same-set {σ} {τ} r v S =
    mkSame (λ n → local r v (regs σ) (regs τ) n (s-regs S n)) (s-mem S) (write-ok r v (regs σ) (s-ok₁ S)) (write-ok r v (regs τ) (s-ok₂ S))

  -- What a write leaves: what it does not overlap.
  kept-set : ∀ {σ} (r : Reg) (v : ℕ) (env : Env) → SOK env σ
           → ∀ k b → Has k b (forget (regName r ∷ pcOverlaps pc (regName r)) env) → SB k b (setReg r v σ)
  kept-set {σ} r v env E k b h =
    sb-move (E k b (proj₁ (forget-in (regName r ∷ pcOverlaps pc (regName r)) env h)))
      (frame r v (regs σ) (regName (bReg b))
        (subst (λ x → elem x (lcOverlaps cfg (regName r)) ≡ False) (sym (sb-key (E k b (proj₁ (forget-in (regName r ∷ pcOverlaps pc (regName r)) env h)))))
          (subst (λ (L : List String) → elem k L ≡ False) (l-overlaps LK (regName r))
            (HT.snd (||-F {k == regName r} (proj₂ (forget-in (regName r ∷ pcOverlaps pc (regName r)) env h)))))))

  -- A mode written a constant: holds it.
  new-set : ∀ {σ v} (r : Reg) (e′ : Expr) → Ok (regs σ) → Fits r → e′ ∶ regW r → isConstE e′ ≡ True → ev σ e′ ≡ just v
          → SB (regName r) (MkBind r e′) (setReg r v σ)
  new-set {σ} {v} r e′ ok f te c h =
    sb-ok refl te c (trans (const-ev (setReg r v σ) σ e′ c) (trans h (cong just (sym (write-read r v (regs σ) ok f (range (mach F σ) te h))))))

  new-eq : ∀ {σ v} (r : Reg) (e′ : Expr) → Ok (regs σ) → Fits r → e′ ∶ regW r → isConstE e′ ≡ True → ev σ e′ ≡ just v
         → ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r e′) → SB k b (setReg r v σ)
  new-eq r e′ ok f te c h .(regName r) .(MkBind r e′) refl = new-set r e′ ok f te c h

  new-or : ∀ {σ v} (r : Reg) (e′ : Expr) (env : Env) → Ok (regs σ) → Fits r → e′ ∶ regW r → isConstE e′ ≡ True → ev σ e′ ≡ just v → SOK env σ
         → ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r e′) ⊎ Has k b (forget (regName r ∷ pcOverlaps pc (regName r)) env)
         → SB k b (setReg r v σ)
  new-or r e′ env ok f te c h E k b (inj₁ q) = new-eq r e′ ok f te c h k b q
  new-or {v = v} r e′ env ok f te c h E k b (inj₂ t) = kept-set r v env E k b t

  -- What the pass knows after a write.
  sel-env : ∀ {σ v} (r : Reg) (e′ : Expr) (env : Env) → Ok (regs σ) → Fits r → e′ ∶ regW r → ev σ e′ ≡ just v → SOK env σ
          → (m c : Bool) → isConstE e′ ≡ c
          → SOK (if m && c then bind r e′ (forget (regName r ∷ pcOverlaps pc (regName r)) env)
                 else forget (regName r ∷ pcOverlaps pc (regName r)) env) (setReg r v σ)
  sel-env r e′ env ok f te h E True  True  q k b t =
    new-or r e′ env ok f te q h E k b (in-insert (HT._,_ k b) (regName r) (MkBind r e′) (forget (regName r ∷ pcOverlaps pc (regName r)) env) t)
  sel-env {v = v} r e′ env ok f te h E True  False q k b t = kept-set r v env E k b t
  sel-env {v = v} r e′ env ok f te h E False c     q k b t = kept-set r v env E k b t

  sel-mode : ∀ {σ τ0 e0 v} (s0 : State) (S : SimS σ τ0 e0 s0) (r : Reg) (e′ : Expr) → e′ ∶ regW r → ev σ e′ ≡ just v → Fits r
           → SimS (setReg r v σ) τ0 (e0 ++ˡ []) (selMode pc s0 r e′)
  sel-mode s0 S r e′ te h f =
    emit s0 S (Assign r e′) _ (xAssign (trans (sym (ev-same (s-same S) e′)) h) f) (same-set r _ (s-same S))
      (sel-env r e′ (snd s0) (s-ok₁ (s-same S)) f te h (s-env S) (elem (regName r) (pcModes pc)) (isConstE e′) refl)

  -- A register written what it reads: dropped.
  named-eq : ∀ (e : Expr) (r2 : Reg) → regNamed e ≡ HM.Just r2 → e ≡ RegE r2
  named-eq (Const _ _)   r2 ()
  named-eq (RegE r)      r2 refl = refl
  named-eq (MemE _ _)    r2 ()
  named-eq (Bin _ _ _)   r2 ()
  named-eq (Shift _ _ _) r2 ()
  named-eq (Rel _ _ _)   r2 ()
  named-eq (Logic _ _ _) r2 ()
  named-eq (Not _)       r2 ()
  named-eq (Un _ _)      r2 ()
  named-eq (ZExt _ _)    r2 ()
  named-eq (SExt _ _)    r2 ()
  named-eq (Trunc _ _)   r2 ()
  named-eq (Sel _ _ _)   r2 ()
  named-eq (Unk _ _)     r2 ()

  reg-w : ∀ {r2 w} → RegE r2 ∶ w → regW r2 ≡ w
  reg-w tReg = refl

  just-inj′ : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
  just-inj′ refl = refl

  -- What it reads is what was to be written.
  self-v : ∀ {σ v} (r r2 : Reg) → regName r ≡ regName r2 → regW r2 ≡ regW r → ev σ (RegE r2) ≡ just v
         → mod2 (bits (regW r)) (regs σ (regName r)) ≡ v
  self-v {σ} r r2 nm w h = trans (cong₂ (λ u n → mod2 (bits u) (regs σ n)) (sym w) nm) (just-inj′ h)

  self-same : ∀ {σ τ v} (r : Reg) → Fits r → Same σ τ → mod2 (bits (regW r)) (regs σ (regName r)) ≡ v → Same (setReg r v σ) τ
  self-same {σ} {τ} {v} r f S wv =
    mkSame (λ n → trans (write-self r (regs σ) v n (s-ok₁ S) f wv) (s-regs S n)) (s-mem S) (write-ok r v (regs σ) (s-ok₁ S)) (s-ok₂ S)

  self-env : ∀ {σ v} (r : Reg) (env : Env) → Ok (regs σ) → Fits r → mod2 (bits (regW r)) (regs σ (regName r)) ≡ v → SOK env σ → SOK env (setReg r v σ)
  self-env {σ} {v} r env ok f wv E k b t = sb-move (E k b t) (write-self r (regs σ) v (regName (bReg b)) ok f wv)

  self-sim : ∀ {σ τ0 e0 v} (s0 : State) (S : SimS σ τ0 e0 s0) (r r2 : Reg) (e′ : Expr) → e′ ≡ RegE r2 → e′ ∶ regW r → ev σ e′ ≡ just v
           → regName r ≡ regName r2 → Fits r → SimS (setReg r v σ) τ0 (e0 ++ˡ []) s0
  self-sim {σ} s0 S r r2 .(RegE r2) refl te h nm f =
    skip s0 S (snd s0) (self-same r f (s-same S) (self-v {σ} r r2 nm (reg-w te) h))
      (self-env r (snd s0) (s-ok₁ (s-same S)) f (self-v {σ} r r2 nm (reg-w te) h) (s-env S))

  sel-just : ∀ {σ τ0 e0 v} (s0 : State) (S : SimS σ τ0 e0 s0) (r r2 : Reg) (e′ : Expr) → e′ ≡ RegE r2 → e′ ∶ regW r → ev σ e′ ≡ just v
           → Fits r → (c : Bool) → (regName r == regName r2 && not (pcIO pc (regName r))) ≡ c
           → SimS (setReg r v σ) τ0 (e0 ++ˡ []) (if c then s0 else selMode pc s0 r e′)
  sel-just s0 S r r2 e′ q te h f True  t = self-sim s0 S r r2 e′ q te h (eqS (regName r) (regName r2) (HT.fst (&&-T t))) f
  sel-just s0 S r r2 e′ q te h f False t = sel-mode s0 S r e′ te h f

  sel-assign : ∀ {asg σ τ0 e0 v} (s0 : State) (S : SimS σ τ0 e0 s0) (r : Reg) (e : Expr) → InAssign asg r e → ev σ e ≡ just v → Fits r
             → (m : HM.Maybe Reg) → regNamed (substE pc (snd s0) e) ≡ m
             → SimS (setReg r v σ) τ0 (e0 ++ˡ []) (selAssign pc s0 r (substE pc (snd s0) e) m)
  sel-assign s0 S r e A h f HM.Nothing  q = sel-mode s0 S r (substE pc (snd s0) e) (SubM.sub-t (s-env S) e (a-ty A)) (SubM.sub-v (s-env S) e (a-ty A) h) f
  sel-assign s0 S r e A h f (HM.Just r2) q =
    sel-just s0 S r r2 (substE pc (snd s0) e) (named-eq (substE pc (snd s0) e) r2 q) (SubM.sub-t (s-env S) e (a-ty A)) (SubM.sub-v (s-env S) e (a-ty A) h) f
      (regName r == regName r2 && not (pcIO pc (regName r))) refl

  -- -------------------------------------------------------------------------
  -- A call

  -- Substitution keeps where each argument goes.
  sargs-regs : ∀ {env} {σ} (E : SOK env σ) (args : List Arg) → HP.map argReg (HP.map (SubM.sArg E) args) ≡ HP.map argReg args
  sargs-regs E []       = refl
  sargs-regs E (a ∷ as) = cong (argReg a ∷_) (sargs-regs E as)

  module CallM (CO : CallOK) where
    open RunL cfg F RF using (cut-++ʳ; exec-cut-++)

    by-ch : ∀ {σ τ σ′ τ′ tv gs avs c e e′} (rs : List Res) → Same σ τ → done Wd tv gs avs c σ σ′ e → done Wd′ tv gs avs c τ τ′ e′
          → Gives c rs σ′ τ′ → ∀ n → elem n (changedOf pc c rs) ≡ True ⊎ elem n (changedOf pc c rs) ≡ False → regs σ′ n ≡ regs τ′ n
    by-ch rs S d d₂ G n (inj₁ t) = g-dep G n t
    by-ch rs S d d₂ G n (inj₂ f) = trans (c-keep₁ CO rs n d f) (trans (s-regs S n) (sym (c-keep₂ CO rs n d₂ f)))

    same-fin : ∀ {σ τ σ′ tv gs avs c e} (rs : List Res) → Same σ τ → done Wd tv gs avs c σ σ′ e
             → Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ e × Gives c rs σ′ τ′)
             → Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ e × Same σ′ τ′)
    same-fin {c = c} rs S d (τ′ , d₂ , G) =
      τ′ , d₂ , mkSame (λ n → by-ch rs S d d₂ G n (bool (elem n (changedOf pc c rs)))) (g-mem G) (c-ok₁ CO d (s-ok₁ S)) (c-ok₂ CO d₂ (s-ok₂ S))

    -- A call, done from states that read the same: done in the output's
    -- world, to states that read the same.
    same-call : ∀ {σ τ σ′ tv gs avs c e} (rs : List Res) → ResOK rs → ArgsNF gs → Same σ τ → done Wd tv gs avs c σ σ′ e
              → Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ e × Same σ′ τ′)
    same-call rs RO AN S d = same-fin rs S d (c-step CO rs RO AN (s-mem S) (λ n _ _ → s-regs S n) (s-ok₂ S) d)

    -- A mode the convention fixes.
    mode-q : String HT.× Integer → List (String HT.× Bind)
    mode-q nv = maybe [] (λ r → HT._,_ (regName r) (MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) (pcRegAt pc (HT.fst nv))

    mode-one : ∀ {σ σ′ tv gs avs c e} (rs : List Res) → ResAfter c rs → done Wd tv gs avs c σ σ′ e → ∀ k b n v r → In (HT._,_ n v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r
             → elem k (pcClobbers pc c) ≡ True → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (cnst (regW r) v)) → SB k b (afterCall rs σ′)
    mode-one {σ′ = σ′} {c = c} rs RA d .(regName r) .(MkBind r (cnst (regW r) v)) n v r i eq cl refl =
      sb-ok refl (cnst-t (regW r) v) refl
        (sym (trans (cong (λ z → just (mod2 (bits (regW r)) z)) (mode-free CO c rs σ′ RA n v r i eq))
                    (c-mode CO n v r i eq (subst (λ z → elem z (pcClobbers pc c) ≡ True) (c-reg CO n r eq) cl) d)))

    mode-r : ∀ {σ σ′ tv gs avs c e} (rs : List Res) → ResAfter c rs → done Wd tv gs avs c σ σ′ e → ∀ k b (nv : String HT.× Integer) → In nv (pcModesAtCalls pc)
           → (m : HM.Maybe Reg) → pcRegAt pc (HT.fst nv) ≡ m → elem k (pcClobbers pc c) ≡ True
           → In (HT._,_ k b) (maybe [] (λ r → HT._,_ (regName r) (MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) m)
           → SB k b (afterCall rs σ′)
    mode-r rs RA d k b nv i HM.Nothing  eq cl ()
    mode-r rs RA d k b (HT._,_ n v) i (HM.Just r) eq cl t = mode-one rs RA d k b n v r i eq cl (one-in t)

    mode-at : ∀ {σ σ′ tv gs avs c e} (rs : List Res) → ResAfter c rs → done Wd tv gs avs c σ σ′ e → ∀ k b → elem k (pcClobbers pc c) ≡ True
            → Σ (String HT.× Integer) (λ nv → In nv (pcModesAtCalls pc) × In (HT._,_ k b) (mode-q nv)) → SB k b (afterCall rs σ′)
    mode-at rs RA d k b cl (nv , i , t) = mode-r rs RA d k b nv i (pcRegAt pc (HT.fst nv)) refl cl t

    mode-sb : ∀ {σ σ′ tv gs avs c e} (rs : List Res) → ResAfter c rs → done Wd tv gs avs c σ σ′ e → ∀ k b → Has k b (modesAfter pc c) → SB k b (afterCall rs σ′)
    mode-sb {c = c} rs RA d k b h =
      mode-at rs RA d k b (in-filter-pass (λ kv → elem (HT.fst kv) (pcClobbers pc c)) (HT._,_ k b) (modesAtCalls pc) h)
        (in-concatMap mode-q (pcModesAtCalls pc) (in-fromList (HT._,_ k b) _ (in-filter (λ kv → elem (HT.fst kv) (pcClobbers pc c)) (HT._,_ k b) (modesAtCalls pc) h)))

    kf-of : ∀ {σ c} (rs : List Res) (env : Env) → SOK env σ → ∀ k b → Has k b (forget (changedOf pc c rs) env)
          → elem (regName (bReg b)) (changedOf pc c rs) ≡ False
    kf-of {c = c} rs env E k b h =
      subst (λ x → elem x (changedOf pc c rs) ≡ False) (sym (sb-key (E k b (proj₁ (forget-in (changedOf pc c rs) env h)))))
            (proj₂ (forget-in (changedOf pc c rs) env h))

    call-kept : ∀ {σ σ′ tv gs avs c e} (rs : List Res) (env : Env) → done Wd tv gs avs c σ σ′ e → SOK env σ
              → ∀ k b → Has k b (forget (changedOf pc c rs) env) → SB k b (afterCall rs σ′)
    call-kept {σ′ = σ′} {c = c} rs env d E k b h =
      sb-move (E k b (proj₁ (forget-in (changedOf pc c rs) env h)))
        (trans (kept-free c rs σ′ (regName (bReg b)) (kf-of rs env E k b h))
               (c-keep₁ CO rs (regName (bReg b)) d (kf-of rs env E k b h)))

    call-or : ∀ {σ σ′ tv gs avs c e} (rs : List Res) (env : Env) → ResAfter c rs → done Wd tv gs avs c σ σ′ e → SOK env σ
            → ∀ k b → Has k b (modesAfter pc c) ⊎ Has k b (forget (changedOf pc c rs) env) → SB k b (afterCall rs σ′)
    call-or rs env RA d E k b (inj₁ t) = mode-sb rs RA d k b t
    call-or rs env RA d E k b (inj₂ t) = call-kept rs env d E k b t

    call-env : ∀ {σ σ′ tv gs avs c e} (rs : List Res) (env : Env) → ResAfter c rs → done Wd tv gs avs c σ σ′ e → SOK env σ
             → SOK (unionNM (modesAfter pc c) (forget (changedOf pc c rs) env)) (afterCall rs σ′)
    call-env {c = c} rs env RA d E k b t =
      call-or rs env RA d E k b (in-union (HT._,_ k b) (modesAfter pc c) (forget (changedOf pc c rs) env) t)

    -- The call substituted, run from the state of the pass.
    call-emit : ∀ {σ σ′ τ0 e0 e} (s0 : State) (S : SimS σ τ0 e0 s0) (t : Expr) (c : Conv) (args : List Arg) (rs : List Res) {tv avs}
              → O.evalS (s-τ S) (substE pc (snd s0) t) ≡ just tv → O.evalAll (s-τ S) (HP.map argVal (HP.map (SubM.sArg (s-env S)) args)) ≡ just avs
              → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ e → ResAfter c rs → (∀ y → In y rs → Fits (resVar y))
              → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c (s-τ S) τ′ e × Same σ′ τ′)
              → SimS (afterCall rs σ′) τ0 (e0 ++ˡ e) (selStep pc s0 (Call t c args rs))
    call-emit {σ} {e = e} s0 S t c args rs {tv} {avs} ht′ ha′ d RA fr (τ′ , d₂ , Sm) =
      emit s0 S (Call (substE pc (snd s0) t) c (HP.map (SubM.sArg (s-env S)) args) rs) _
        (xCall ht′ ha′ (subst₂ (λ gs vs → done Wd′ tv gs vs c (s-τ S) τ′ e)
                               (sym (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (sargs-regs (s-env S) args)))
                               (sym (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs (s-τ S)) z avs) (sargs-regs (s-env S) args)))
                         (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs c (s-τ S) τ′ e)
                                (callGv-same cfg (regs σ) (regs (s-τ S)) tv args avs (s-regs (s-same S))) d₂)) fr)
        (same-after rs Sm) (call-env rs (snd s0) RA d (s-env S))

    -- -----------------------------------------------------------------------
    -- A statement, and the statements

    sstep : ∀ {asg σ σ′ τ0 e0 e} (s0 : State) (s : Stmt) → SimS σ τ0 e0 s0 → StmtIn asg s → Exec1 σ s σ′ e
          → SimS σ′ τ0 (e0 ++ˡ e) (selStep pc s0 s)
    sstep s0 .(Assign r e) S A (xAssign {r = r} {e = e} h f) =
      sel-assign s0 S r e A h f (regNamed (substE pc (snd s0) e)) refl
    sstep {σ = σ} s0 .(Store a e) S (ta , te) (xStore {a = a} {e = e} {x = x} {v = v} ha he) =
      emit s0 S (Store (substE pc (snd s0) a) (substE pc (snd s0) e)) (snd s0)
        (xStore (trans (sym (ev-same (s-same S) (substE pc (snd s0) a))) (SubM.sub-v (s-env S) a (t-ty ta) ha))
                (trans (sym (ev-same (s-same S) (substE pc (snd s0) e))) (SubM.sub-v (s-env S) e (t-ty te) he)))
        (mkSame (s-regs (s-same S))
           (λ n → trans (cong (λ w → storeAt cp (bits w) x v (bytes σ) n) (sym (SubM.sub-w (s-env S) e (t-ty te))))
                        (storeAt-same cp (bytes σ) (bytes (s-τ S)) (s-mem (s-same S)) (bits (widthOf (substE pc (snd s0) e))) x v n))
           (s-ok₁ (s-same S)) (s-ok₂ (s-same S)))
        (λ k b t → sb-move (s-env S k b t) refl)
    sstep s0 .(Call t c args rs) S (tt′ , TY , RO , AN , RA) (xCall {t = t} {c = c} {args = args} {rs = rs} {tv = tv} {avs = avs} ht ha d fr) =
      call-emit s0 S t c args rs
        (trans (sym (ev-same (s-same S) (substE pc (snd s0) t))) (SubM.sub-v (s-env S) t (t-ty tt′) ht))
        (trans (sym (evs-same (s-same S) (HP.map argVal (HP.map (SubM.sArg (s-env S)) args)))) (SubM.args-v (s-env S) args TY ha))
        d RA fr (same-call rs RO (args-nf-gs CO tv args avs AN) (s-same S) d)
    sstep s0 .(Comment _) S _ xComment = emit s0 S (Comment _) (snd s0) xComment (s-same S) (s-env S)
    sstep s0 .(Intrinsic _) S _ xIntrinsic = emit s0 S (Intrinsic _) (snd s0) xIntrinsic (s-same S) (s-env S)

    steps : ∀ {asg σ σ′ τ0 e0 e} (s0 : State) (ss : List Stmt) → SimS σ τ0 e0 s0 → (∀ s → In s ss → StmtIn asg s) → Exec σ ss σ′ e
          → SimS σ′ τ0 (e0 ++ˡ e) (foldl (selStep pc) s0 ss)
    steps {e0 = e0} s0 [] S SI xNil = subst (λ q → SimS _ _ q s0) (sym (++-identityʳ e0)) S
    steps {e0 = e0} s0 (s ∷ ss) S SI (xCons {e = e₁} {e′ = e₂} x xs) =
      subst (λ q → SimS _ _ q (foldl (selStep pc) (selStep pc s0 s) ss)) (++-assoc e0 e₁ e₂)
        (steps (selStep pc s0 s) ss (sstep s0 s S (SI s in-here) x) (λ s′ t → SI s′ (in-there t)) xs)

    sel-if : ∀ (s0 : State) (r : Reg) (e : Expr) (b : Bool) → Suf (fst s0) (fst (if b then s0 else selMode pc s0 r e))
    sel-if s0 r e True  = [] , refl
    sel-if s0 r e False = _ ∷ [] , refl

    sel-asg : ∀ (s0 : State) (r : Reg) (e : Expr) (m : HM.Maybe Reg) → Suf (fst s0) (fst (selAssign pc s0 r e m))
    sel-asg s0 r e HM.Nothing   = _ ∷ [] , refl
    sel-asg s0 r e (HM.Just r2) = sel-if s0 r e (regName r == regName r2 && not (pcIO pc (regName r)))

    -- What the pass gives only grows.
    sel-suf : ∀ (s0 : State) (s : Stmt) → Suf (fst s0) (fst (selStep pc s0 s))
    sel-suf s0 (Assign r e) = sel-asg s0 r (substE pc (snd s0) e) (regNamed (substE pc (snd s0) e))
    sel-suf s0 (Store _ _) = _ ∷ [] , refl
    sel-suf s0 (Call _ _ _ _) = _ ∷ [] , refl
    sel-suf s0 (Todo _ _) = _ ∷ [] , refl
    sel-suf s0 Ret = _ ∷ [] , refl
    sel-suf s0 (Goto _) = _ ∷ [] , refl
    sel-suf s0 (IfGoto _ _) = _ ∷ [] , refl
    sel-suf s0 (Switch _ _) = _ ∷ [] , refl
    sel-suf s0 (Intrinsic _) = _ ∷ [] , refl
    sel-suf s0 (Comment _) = _ ∷ [] , refl

    -- A call cut inside: the call the pass gives, cut alike, with what
    -- comes after it never reached.
    cut-call : ∀ {σ τ0 e0 e} (s0 : State) (S : SimS σ τ0 e0 s0) (t : Expr) (c : Conv) (args : List Arg) (rs : List Res) (ss : List Stmt)
             → O.Cut1 (s-τ S) (Call (substE pc (snd s0) t) c (HP.map (SubM.sArg (s-env S)) args) rs) e
             → Suf (fst (selStep pc s0 (Call t c args rs))) (fst (foldl (selStep pc) (selStep pc s0 (Call t c args rs)) ss))
             → O.ExecCut τ0 (HP.reverse (fst (foldl (selStep pc) (selStep pc s0 (Call t c args rs)) ss))) (e0 ++ˡ e)
    cut-call {τ0 = τ0} {e0} {e} s0 S t c args rs ss k (zr , eq) =
      subst (λ l → O.ExecCut τ0 l (e0 ++ˡ e))
            (sym (trans (rev-same (fst (foldl (selStep pc) (selStep pc s0 (Call t c args rs)) ss))) (trans (cong reverse eq)
                   (trans (reverse-++ zr (Call (substE pc (snd s0) t) c (HP.map (SubM.sArg (s-env S)) args) rs ∷ fst s0))
                          (cong (_++ˡ reverse zr) (trans (sym (rev-same (Call (substE pc (snd s0) t) c (HP.map (SubM.sArg (s-env S)) args) rs ∷ fst s0)))
                                                         (rev-cons (Call (substE pc (snd s0) t) c (HP.map (SubM.sArg (s-env S)) args) rs) (fst s0))))))))
            (cut-++ʳ (exec-cut-++ (s-ran S) (cHere k)))

    scut-here : ∀ {asg σ τ0 e0 e} (s0 : State) (s : Stmt) (ss : List Stmt) → (S : SimS σ τ0 e0 s0) → StmtIn asg s → Cut1 σ s e
              → O.ExecCut τ0 (HP.reverse (fst (foldl (selStep pc) (selStep pc s0 s) ss))) (e0 ++ˡ e)
    scut-here {σ = σ} {e = e} s0 .(Call t c args rs) ss S (tt′ , TY , _ , AN , _) (xCallCut {t = t} {c = c} {args = args} {rs = rs} {tv = tv} {avs = avs} ht ha k) =
      cut-call s0 S t c args rs ss
        (xCallCut (trans (sym (ev-same (s-same S) (substE pc (snd s0) t))) (SubM.sub-v (s-env S) t (t-ty tt′) ht))
                  (trans (sym (evs-same (s-same S) (HP.map argVal (HP.map (SubM.sArg (s-env S)) args)))) (SubM.args-v (s-env S) args TY ha))
                  (subst₂ (λ gs vs → cut Wd′ tv gs vs c (s-τ S) e)
                          (sym (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (sargs-regs (s-env S) args)))
                          (sym (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs (s-τ S)) z avs) (sargs-regs (s-env S) args)))
                    (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs c (s-τ S) e)
                           (callGv-same cfg (regs σ) (regs (s-τ S)) tv args avs (s-regs (s-same S)))
                           (c-cut CO (args-nf-gs CO tv args avs AN) (s-mem (s-same S)) (λ n _ _ → s-regs (s-same S) n) (s-ok₂ (s-same S)) k))))
        (foldl-suf (selStep pc) sel-suf (selStep pc s0 (Call t c args rs)) ss)

    -- Statements cut inside a call.
    scut : ∀ {asg σ τ0 e0 e} (s0 : State) (ss : List Stmt) → SimS σ τ0 e0 s0 → (∀ s → In s ss → StmtIn asg s) → ExecCut σ ss e
         → O.ExecCut τ0 (HP.reverse (fst (foldl (selStep pc) s0 ss))) (e0 ++ˡ e)
    scut s0 (s ∷ ss) S SI (cHere k) = scut-here s0 s ss S (SI s in-here) k
    scut {e0 = e0} s0 (s ∷ ss) S SI (cThere {e = e₁} {e′ = e₂} x xs) =
      subst (O.ExecCut _ _) (++-assoc e0 e₁ e₂)
        (scut (selStep pc s0 s) ss (sstep s0 s S (SI s in-here) x) (λ s′ t → SI s′ (in-there t)) xs)

  -- -------------------------------------------------------------------------
  -- The function: the blocks the pass gives, by address

  -- How the runs end, alike: in states that read the same; a return, the
  -- same values.
  module Fun (CO : CallOK) (entry : Integer) (bs : List Block) where
    open CallM CO
    open Fn CO entry (modeDataflow pc entry bs) bs using (asg; MChecks; mc-widths; mc-modes; mc-stmts; mc-term; MEnt; m-modes; mnext; ment0; RetArgs; arg-in)

    seeds : AddrMap Env
    seeds = modeDataflow pc entry bs

    sel : Block → Block
    sel = selectBlock pc seeds

    bs′ : List Block
    bs′ = HP.map sel bs

    map-sel : ∀ (xs : List Block) → HP.map (λ b → HT._,_ (bStart b) b) (HP.map sel xs) ≡ HP.map (λ x → HT._,_ (bStart x) (sel x)) xs
    map-sel []       = refl
    map-sel (x ∷ xs) = cong (HT._,_ (bStart x) (sel x) ∷_) (map-sel xs)

    look-sel : ∀ a → lookupM a (byAddr bs′) ≡ MP.fmapM sel (lookupM a (byAddr bs))
    look-sel a = trans (cong (λ l → lookupM a (fromListM l)) (map-sel bs)) (MP.lookup-keyed bStart sel a bs)

    data SMatch : Final → Final → Set where
      sRet  : ∀ {xs ys σ τ} → Same σ τ → RetArgs xs σ ys τ → SMatch (fRet xs σ) (fRet ys τ)
      sEnd  : ∀ {σ τ} → Same σ τ → SMatch (fEnd σ) (fEnd τ)
      sOut  : ∀ {a σ τ} → Same σ τ → SMatch (fOut a σ) (fOut a τ)
      sCut  : SMatch fCut fCut
      sSame : ∀ {fin} → SMatch fin fin

    -- Where the end goes, alike.
    data NR (σ τ : St) : Next → Next → Set where
      nTo  : ∀ {a} → NR σ τ (goTo a) (goTo a)
      nEnd : NR σ τ goEnd goEnd
      nRet : ∀ {xs ys} → RetArgs xs σ ys τ → NR σ τ (goRet xs) (goRet ys)

    go-sel : ∀ {env σ τ nx} (t : Term) → SOK env σ → Same σ τ → TermIn t → Go σ t nx
           → Σ Next (λ nx′ → OG.Go τ (mapTerm (substE pc env) t) nx′ × NR σ τ nx nx′)
    go-sel {env} (TRet xs) E S T gRet =
      _ , gRet ,
        nRet (substE pc env , refl ,
              λ a i h → trans (sym (ev-same S (substE pc env (argVal a)))) (SubM.sub-v E (argVal a) (t-ty (T (argVal a) (arg-in xs a i))) h))
    go-sel TEnd       E S T gEnd  = goEnd , gEnd , nEnd
    go-sel (TFall n)  E S T gFall = goTo n , gFall , nTo
    go-sel (TGoto g)  E S T gGoto = goTo g , gGoto , nTo
    go-sel {env} (TIf c g n) E S T (gIfT h) =
      goTo g , gIfT (trans (sym (ev-same S (substE pc env c))) (SubM.sub-v E c (t-ty (T c in-here)) h)) , nTo
    go-sel {env} (TIf c g n) E S T (gIfF h) =
      goTo n , gIfF (trans (sym (ev-same S (substE pc env c))) (SubM.sub-v E c (t-ty (T c in-here)) h)) , nTo
    go-sel {env} (TSwitch e ts) E S T (gSw h i) =
      _ , gSw (trans (sym (ev-same S (substE pc env e))) (SubM.sub-v E e (t-ty (T e in-here)) h)) i , nTo

    -- What a block starts from: the constants of its modes.
    env0 : Block → Env
    env0 b = filterNM isConstB (findWithDefaultM emptyNM (bStart b) seeds)

    sok0 : ∀ {σ σ₂} (b : Block) → lookupM (bStart b) (byAddr bs) ≡ HM.Just b → MEnt (bStart b) σ σ₂ → SOK (env0 b) σ
    sok0 {σ} {σ₂} b lk E k c h =
      sb-ok (b-key (m-modes E b lk k c (in-filter (λ kv → isConstB (HT.snd kv)) (HT._,_ k c) (findWithDefaultM emptyNM (bStart b) seeds) h)))
            (b-ty (m-modes E b lk k c (in-filter (λ kv → isConstB (HT.snd kv)) (HT._,_ k c) (findWithDefaultM emptyNM (bStart b) seeds) h)))
            (in-filter-pass (λ kv → isConstB (HT.snd kv)) (HT._,_ k c) (findWithDefaultM emptyNM (bStart b) seeds) h)
            (trans (const-ev σ (hyb σ σ₂) (bVal c) (in-filter-pass (λ kv → isConstB (HT.snd kv)) (HT._,_ k c) (findWithDefaultM emptyNM (bStart b) seeds) h))
                   (b-val (m-modes E b lk k c (in-filter (λ kv → isConstB (HT.snd kv)) (HT._,_ k c) (findWithDefaultM emptyNM (bStart b) seeds) h))))

    -- A block's statements, run.
    block-steps : MChecks → ∀ {σ σ′ σ₂ τ e} (b : Block) → In b bs → lookupM (bStart b) (byAddr bs) ≡ HM.Just b → MEnt (bStart b) σ σ₂
                → Same σ τ → Exec σ (bStmts b) σ′ e → SimS σ′ τ e (foldl (selStep pc) (HT._,_ [] (env0 b)) (bStmts b))
    block-steps C {τ = τ} b ib lk E S x = steps (HT._,_ [] (env0 b)) (bStmts b) (sims τ xNil S (sok0 b lk E)) (mc-stmts C b ib) x

    at-start : ∀ {a} (b : Block) → lookupM a (byAddr bs) ≡ HM.Just b → lookupM (bStart b) (byAddr bs) ≡ HM.Just b
    at-start {a} b lk = subst (λ q → lookupM q (byAddr bs) ≡ HM.Just b) (sym (found-at bs a b lk)) lk

    ment-at : ∀ {a σ σ₂} (b : Block) → lookupM a (byAddr bs) ≡ HM.Just b → MEnt a σ σ₂ → MEnt (bStart b) σ σ₂
    ment-at {a} {σ} {σ₂} b lk E = subst (λ q → MEnt q σ σ₂) (sym (found-at bs a b lk)) E

    look-out : ∀ {a} (b : Block) → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr bs′) ≡ HM.Just (sel b)
    look-out {a} b lk = trans (look-sel a) (cong (MP.fmapM sel) lk)

    -- -----------------------------------------------------------------------
    -- A run, and the run of what the pass gives

    mutual
      ssim : MChecks → ∀ {a σ σ₂ τ e fin} → Runs bs a σ e fin → MEnt a σ σ₂ → Same σ τ
           → Σ Final (λ fin₂ → OG.Runs bs′ a τ e fin₂ × SMatch fin fin₂)
      ssim C rCut E S = fCut , rCut , sCut
      ssim C {a} {τ = τ} (rOut nf) E S = fOut a τ , rOut (trans (look-sel a) (cong (MP.fmapM sel) nf)) , sOut S
      ssim C {a} (rStop {b = b} lk x) E S =
        fCut , rStop (look-out b lk) (s-ran (block-steps C b (found-in bs a b lk) (at-start b lk) (ment-at b lk E) S x)) , sCut
      ssim C {a} {τ = τ} (rStopIn {b = b} lk x) E S =
        fCut , rStopIn (look-out b lk)
                 (scut (HT._,_ [] (env0 b)) (bStmts b) (sims τ xNil S (sok0 b (at-start b lk) (ment-at b lk E))) (mc-stmts C b (found-in bs a b lk)) x) , sCut
      ssim C {a} (rBlock {b = b} lk x g th) E S =
        sblock C a b lk x g th (ment-at b lk E) S (block-steps C b (found-in bs a b lk) (at-start b lk) (ment-at b lk E) S x)

      sblock : MChecks → ∀ (a : Integer) (b : Block) {σ σ′ σ₂ τ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b
             → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin → MEnt (bStart b) σ σ₂ → Same σ τ
             → (SF : SimS σ′ τ e (foldl (selStep pc) (HT._,_ [] (env0 b)) (bStmts b)))
             → Σ Final (λ fin₂ → OG.Runs bs′ a τ (e ++ˡ e′) fin₂ × SMatch fin fin₂)
      sblock C a b lk x g th E S SF =
        sgo C a b lk x g th E SF
          (go-sel (bTerm b) (s-env SF) (s-same SF) (mc-term C b (found-in bs a b lk)) g)

      sgo : MChecks → ∀ (a : Integer) (b : Block) {σ σ′ σ₂ τ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b
          → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin → MEnt (bStart b) σ σ₂
          → (SF : SimS σ′ τ e (foldl (selStep pc) (HT._,_ [] (env0 b)) (bStmts b)))
          → Σ Next (λ nx′ → OG.Go (s-τ SF) (bTerm (sel b)) nx′ × NR σ′ (s-τ SF) nx nx′)
          → Σ Final (λ fin₂ → OG.Runs bs′ a τ (e ++ˡ e′) fin₂ × SMatch fin fin₂)
      sgo C a b lk x g th E SF (nx′ , go′ , nr) =
        sfin a b lk SF go′ (sthen C a b lk x g E SF nr th)

      sfin : ∀ (a : Integer) (b : Block) {σ′ τ e e′ nx′ fin} → lookupM a (byAddr bs) ≡ HM.Just b
           → (SF : SimS σ′ τ e (foldl (selStep pc) (HT._,_ [] (env0 b)) (bStmts b)))
           → OG.Go (s-τ SF) (bTerm (sel b)) nx′
           → Σ Final (λ fin₂ → OG.Then bs′ nx′ (s-τ SF) e′ fin₂ × SMatch fin fin₂)
           → Σ Final (λ fin₂ → OG.Runs bs′ a τ (e ++ˡ e′) fin₂ × SMatch fin fin₂)
      sfin a b lk SF go′ (fin₂ , th′ , m) = fin₂ , rBlock (look-out b lk) (s-ran SF) go′ th′ , m

      sthen : MChecks → ∀ (a : Integer) (b : Block) {σ σ′ σ₂ τ e e′ nx nx′ fin} → lookupM a (byAddr bs) ≡ HM.Just b
            → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → MEnt (bStart b) σ σ₂
            → (SF : SimS σ′ τ e (foldl (selStep pc) (HT._,_ [] (env0 b)) (bStmts b)))
            → NR σ′ (s-τ SF) nx nx′ → Then bs nx σ′ e′ fin
            → Σ Final (λ fin₂ → OG.Then bs′ nx′ (s-τ SF) e′ fin₂ × SMatch fin fin₂)
      sthen C a b lk x g E SF nTo (tTo r) =
        sto (ssim C r (proj₂ (mnext C b (found-in bs a b lk) (at-start b lk) E x g)) (s-same SF))
      sthen C a b lk x g E SF nEnd tEnd = fEnd (s-τ SF) , tEnd , sEnd (s-same SF)
      sthen C a b lk x g E SF (nRet R) tRet = fRet _ (s-τ SF) , tRet , sRet (s-same SF) R

      sto : ∀ {a τ e fin} → Σ Final (λ fin₂ → OG.Runs bs′ a τ e fin₂ × SMatch fin fin₂) → Σ Final (λ fin₂ → OG.Then bs′ (goTo a) τ e fin₂ × SMatch fin fin₂)
      sto (fin₂ , r , m) = fin₂ , tTo r , m

    -- -----------------------------------------------------------------------
    -- Where the pass changes nothing, the blocks are kept: in the output's
    -- world, from the same state, each call done as in the input's.

    module SS = SameW cfg F RF Wd Wd′

    to-same : ∀ {σ τ} → SS.Sm σ τ → Same σ τ
    to-same q = mkSame (SS.s-regs q) (SS.s-mem q) (SS.s-ok₁ q) (SS.s-ok₂ q)

    from-same : ∀ {σ τ} → Same σ τ → SS.Sm σ τ
    from-same q = SS.same-ok (s-regs q) (s-mem q) (s-ok₁ q) (s-ok₂ q)

    same-sm : ∀ {σ′ τ tv gs avs c e} → Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ e × Same σ′ τ′)
            → P.Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ e P.× SS.Sm σ′ τ′)
    same-sm (τ′ , d , q) = τ′ P., (d P., from-same q)

    same-stmt : ∀ {asg} s → StmtIn asg s → SS.SameS s
    same-stmt (Call t c args rs) (_ , _ , RO , AN , _) = record
      { c-step = λ {tv} {avs} q ht d → same-sm (same-call rs RO (args-nf-gs CO tv args avs AN) (to-same q) d)
      ; c-cut  = λ {tv} {avs} q ht k → c-cut CO (args-nf-gs CO tv args avs AN) (SS.s-mem q) (λ n _ _ → SS.s-regs q n) (SS.s-ok₂ q) k }
    same-stmt (Assign _ _) _ = tt
    same-stmt (Store _ _) _ = tt
    same-stmt Ret _ = tt
    same-stmt (Goto _) _ = tt
    same-stmt (IfGoto _ _) _ = tt
    same-stmt (Switch _ _) _ = tt
    same-stmt (Intrinsic _) _ = tt
    same-stmt (Comment _) _ = tt
    same-stmt (Todo _ _) _ = tt

    same-stmts : ∀ {asg ss} → (∀ s → In s ss → StmtIn asg s) → ∀ s → In s ss → SS.SameS s
    same-stmts SI s i = same-stmt s (SI s i)

    -- A return: its arguments, the same.
    arg-id : ∀ (xs : List Arg) → xs ≡ HP.map (λ a → MkArg (argReg a) (argVal a)) xs
    arg-id []               = refl
    arg-id (MkArg r v ∷ xs) = cong (MkArg r v ∷_) (arg-id xs)

    fin-same : ∀ {fin fin′} → SS.FinSm fin fin′ → SMatch fin fin′
    fin-same (SS.fsRet {xs} q) = sRet (to-same q) ((λ e → e) , arg-id xs , λ a i h → trans (sym (ev-same (to-same q) (argVal a))) h)
    fin-same (SS.fsEnd q) = sEnd (to-same q)
    fin-same (SS.fsOut q) = sOut (to-same q)
    fin-same SS.fsCut     = sCut

    kept : ∀ {bs₀ a σ e fin} → P.Σ Final (λ f → OG.Runs bs₀ a σ e f P.× SS.FinSm fin f) → Σ Final (λ f → OG.Runs bs₀ a σ e f × SMatch fin f)
    kept (f P., (r P., w)) = f , r , fin-same w

    -- -----------------------------------------------------------------------
    -- The theorem: from the entry, the same calls, and ends alike.

    select-all-sim : ∀ {σ σ₂ e fin} → MChecks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ σ₂)
                   → Keeps asg emptyNM σ σ₂ → InvF σ σ₂ → Runs bs entry σ e fin
                   → Σ Final (λ fin₂ → OG.Runs bs′ entry σ e fin₂ × SMatch fin fin₂)
    select-all-sim C MA K I r = ssim C r (ment0 C MA K I) (same-refl (r-ok₁ K))

    sel-or : ∀ {σ σ₂ e fin} → MChecks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ σ₂)
           → Keeps asg emptyNM σ σ₂ → InvF σ σ₂ → Runs bs entry σ e fin
           → (c : Bool) → Σ Final (λ fin₂ → OG.Runs (if c then bs else bs′) entry σ e fin₂ × SMatch fin fin₂)
    sel-or {σ} C MA K I r True  = kept (SS.SRuns.runs-same bs (λ a b lk → same-stmts (mc-stmts C b (found-in bs a b lk))) (SS.same-ok (λ _ → refl) (λ _ → refl) (r-ok₁ K) (r-ok₁ K)) r)
    sel-or C MA K I r False = select-all-sim C MA K I r

    select-sim : ∀ {σ σ₂ e fin} → MChecks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ σ₂)
               → Keeps asg emptyNM σ σ₂ → InvF σ σ₂ → Runs bs entry σ e fin
               → Σ Final (λ fin₂ → OG.Runs (selectRegisters pc entry bs) entry σ e fin₂ × SMatch fin fin₂)
    select-sim C MA K I r = sel-or C MA K I r (not (any (selects pc) (concatMap blockExprs bs)))

    select-checked-sim : ∀ {σ σ₂ e fin} → MChecks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ σ₂)
                       → Keeps asg emptyNM σ σ₂ → InvF σ σ₂ → Runs bs entry σ e fin
                       → Σ Final (λ fin₂ → OG.Runs (selectChecked pc entry bs) entry σ e fin₂ × SMatch fin fin₂)
    select-checked-sim {σ} {e = e} {fin} C MA K I r =
      subst (λ z → Σ Final (λ f → OG.Runs z entry σ e f × SMatch fin f)) (sym (if-T (&&-I (mc-widths C) (mc-modes C)))) (select-sim C MA K I r)
