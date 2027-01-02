-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- A block propagated: from where the relation
-- holds on entry, its statements give the same calls, its end goes to the
-- same place, and the relation holds at the end, every flag in its
-- variable, for the blocks after.
module Anamorph.Flow.Prop.BlockSim where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse; length)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (reverse) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; reverse-++; ++-identityʳ)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Stmt
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Target using (lcMachine; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (module RunL)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Flags
open import Anamorph.Flow.Prop.Keep
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Assign using (Links; reg-ty; any-mem-F; module Assign)
open import Anamorph.Flow.Prop.Stmts
open import Anamorph.Flow.Prop.Block using (taken; sets-cm; rev-same)
open import Anamorph.Flow.Prop.Emit using (Suf)
import Data.List.Base
open import Anamorph.Prim using (subI)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Prim.Names.NameMaps

-- A register read: its name is mentioned.
mentions-in : ∀ (r : Reg) (rs : List Reg) → r ∈R rs → elem (regName r) (HP.map regName rs) ≡ True
mentions-in r (r ∷ rs) here      = ||-l (elem (regName r) (HP.map regName rs)) (eqS-refl (regName r))
mentions-in r (s ∷ rs) (there i) = ||-r (regName r == regName s) (mentions-in r rs i)

module BlockSim (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
                (FK : Copy.FreshOK cfg pc F RF Wd′) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
                (SP : ∀ {asg env σ₁ σ₂} → Rels.Keeps cfg pc F RF asg env σ₁ σ₂ → Rels.Keeps cfg pc F RF asg (withSplits pc env) σ₁ σ₂)
                (LK : Links cfg pc) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  open Copy cfg pc F RF Wd′ using (fresh-virtual; reg-fit)
  open Flags cfg pc F RF Wd′
  open Keep cfg pc F RF Wd′ FK FO pm
  open Stmts cfg pc F RF Wd Wd′ FK FO pm SP LK
  open Assign cfg pc F RF Wd′ FK FO pm SP LK using (Sim; zs; shape; after; ran; kept)

  -- -------------------------------------------------------------------------
  -- Every flag in its variable

  InvF : St → St → Set
  InvF σ₁ σ₂ = ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → InVar σ₁ σ₂ k q

  invar-from : ∀ (σ₁ σ₂ : St) (k : String) (q v r : Reg) → regName v ≡ flagVar k → regName r ≡ k → regW v ≡ regW q → regW r ≡ regW q
             → pcVirtual pc (regName v) ≡ False
             → mod2 (bits (regW v)) (regs (hyb σ₁ σ₂) (regName v)) ≡ mod2 (bits (regW r)) (regs σ₁ (regName r)) → InVar σ₁ σ₂ k q
  invar-from σ₁ σ₂ k q v r nv nr wv wr pv h =
    trans (cong₂ (λ w n → mod2 (bits w) (regs σ₂ n)) (sym wv) (sym nv))
          (trans (cong (mod2 (bits (regW v))) (sym (if-F pv)))
                 (trans h (cong₂ (λ w n → mod2 (bits w) (regs σ₁ n)) wr nr)))

  just-inj″ : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj″ refl = refl

  -- A flag bound to its copy: in its variable.
  copy-invar′ : ∀ {σ₁ σ₂} (k : String) (q : Reg) (b : Bind) → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → BindOK k b σ₁ σ₂
              → Σ Reg (λ v → regNamed (bVal b) ≡ HM.Just v × regName v ≡ flagVar k) → InVar σ₁ σ₂ k q
  copy-invar′ {σ₁} {σ₂} k q b kf pq B (v , rn , nv) =
    invar-from σ₁ σ₂ k q v (bReg b) nv (b-key B)
      (trans (reg-ty (subst (λ e → e ∶ regW (bReg b)) (named-reg (bVal b) v rn) (b-ty B))) (b-w B q kf pq))
      (b-w B q kf pq)
      (subst (λ n → pcVirtual pc n ≡ False) (sym nv) (fresh-virtual FK (flagVar k) (k , inj₁ refl)))
      (just-inj″ (trans (cong (ev (hyb σ₁ σ₂)) (sym (named-reg (bVal b) v rn))) (b-val B)))

  from-nop : ∀ (σ₁ σ₂ : St) (k : String) (q : Reg) → InVar σ₁ σ₂ k q ⊎ NoP k → InVar σ₁ σ₂ k q
  from-nop σ₁ σ₂ k q (inj₁ iv) = iv
  from-nop σ₁ σ₂ k q (inj₂ ())

  end-invf′ : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → J2 env [] → ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q
            → (m : HM.Maybe Bind) → lookupNM k env ≡ m → InVar σ₁ σ₂ k q
  end-invf′ {σ₁ = σ₁} {σ₂} K J k q kf pq HM.Nothing  eq = from-nop σ₁ σ₂ k q (r-flag K k q kf pq eq)
  end-invf′ K J k q kf pq (HM.Just b) eq =
    copy-invar′ k q b kf pq (r-look K k b eq) (copy-shape′ k (regNamed (bVal b)) (J k b kf (λ ()) eq))

  -- At the end of a block (after keepAll): every flag in its variable.
  end-invf : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → J2 env [] → InvF σ₁ σ₂
  end-invf {env = env} K J k q kf pq = end-invf′ K J k q kf pq (lookupNM k env) refl

  -- -------------------------------------------------------------------------
  -- endOut: what the copies at the end set, no binding kept reads

  outQ : List String → String HT.× Bind → Bool
  outQ S kv = not (any (λ c → bindMentions c (HT.snd kv)) S)

  unread : ∀ (S : List String) (k : String) (b : Bind) (n : String) → outQ S (HT._,_ k b) ≡ True → Named (regsOf (bVal b)) n → In n S → HP.⊥
  unread S k b n q (r , i , refl) t =
    T≢F (mentions-in r (regsOf (bVal b)) i) (any-mem-F (λ c → bindMentions c b) S (regName r) (not-T q) (in-elem (regName r) S t))

  hyb-fr′ : ∀ (σ₁ σa σb : St) (n : String) → regs σb n ≡ regs σa n → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False
          → regs (hyb σ₁ σb) n ≡ regs (hyb σ₁ σa) n
  hyb-fr′ σ₁ σa σb n e (inj₁ v) = trans (if-T v) (sym (if-T v))
  hyb-fr′ σ₁ σa σb n e (inj₂ v) = trans (if-F v) (trans e (sym (if-F v)))

  out-bind : ∀ {σ₁ σa σb : St} (S : List String) (k : String) (b : Bind) → (∀ n → (In n S → HP.⊥) → regs σb n ≡ regs σa n)
           → SameMem σb σa → outQ S (HT._,_ k b) ≡ True → BindOK k b σ₁ σa → BindOK k b σ₁ σb
  out-bind {σ₁} {σa} {σb} S k b fr mem q B =
    bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B) (b-w B)
      (trans (eval-same F (hyb σ₁ σb) (hyb σ₁ σa) mem (bVal b)
                (λ n t → hyb-fr′ σ₁ σa σb n (fr n (unread S k b n q (regs-in (bVal b) n t))) (bool (pcVirtual pc n))))
             (b-val B)) (b-fit B)

  -- What endOut reads of the copies: the names they set.
  endS : State → State → List String
  endS s0 sE = concatMap setNames (takeI (subI (lengthI (fst sE)) (lengthI (fst s0))) (fst sE))

  endS-sets : ∀ (s0 sE : State) (zs : List Stmt) → fst sE ≡ zs ++ˡ fst s0 → endS s0 sE ≡ setsOf zs
  endS-sets s0 sE zs sh =
    trans (cong (λ l → concatMap setNames (takeI (subI (lengthI l) (lengthI (fst s0))) l)) sh)
          (trans (cong (concatMap setNames) (taken zs (fst s0))) (sets-cm zs))

  endOut-b : ∀ {asg σ₁ σ₂} (s0 sE : State) (g : Grew asg σ₁ σ₂ s0 sE) → Keeps asg (snd s0) σ₁ σ₂ → ∀ k b
           → In (HT._,_ k b) (filterNM (λ v → not (any (λ c → bindMentions c v) (endS s0 sE))) (snd s0)) ⊎ In (HT._,_ k b) (snd sE)
           → BindOK k b σ₁ (after g)
  endOut-b s0 sE g K k b (inj₁ h) =
    out-bind (setsOf (zs g)) k b (g-frame g) (g-mem g)
      (subst (λ S → outQ S (HT._,_ k b) ≡ True) (endS-sets s0 sE (zs g) (shape g))
             (in-filter-pass (outQ (endS s0 sE)) (HT._,_ k b) (snd s0) h))
      (r-bind K k b (in-filter (outQ (endS s0 sE)) (HT._,_ k b) (snd s0) h))
  endOut-b s0 sE g K k b (inj₂ h) = r-bind (kept g) k b h

  endOut-keeps : ∀ {asg σ₁ σ₂} (s0 sE : State) (g : Grew asg σ₁ σ₂ s0 sE) → Keeps asg (snd s0) σ₁ σ₂
               → Keeps asg (endOut s0 sE) σ₁ (after g)
  endOut-keeps s0 sE g K =
    keeps (r-mem (kept g)) (r-ok₁ (kept g)) (r-ok₂ (kept g)) (r-real (kept g)) (r-unas (kept g))
          (λ k b h → endOut-b s0 sE g K k b
                       (in-union (HT._,_ k b) (filterNM (λ v → not (any (λ c → bindMentions c v) (endS s0 sE))) (snd s0)) (snd sE) h))
          (λ k q kf pq n → r-flag (kept g) k q kf pq
                             (union-none k (filterNM (λ v → not (any (λ c → bindMentions c v) (endS s0 sE))) (snd s0)) (snd sE) n))

  -- -------------------------------------------------------------------------
  -- On entry: the seed, and each flag the block reads from its variable

  flagBinds : Block → List (String HT.× Bind)
  flagBinds b = HP.map (λ k → HT._,_ (regName k) (MkBind k (RegE (flagReg k)))) (blockFlags pc b)

  entryEnv : Env → Block → Env
  entryEnv seed0 b = unionNM seed0 (fromListNM (flagBinds b))

  -- Of a flag the block reads, the register model's width (widthsOK).
  FlagsW : Block → Set
  FlagsW b = ∀ r → In r (blockFlags pc b) → Σ Reg (λ q → pcRegAt pc (regName r) ≡ HM.Just q × regW r ≡ regW q)

  flag-bind : ∀ (CO : CallOK) {σ₁ σ₂} → InvF σ₁ σ₂ → ∀ r → keptFlag pc (regName r) ≡ True
            → Σ Reg (λ q → pcRegAt pc (regName r) ≡ HM.Just q × regW r ≡ regW q)
            → BindOK (regName r) (MkBind r (RegE (flagReg r))) σ₁ σ₂
  flag-bind CO {σ₁} {σ₂} I r kf (q , pq , w) =
    bind-ok refl (c-rnf CO (regName r) q pq) (c-rnr CO (regName r) q pq) tReg
      (λ q′ kf′ pq′ → trans w (cong regW (hjust-inj (trans (sym pq) pq′))))
      (cong just (trans (cong (mod2 (bits (regW r))) (if-F (fresh-virtual FK (flagVar (regName r)) (regName r , inj₁ refl))))
                        (subst (λ x → mod2 (bits x) (regs σ₂ (flagVar (regName r))) ≡ mod2 (bits x) (regs σ₁ (regName r)))
                               (sym w) (I (regName r) q kf pq))))
      (fits-same r q (sym (c-reg CO (regName r) q pq)) w (reg-fit FK (regName r) q pq))

  flag-kept : ∀ (b : Block) (r : Reg) → In r (blockFlags pc b) → keptFlag pc (regName r) ≡ True
  flag-kept b r t = in-filterP (λ r′ → keptFlag pc (regName r′)) (concatMap (λ s → concatMap regsOf (stmtExprs s)) (bStmts b)
                      ++ concatMap regsOf (termExprs (bTerm b)) ++ concatMap setRegs (bStmts b)) (in-nubName [] _ t)

  entry-f : ∀ (CO : CallOK) {σ₁ σ₂} (b : Block) → InvF σ₁ σ₂ → FlagsW b → ∀ k bd (r : Reg) → In r (blockFlags pc b)
          → HT._,_ k bd ≡ HT._,_ (regName r) (MkBind r (RegE (flagReg r))) → BindOK k bd σ₁ σ₂
  entry-f CO b I W .(regName r) .(MkBind r (RegE (flagReg r))) r t refl = flag-bind CO I r (flag-kept b r t) (W r t)

  entry-f′ : ∀ (CO : CallOK) {σ₁ σ₂} (b : Block) → InvF σ₁ σ₂ → FlagsW b → ∀ k bd
           → Σ Reg (λ r → In r (blockFlags pc b) × HT._,_ k bd ≡ HT._,_ (regName r) (MkBind r (RegE (flagReg r)))) → BindOK k bd σ₁ σ₂
  entry-f′ CO b I W k bd (r , t , eq) = entry-f CO b I W k bd r t eq

  entry-b : ∀ (CO : CallOK) {asg σ₁ σ₂} (seed0 : Env) (b : Block) → Keeps asg seed0 σ₁ σ₂ → InvF σ₁ σ₂ → FlagsW b → ∀ k bd
          → In (HT._,_ k bd) seed0 ⊎ In (HT._,_ k bd) (fromListNM (flagBinds b)) → BindOK k bd σ₁ σ₂
  entry-b CO seed0 b K I W k bd (inj₁ h) = r-bind K k bd h
  entry-b CO seed0 b K I W k bd (inj₂ h) =
    entry-f′ CO b I W k bd (in-map-inv (λ r → HT._,_ (regName r) (MkBind r (RegE (flagReg r)))) (HT._,_ k bd) (blockFlags pc b)
                              (in-fromList (HT._,_ k bd) (flagBinds b) h))

  entry-keeps : ∀ (CO : CallOK) {asg σ₁ σ₂} (seed0 : Env) (b : Block) → Keeps asg seed0 σ₁ σ₂ → InvF σ₁ σ₂ → FlagsW b
              → Keeps asg (entryEnv seed0 b) σ₁ σ₂
  entry-keeps CO seed0 b K I W =
    keeps (r-mem K) (r-ok₁ K) (r-ok₂ K) (r-real K) (r-unas K)
          (λ k bd h → entry-b CO seed0 b K I W k bd (in-union (HT._,_ k bd) seed0 (fromListNM (flagBinds b)) h))
          (λ k q kf pq n → inj₁ (I k q kf pq))

  -- -------------------------------------------------------------------------
  -- The end of a block, substituted: it goes where it went (a return, with
  -- its values substituted)

  open Graph cfg F RF Wd
  module OG = Graph cfg F RF Wd′
  open PropValues cfg pc F RF FO pm

  data NextR (g : Expr → Expr) : Next → Next → Set where
    nTo  : ∀ {a} → NextR g (goTo a) (goTo a)
    nEnd : NextR g goEnd goEnd
    nRet : ∀ {xs} → NextR g (goRet xs) (goRet (HP.map (λ a → MkArg (argReg a) (g (argVal a))) xs))

  TermIn : Term → Set
  TermIn t = ∀ e → In e (termExprs t) → Typed e

  module GoM {asg : List String} {env : Env} {σ₁ σ₂ : St} (K : Keeps asg env σ₁ σ₂) where

    sf : Expr → Expr
    sf = substE pc (withSplits pc env)

    -- An expression of the end, substituted: its value.
    tval : ∀ (e : Expr) {v} → Typed e → Clean asg (sf e) → evalS σ₁ e ≡ just v → evalS σ₂ (sf e) ≡ just v
    tval e T c h = trans (hyb-same (SP K) (sf e) c) (substV (SP K) e (t-input T) (t-ty T) h)

    go-sim : ∀ (t : Term) {nx} → TermIn t → (∀ e → In e (termExprs (mapTerm sf t)) → Clean asg e) → Go σ₁ t nx
           → Σ Next (λ nx′ → OG.Go σ₂ (mapTerm sf t) nx′ × NextR sf nx nx′)
    go-sim (TRet xs)      T C gRet           = _ , gRet , nRet
    go-sim TEnd           T C gEnd           = goEnd , gEnd , nEnd
    go-sim (TFall n)      T C gFall          = goTo n , gFall , nTo
    go-sim (TGoto g)      T C gGoto          = goTo g , gGoto , nTo
    go-sim (TIf c g n)    T C (gIfT h)       = goTo g , gIfT (tval c (T c in-here) (C (sf c) in-here) h) , nTo
    go-sim (TIf c g n)    T C (gIfF h)       = goTo n , gIfF (tval c (T c in-here) (C (sf c) in-here) h) , nTo
    go-sim (TSwitch e ts) T C (gSw {a = a} h nth) = goTo a , gSw (tval e (T e in-here) (C (sf e) in-here) h) nth , nTo

  -- -------------------------------------------------------------------------
  -- A block

  record BlockOut (asg : List String) (b : Block) (s0 : State) (σ₁′ σ₂ : St) (e : List Event) (nx : Next) : Set where
    constructor block-out
    field
      o-st    : St
      o-ran   : O.Exec σ₂ (bStmts (fst (blockFrom pc b s0))) o-st e
      o-nx    : Next
      o-go    : OG.Go o-st (bTerm (fst (blockFrom pc b s0))) o-nx
      o-rel   : NextR (substE pc (withSplits pc (snd (blockFrom pc b s0)))) nx o-nx
      o-keeps : Keeps asg (snd (blockFrom pc b s0)) σ₁′ o-st
      o-invf  : InvF σ₁′ o-st
  open BlockOut public

  -- The statements, as they run: the copies at the end after the rest.
  out-rev : ∀ (s0 sE : State) (zs₁ zs₂ : List Stmt) → fst s0 ≡ zs₁ ++ˡ [] → fst sE ≡ zs₂ ++ˡ fst s0
          → HP.reverse (fst sE) ≡ reverse zs₁ ++ˡ reverse zs₂
  out-rev s0 sE zs₁ zs₂ h₁ h₂ =
    trans (rev-same (fst sE)) (trans (cong reverse (trans h₂ (cong (zs₂ ++ˡ_) (trans h₁ (++-identityʳ zs₁))))) (reverse-++ zs₂ zs₁))

  -- What the block gives: what the state's statements are, reversed.
  rev-in : ∀ {x : Stmt} (acc xs : List Stmt) → In x xs ⊎ In x acc → In x (Data.List.Base.foldl (λ ys y → y ∷ ys) acc xs)
  rev-in acc []       (inj₁ ())
  rev-in acc []       (inj₂ t)            = t
  rev-in acc (y ∷ xs) (inj₁ in-here)      = rev-in (y ∷ acc) xs (inj₂ in-here)
  rev-in acc (y ∷ xs) (inj₁ (in-there t)) = rev-in (y ∷ acc) xs (inj₁ t)
  rev-in acc (y ∷ xs) (inj₂ t)            = rev-in (y ∷ acc) xs (inj₂ (in-there t))

  out-rr : ∀ {asg : List String} {xs : List Stmt} → OutOK asg (HP.reverse xs) → OutOK asg xs
  out-rr {xs = xs} O s t = O s (subst (In s) (sym (rev-same xs)) (rev-in [] xs (inj₁ t)))

  -- The end of the block, its copies: what it runs, where it goes, what holds.
  block-fin″ : ∀ {asg σ₁′ σ₂ e nx} (b : Block) (s0 : State) (env0 : Env)
             → (S : Sim asg σ₁′ σ₂ e (HT._,_ [] env0) s0)
             → (g : Grew asg σ₁′ (after S) s0 (keepAll pc (fst s0) (snd s0))) → J2 (snd (keepAll pc (fst s0) (snd s0))) []
             → Σ Next (λ nx′ → OG.Go (after g) (mapTerm (substE pc (withSplits pc (endOut s0 (keepAll pc (fst s0) (snd s0))))) (bTerm b)) nx′
                              × NextR (substE pc (withSplits pc (endOut s0 (keepAll pc (fst s0) (snd s0))))) nx nx′)
             → BlockOut asg b s0 σ₁′ σ₂ e nx
  block-fin″ {σ₂ = σ₂} {e = e} b s0 env0 S g J (nx′ , go′ , rel) =
    block-out (after g)
      (subst (λ l → O.Exec σ₂ l (after g) e) (sym (out-rev s0 (keepAll pc (fst s0) (snd s0)) (zs S) (zs g) (shape S) (shape g)))
             (subst (O.Exec σ₂ (reverse (zs S) ++ˡ reverse (zs g)) (after g)) (++-identityʳ e) (exec-++ (ran S) (ran g))))
      nx′ go′ rel
      (endOut-keeps s0 (keepAll pc (fst s0) (snd s0)) g (kept S))
      (end-invf (kept g) J)

  block-fin : ∀ {asg σ₁′ σ₂ e nx} (b : Block) (s0 : State) (env0 : Env)
            → (S : Sim asg σ₁′ σ₂ e (HT._,_ [] env0) s0)
            → Σ (Grew asg σ₁′ (after S) s0 (keepAll pc (fst s0) (snd s0))) (λ _ → J2 (snd (keepAll pc (fst s0) (snd s0))) [])
            → TermIn (bTerm b)
            → (∀ x → In x (termExprs (mapTerm (substE pc (withSplits pc (endOut s0 (keepAll pc (fst s0) (snd s0))))) (bTerm b))) → Clean asg x)
            → Go σ₁′ (bTerm b) nx → BlockOut asg b s0 σ₁′ σ₂ e nx
  block-fin b s0 env0 S (g , J) T C gx =
    block-fin″ b s0 env0 S g J (GoM.go-sim (endOut-keeps s0 (keepAll pc (fst s0) (snd s0)) g (kept S)) (bTerm b) T C gx)

  -- The theorem of a block: from the seed's bindings and every flag in its
  -- variable on entry, the block propagated runs as the block did.
  block-sim : ∀ (CO : CallOK) {asg σ₁ σ₁′ σ₂ e nx} (seed0 : Env) (b : Block)
            → Keeps asg seed0 σ₁ σ₂ → InvF σ₁ σ₂ → FlagsW b
            → (∀ s → In s (bStmts b) → StmtIn asg s) → TermIn (bTerm b)
            → OutOK asg (bStmts (fst (propagateBlock pc seed0 b)))
            → (∀ x → In x (termExprs (bTerm (fst (propagateBlock pc seed0 b)))) → Clean asg x)
            → Exec σ₁ (bStmts b) σ₁′ e → Go σ₁′ (bTerm b) nx
            → BlockOut asg b (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b)) σ₁′ σ₂ e nx
  block-sim CO {asg} seed0 b K I W SI T O C x gx =
    block-fin b (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b)) (entryEnv seed0 b)
      (steps-sim CO (HT._,_ [] (entryEnv seed0 b)) (bStmts b) (entry-keeps CO seed0 b K I W) SI x
         (out-suf {asg} (keepAll-suf (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))) (out-rr {asg} O)))
      (keepAll-j2 (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))
         (kept (steps-sim CO (HT._,_ [] (entryEnv seed0 b)) (bStmts b) (entry-keeps CO seed0 b K I W) SI x
                  (out-suf {asg} (keepAll-suf (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))) (out-rr {asg} O))))
         (out-rr {asg} O))
      T C gx

  -- Cut after the statements: the block propagated runs its statements as
  -- the block did, with the same calls.
  stop-fin : ∀ {asg σ₁′ σ₂ e} (b : Block) (s0 : State) (env0 : Env)
           → (S : Sim asg σ₁′ σ₂ e (HT._,_ [] env0) s0)
           → Σ (Grew asg σ₁′ (after S) s0 (keepAll pc (fst s0) (snd s0))) (λ _ → J2 (snd (keepAll pc (fst s0) (snd s0))) [])
           → Σ St (λ st′ → O.Exec σ₂ (bStmts (fst (blockFrom pc b s0))) st′ e)
  stop-fin {σ₂ = σ₂} {e = e} b s0 env0 S (g , J) =
    after g ,
      subst (λ l → O.Exec σ₂ l (after g) e) (sym (out-rev s0 (keepAll pc (fst s0) (snd s0)) (zs S) (zs g) (shape S) (shape g)))
            (subst (O.Exec σ₂ (reverse (zs S) ++ˡ reverse (zs g)) (after g)) (++-identityʳ e) (exec-++ (ran S) (ran g)))

  block-stop : ∀ (CO : CallOK) {asg σ₁ σ₁′ σ₂ e} (seed0 : Env) (b : Block)
             → Keeps asg seed0 σ₁ σ₂ → InvF σ₁ σ₂ → FlagsW b
             → (∀ s → In s (bStmts b) → StmtIn asg s)
             → OutOK asg (bStmts (fst (propagateBlock pc seed0 b)))
             → Exec σ₁ (bStmts b) σ₁′ e
             → Σ St (λ st′ → O.Exec σ₂ (bStmts (fst (propagateBlock pc seed0 b))) st′ e)
  block-stop CO {asg} seed0 b K I W SI O x =
    stop-fin b (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b)) (entryEnv seed0 b)
      (steps-sim CO (HT._,_ [] (entryEnv seed0 b)) (bStmts b) (entry-keeps CO seed0 b K I W) SI x
         (out-suf {asg} (keepAll-suf (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))) (out-rr {asg} O)))
      (keepAll-j2 (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))
         (kept (steps-sim CO (HT._,_ [] (entryEnv seed0 b)) (bStmts b) (entry-keeps CO seed0 b K I W) SI x
                  (out-suf {asg} (keepAll-suf (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))) (out-rr {asg} O))))
         (out-rr {asg} O))

  -- Cut inside a call of the statements: the block propagated is cut alike.
  open RunL cfg F RF using (cut-++ʳ)

  cut-out : ∀ {σ₂ e} (b : Block) (s0 : State) → Suf (fst s0) (fst (keepAll pc (fst s0) (snd s0)))
          → Σ (List Stmt) (λ zz → (fst s0 ≡ zz ++ˡ []) × O.ExecCut σ₂ (reverse zz) e)
          → O.ExecCut σ₂ (bStmts (fst (blockFrom pc b s0))) e
  cut-out {σ₂} {e} b s0 (zk , ek) (zz , ez , q) =
    subst (λ l → O.ExecCut σ₂ l e)
          (sym (trans (rev-same (fst (keepAll pc (fst s0) (snd s0)))) (trans (cong reverse ek) (reverse-++ zk (fst s0)))))
          (cut-++ʳ (subst (λ l → O.ExecCut σ₂ (reverse l) e) (sym (trans ez (++-identityʳ zz))) q))

  block-cut : ∀ (CO : CallOK) {asg σ₁ σ₂ e} (seed0 : Env) (b : Block)
            → Keeps asg seed0 σ₁ σ₂ → InvF σ₁ σ₂ → FlagsW b
            → (∀ s → In s (bStmts b) → StmtIn asg s)
            → OutOK asg (bStmts (fst (propagateBlock pc seed0 b)))
            → ExecCut σ₁ (bStmts b) e
            → O.ExecCut σ₂ (bStmts (fst (propagateBlock pc seed0 b))) e
  block-cut CO {asg} seed0 b K I W SI O x =
    cut-out b (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))
      (keepAll-suf (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b)))
      (steps-cut CO (HT._,_ [] (entryEnv seed0 b)) (bStmts b) (entry-keeps CO seed0 b K I W) SI x
         (out-suf {asg} (keepAll-suf (foldl (step pc) (HT._,_ [] (entryEnv seed0 b)) (bStmts b))) (out-rr {asg} O)))
