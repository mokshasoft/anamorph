-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Fold, which agda2hs compiles.)
--
-- A fold, statement by statement. From the write
-- r = e on, the run without it is in a state that agrees with the run with
-- it but on the registers overlapping r (Off); until the use, e has in it
-- what r holds in the other (Mid). The use folded does what the use did;
-- after it, a write that decides every register overlapping r, or a call
-- that changes them all, makes the states agree again (Same).
module Anamorph.Flow.Fold.Steps where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
import Haskell.Prim.Maybe as HM

open import Data.List.Base using (map; foldr) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst; subst₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.IR.Range using (range; bind-just)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (anyLive; callExtra; paramsRd)
open import Anamorph.Flow.Target using (lcCallRd; lcClobbers; lcOverlaps; lcParts; lcSigs; lcSplit; LiveCfg)
open import Anamorph.Flow.Sem.Params using (params-same-on)
open import Anamorph.Flow.Live.Agree using (Agree; agree)
open import Anamorph.Flow.Live.Sets using (Killed; killedBy)
open import Anamorph.Flow.Live.Parts using (FloatsOK; all-∈)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (callGv-same; storeAt-same)
open import Anamorph.Flow.Sem.Eval using (SameOn)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Prop using (hasMem; regsOf; mapStmtE; lengthI)
open import Anamorph.Flow.Prop.Subst using (_∈R_; here; there; ∈R-++ˡ; ∈R-++ʳ)
open import Anamorph.Flow.Prop.Block using (all-∈R)
open import Anamorph.Flow.Fold
open import Anamorph.Flow.Fold.Sub using (module Sub)
open import Anamorph.Flow.Fold.NoMem using (module NoMem)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)

-- ---------------------------------------------------------------------------
-- Lists of names

mutual
  any-F-∈ : ∀ (f : String → Bool) (xs : List String) n → any f xs ≡ False → n ∈N xs → f n ≡ False
  any-F-∈ f (x ∷ xs) n h t = any-step f x xs n (∈-∷ n x xs t) (||-F h)

  any-step : ∀ (f : String → Bool) x xs n → n ≡ x ⊎ n ∈N xs → (f x ≡ False) HT.× (any f xs ≡ False) → f n ≡ False
  any-step f x xs n (inj₁ e) h2 = trans (cong f e) (HT.fst h2)
  any-step f x xs n (inj₂ i) h2 = any-F-∈ f xs n (HT.snd h2) i

there-or : ∀ {x : Reg} {xs ys : List Reg} {q : Reg} → q ∈R xs ⊎ q ∈R ys → q ∈R (x ∷ xs) ⊎ q ∈R ys
there-or (inj₁ a) = inj₁ (there a)
there-or (inj₂ b) = inj₂ b

∈R-split : ∀ (xs : List Reg) {ys : List Reg} {q : Reg} → q ∈R (xs ++ ys) → q ∈R xs ⊎ q ∈R ys
∈R-split []       t         = inj₂ t
∈R-split (x ∷ xs) here      = inj₁ here
∈R-split (x ∷ xs) (there t) = there-or (∈R-split xs t)

-- A register of an expression: one of its names.
mutual
  reg-name : ∀ (q : Reg) (x : Expr) → q ∈R regsOf x → regName q ∈N namesE x
  reg-name q (RegE p)      here = ∈-here (regName q) []
  reg-name q (RegE p)      (there ())
  reg-name q (MemE w a)    t = reg-name q a t
  reg-name q (Bin o a b)   t = two q a b (∈R-split (regsOf a) t)
  reg-name q (Shift o a b) t = two q a b (∈R-split (regsOf a) t)
  reg-name q (Rel o a b)   t = two q a b (∈R-split (regsOf a) t)
  reg-name q (Logic o a b) t = two q a b (∈R-split (regsOf a) t)
  reg-name q (Not a)       t = reg-name q a t
  reg-name q (Un o a)      t = reg-name q a t
  reg-name q (ZExt w a)    t = reg-name q a t
  reg-name q (SExt w a)    t = reg-name q a t
  reg-name q (Trunc w a)   t = reg-name q a t
  reg-name q (Sel c a b)   t = three q c a b (∈R-split (regsOf c) t)
  reg-name q (Const _ _)   ()
  reg-name q (Unk _ _)     ()

  two : ∀ q a b → q ∈R regsOf a ⊎ q ∈R regsOf b → regName q ∈N (namesE a ++ namesE b)
  two q a b (inj₁ t) = ∈-unionˡ (regName q) (namesE a) (namesE b) (reg-name q a t)
  two q a b (inj₂ t) = ∈-unionʳ (regName q) (namesE a) (namesE b) (reg-name q b t)

  three : ∀ q c a b → q ∈R regsOf c ⊎ q ∈R (regsOf a ++ regsOf b) → regName q ∈N (namesE c ++ namesE a ++ namesE b)
  three q c a b (inj₁ t) = ∈-unionˡ (regName q) (namesE c) (namesE a ++ namesE b) (reg-name q c t)
  three q c a b (inj₂ t) = ∈-unionʳ (regName q) (namesE c) (namesE a ++ namesE b) (two q a b (∈R-split (regsOf a) t))

and3 : ∀ a b c → (a && b && c) ≡ True → (a ≡ True) × ((b ≡ True) × (c ≡ True))
and3 True  True  True  _ = refl , refl , refl
and3 True  True  False ()
and3 True  False _     ()
and3 False _     _     ()

and4 : ∀ a b c d → (a && b && c && d) ≡ True → d ≡ True
and4 True  True  True  d h = h
and4 True  True  False _ ()
and4 True  False _     _ ()
and4 False _     _     _ ()

mutual
  any-T-∈ : ∀ (f : String → Bool) (xs : List String) → any f xs ≡ True → Σ String (λ x → (x ∈N xs) × (f x ≡ True))
  any-T-∈ f []       ()
  any-T-∈ f (x ∷ xs) h = any-or f x xs (||-T h)

  any-or : ∀ (f : String → Bool) (x : String) (xs : List String) → f x ≡ True ⊎ any f xs ≡ True → Σ String (λ y → (y ∈N (x ∷ xs)) × (f y ≡ True))
  any-or f x xs (inj₁ a) = x , ∈-here x xs , a
  any-or f x xs (inj₂ b) = any-there f x xs (any-T-∈ f xs b)

  any-there : ∀ (f : String → Bool) (x : String) (xs : List String) → Σ String (λ y → (y ∈N xs) × (f y ≡ True)) → Σ String (λ y → (y ∈N (x ∷ xs)) × (f y ≡ True))
  any-there f x xs (y , t , fy) = y , ∈-there y x xs t , fy

-- Of the ifs the checks are made of.
ifF : ∀ (b y : Bool) → (if b then False else y) ≡ True → (b ≡ False) × (y ≡ True)
ifF True  y ()
ifF False y h = refl , h

ifT : ∀ (b y : Bool) → (if b then True else y) ≡ True → (b ≡ True) ⊎ ((b ≡ False) × (y ≡ True))
ifT True  y h = inj₁ refl
ifT False y h = inj₂ (refl , h)

orF : ∀ (a b : Bool) → (a || b) ≡ False → (a ≡ False) × (b ≡ False)
orF False False h = refl , refl
orF False True  ()
orF True  _     ()

-- Not one of the names overlapping rn.
not-ov : ∀ (fc : FoldCfg) rn ns n → hitsOv fc rn ns ≡ False → n ∈N ns → n ∈N ovs fc rn → ⊥
not-ov fc rn ns n h t o = T≢F o (any-F-∈ (λ m → elem m (ovs fc rn)) ns n h t)

-- ---------------------------------------------------------------------------
-- The states

module FoldSteps (fc : FoldCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile (fcLive fc)) (Wd Wd′ : World) (FO : FloatsOK (fcLive fc) F) where
  private
    cfg : LiveCfg
    cfg = fcLive fc
  open RegFile RF
  open Run cfg F RF Wd
  module O = Run cfg F RF Wd′
  open Steps cfg F RF Wd Wd′ using (evalS-same; evalAll-same; resRegs; in-resRegs)
  open Sub fc F FO using (sub-v; sub-w)

  -- What calls are assumed to do: keep the registers' file, depend on the
  -- slots of their stack arguments (by the target) and on memory, not on
  -- the registers their arguments were computed from (passed by value);
  -- what they do not change all of they change from it alone. And the same
  -- from states that agree on everything.
  -- What a call by the convention, done from σ₁ in the input's world, gives
  -- done from σ₂ in the output's.
  record StdGives (ks : List Reg) (σ₁ σ₂ σ₁′ σ₂′ : St) : Set where
    constructor std-gives
    field
      sg-mem : SameMem σ₁′ σ₂′
      sg-reg : ∀ n → Killed cfg n (lcClobbers cfg (Std ks)) ⊎ regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
  open StdGives public

  -- (As said above, of the input's world and the output's: done in the one
  -- from a state, a call is done in the other from one that agrees as
  -- said, and a cut inside it is too.)
  record FoldWorld : Set where
    field
      fw-ok₁ : ∀ {tv gs avs c σ σ′ e} → done Wd tv gs avs c σ σ′ e → Ok (regs σ) → Ok (regs σ′)
      fw-ok₂ : ∀ {tv gs avs c σ σ′ e} → done Wd′ tv gs avs c σ σ′ e → Ok (regs σ) → Ok (regs σ′)
      fw-std : ∀ {t ks tv gs avs σ₁ σ₂ σ₁′ e} → evalS σ₂ t ≡ just tv → SameOn (lcCallRd cfg t) σ₁ σ₂ → SameMem σ₁ σ₂ → Ok (regs σ₂)
             → done Wd tv gs avs (Std ks) σ₁ σ₁′ e → Σ St (λ σ₂′ → done Wd′ tv gs avs (Std ks) σ₂ σ₂′ e × StdGives ks σ₁ σ₂ σ₁′ σ₂′)
      fw-std-cut : ∀ {t ks tv gs avs σ₁ σ₂ e} → evalS σ₂ t ≡ just tv → SameOn (lcCallRd cfg t) σ₁ σ₂ → SameMem σ₁ σ₂ → Ok (regs σ₂)
                 → cut Wd tv gs avs (Std ks) σ₁ e → cut Wd′ tv gs avs (Std ks) σ₂ e
      fw-ext : ∀ {tv gs avs c σ₁ σ₂ σ₁′ e} → (∀ n → regs σ₁ n ≡ regs σ₂ n) → SameMem σ₁ σ₂ → Ok (regs σ₂)
             → done Wd tv gs avs c σ₁ σ₁′ e
             → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ₂ σ₂′ e × ((∀ n → regs σ₁′ n ≡ regs σ₂′ n) × SameMem σ₁′ σ₂′))
      fw-ext-cut : ∀ {tv gs avs c σ₁ σ₂ e} → (∀ n → regs σ₁ n ≡ regs σ₂ n) → SameMem σ₁ σ₂ → Ok (regs σ₂)
                 → cut Wd tv gs avs c σ₁ e → cut Wd′ tv gs avs c σ₂ e
  open FoldWorld public

  -- Agree but on the registers overlapping rn.
  record Off (rn : String) (σ τ : St) : Set where
    constructor off
    field
      o-regs : ∀ n → (n ∈N ovs fc rn → ⊥) → regs σ n ≡ regs τ n
      o-mem  : SameMem σ τ
      o-ok₁  : Ok (regs σ)
      o-ok₂  : Ok (regs τ)
  open Off public

  record Same (σ τ : St) : Set where
    constructor same
    field
      s-regs : ∀ n → regs σ n ≡ regs τ n
      s-mem  : SameMem σ τ
      s-ok₁  : Ok (regs σ)
      s-ok₂  : Ok (regs τ)
  open Same public

  same-off : ∀ {rn σ τ} → Same σ τ → Off rn σ τ
  same-off (same sr sm o₁ o₂) = off (λ n _ → sr n) sm o₁ o₂

  same-refl : ∀ {σ} → Ok (regs σ) → Same σ σ
  same-refl o = same (λ _ → refl) (λ _ → refl) o o

  same-trans : ∀ {σ₁ σ₂ σ₃} → Same σ₁ σ₂ → Same σ₂ σ₃ → Same σ₁ σ₃
  same-trans (same r₁ m₁ o₁ _) (same r₂ m₂ _ o₂) = same (λ n → trans (r₁ n) (r₂ n)) (λ a → trans (m₁ a) (m₂ a)) o₁ o₂

  -- Off, after both write the same value.
  off-write : ∀ {rn σ τ} w y → Off rn σ τ → Off rn (setReg w y σ) (setReg w y τ)
  off-write {σ = σ} {τ} w y (off orr om o₁ o₂) =
    off (λ n no → local w y (regs σ) (regs τ) n (orr n no)) om (write-ok w y (regs σ) o₁) (write-ok w y (regs τ) o₂)

  -- Of a call's results set: Same after, and Off, its results' registers
  -- ones it changes.
  same-after : ∀ {σ τ} rs → Same σ τ → Same (afterCall rs σ) (afterCall rs τ)
  same-after {σ} {τ} rs (same sr sm o₁ o₂) =
    same (λ n → put-same (λ _ → ⊤) σ τ rs σ τ (λ r _ → sr (regName (resReg r))) (λ m _ → sr m) n tt)
         (λ a → trans (cong (λ b → b a) (put-bytes σ rs σ)) (trans (sm a) (sym (cong (λ b → b a) (put-bytes τ rs τ)))))
         (put-ok σ rs σ o₁) (put-ok τ rs τ o₂)

  -- Each call's results: registers its convention changes.
  ResK : List Stmt → Set
  ResK ss = ∀ g ks args was → In (Call g (Std ks) args was) ss → ∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))

  rk-tail : ∀ {s ss} → ResK (s ∷ ss) → ResK ss
  rk-tail rk g ks args was i = rk g ks args was (in-there i)

  rk-call : ∀ {g ks args was ss} → ResK (Call g (Std ks) args was ∷ ss) → ∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))
  rk-call {g} {ks} {args} {was} rk = rk g ks args was in-here

  same-write : ∀ {σ τ} w y → Same σ τ → Same (setReg w y σ) (setReg w y τ)
  same-write {σ} {τ} w y (same sr sm o₁ o₂) =
    same (λ n → local w y (regs σ) (regs τ) n (sr n)) sm (write-ok w y (regs σ) o₁) (write-ok w y (regs τ) o₂)

  -- -------------------------------------------------------------------------
  -- From states that agree on everything: the same

  same-ev : ∀ {σ τ} → Same σ τ → ∀ e → evalS σ e ≡ evalS τ e
  same-ev S e = evalS-same e (λ n _ → s-regs S n) (s-mem S)

  same-evs : ∀ {σ τ} → Same σ τ → ∀ es → evalAll σ es ≡ evalAll τ es
  same-evs S es = evalAll-same es (λ n _ → s-regs S n) (s-mem S)

  stored-same : ∀ {σ τ} → Same σ τ → ∀ w x v
              → Same (st (regs σ) (storeAt cp w x v (bytes σ))) (st (regs τ) (storeAt cp w x v (bytes τ)))
  stored-same {σ} {τ} (same sr sm o₁ o₂) w x v = same sr (λ a → storeAt-same cp (bytes σ) (bytes τ) sm w x v a) o₁ o₂

  ext-fin : FoldWorld → ∀ {σ τ σ′ t c args rs tv avs ev} → Same σ τ → (∀ x → In x rs → Fits (resVar x))
          → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev
          → O.evalS τ t ≡ just tv → O.evalAll τ (HP.map argVal args) ≡ just avs
          → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c τ τ′ ev × ((∀ n → regs σ′ n ≡ regs τ′ n) × SameMem σ′ τ′))
          → Σ St (λ τ′ → O.Exec1 τ (Call t c args rs) τ′ ev × Same (afterCall rs σ′) τ′)
  ext-fin W {σ} {τ} {c = c} {args} {rs} {tv} {avs} {ev} S fr d ht hs (τ′ , d₂ , (rr , rm)) =
    afterCall rs τ′ , xCall ht hs (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs c τ τ′ ev) (callGv-same cfg (regs σ) (regs τ) tv args avs (s-regs S)) d₂) fr ,
    same-after rs (same rr rm (fw-ok₁ W d (s-ok₁ S)) (fw-ok₂ W d₂ (s-ok₂ S)))

  exec1-same : FoldWorld → ∀ {σ τ s σ′ ev} → Same σ τ → Exec1 σ s σ′ ev → Σ St (λ τ′ → O.Exec1 τ s τ′ ev × Same σ′ τ′)
  exec1-same W S (xAssign {r = r} {e} {v} h f) = setReg r v _ , xAssign (trans (sym (same-ev S e)) h) f , same-write r v S
  exec1-same W S (xStore {a = a} {e} {x} {v} ha he) =
    _ , xStore (trans (sym (same-ev S a)) ha) (trans (sym (same-ev S e)) he) , stored-same S (bits (widthOf e)) x v
  exec1-same W {σ} {τ} S (xCall {t = t} {c} {args} {tv = tv} {avs} ht hs d fr) =
    ext-fin W S fr d (trans (sym (same-ev S t)) ht) (trans (sym (same-evs S (HP.map argVal args))) hs) (fw-ext W (s-regs S) (s-mem S) (s-ok₂ S) d)
  exec1-same W S xComment   = _ , xComment , S
  exec1-same W S xIntrinsic = _ , xIntrinsic , S

  mutual
    exec-same : FoldWorld → ∀ {σ τ ss σ′ ev} → Same σ τ → Exec σ ss σ′ ev → Σ St (λ τ′ → O.Exec τ ss τ′ ev × Same σ′ τ′)
    exec-same W S xNil = _ , xNil , S
    exec-same W S (xCons x xs) = cons-same W (exec1-same W S x) xs

    cons-same : FoldWorld → ∀ {τ s ss σ′ σ″ e e′} → Σ St (λ τ′ → O.Exec1 τ s τ′ e × Same σ′ τ′) → Exec σ′ ss σ″ e′
              → Σ St (λ τ″ → O.Exec τ (s ∷ ss) τ″ (e ++ˡ e′) × Same σ″ τ″)
    cons-same W (τ′ , x , S) xs = cons-same2 x (exec-same W S xs)

    cons-same2 : ∀ {τ τ′ s ss σ″ e e′} → O.Exec1 τ s τ′ e → Σ St (λ τ″ → O.Exec τ′ ss τ″ e′ × Same σ″ τ″)
               → Σ St (λ τ″ → O.Exec τ (s ∷ ss) τ″ (e ++ˡ e′) × Same σ″ τ″)
    cons-same2 x (τ″ , xs′ , S′) = τ″ , xCons x xs′ , S′

  -- A run cut inside a call, from states that agree on everything: cut alike.
  cut1-same : FoldWorld → ∀ {σ τ s ev} → Same σ τ → Cut1 σ s ev → O.Cut1 τ s ev
  cut1-same W {σ} {τ} S (xCallCut {t = t} {c = cv} {args = args} {tv = tv} {avs = avs} {ev = ev} ht hs c) =
    xCallCut (trans (sym (same-ev S t)) ht) (trans (sym (same-evs S (HP.map argVal args))) hs)
      (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs cv τ ev) (callGv-same cfg (regs σ) (regs τ) tv args avs (s-regs S))
             (fw-ext-cut W (s-regs S) (s-mem S) (s-ok₂ S) c))

  mutual
    cut-same : FoldWorld → ∀ {σ τ ss ev} → Same σ τ → ExecCut σ ss ev → O.ExecCut τ ss ev
    cut-same W S (cHere c)     = cHere (cut1-same W S c)
    cut-same W S (cThere x xs) = cut-same2 W (exec1-same W S x) xs

    cut-same2 : FoldWorld → ∀ {τ s ss σ′ e e′} → Σ St (λ τ′ → O.Exec1 τ s τ′ e × Same σ′ τ′) → ExecCut σ′ ss e′
              → O.ExecCut τ (s ∷ ss) (e ++ˡ e′)
    cut-same2 W (τ′ , x′ , S′) xs = cThere x′ (cut-same W S′ xs)

  -- -------------------------------------------------------------------------
  -- From the write to the use

  record Mid (r : Reg) (e : Expr) (v : ℕ) (σ τ : St) : Set where
    constructor mid
    field
      m-off : Off (regName r) σ τ
      m-e   : evalS τ e ≡ just v
      m-r   : mod2 (bits (regW r)) (regs σ (regName r)) ≡ v
  open Mid public

  -- The write left out.
  drop-mid : ∀ {σ} r e v → e ∶ regW r → evalS σ e ≡ just v → Fits r → Ok (regs σ) → Mid r e v (setReg r v σ) σ
  drop-mid {σ} r e v te h f o =
    mid (off (λ n no → frame r v (regs σ) n (¬∈→∉ n (lcOverlaps cfg (regName r)) no)) (λ _ → refl) (write-ok r v (regs σ) o) o)
        h
        (write-read r v (regs σ) o f (range (mach F σ) te h))

  -- What a statement reads, where it reads nothing overlapping rn.
  reads-ag : ∀ {rn σ τ} s → readsR fc rn s ≡ False → Off rn σ τ → SameOn (stmtNames s) σ τ
  reads-ag {rn} s h O n t = o-regs O n (not-ov fc rn (stmtNames s) n h t)

  one-ag : ∀ {σ τ} (w : Reg) (x : Expr) → SameOn (stmtNames (Assign w x)) σ τ → SameOn (namesE x) σ τ
  one-ag w x ag n t = ag n (∈-unionˡ n (namesE x) [] t)

  -- okMid of a write: neither r nor what e reads is written.
  mid-no : ∀ (r : Reg) (e : Expr) (w : Reg) (x : Expr) → okMid fc r e (Assign w x) ≡ True
         → ∀ n → n ∈N (regName r ∷ namesE e) → n ∉N lcOverlaps cfg (regName w)
  mid-no r e w x h n t = any-F-∈ (λ m → elem m (ovs fc (regName w))) (regName r ∷ namesE e) n (not-T (HT.fst (&&-T h))) t

  mid-step : ∀ {r e v σ τ s σ′ ev} → okMid fc r e s ≡ True → readsR fc (regName r) s ≡ False
           → Mid r e v σ τ → Exec1 σ s σ′ ev → Σ St (λ τ′ → O.Exec1 τ s τ′ ev × Mid r e v σ′ τ′)
  mid-step {r} {e} {v} {σ} {τ} {Assign w x} ok rd M (xAssign {v = y} h f) =
    setReg w y τ ,
    xAssign (trans (sym (evalS-same {σ} {τ} x (one-ag {σ} {τ} w x (reads-ag (Assign w x) rd (m-off M))) (o-mem (m-off M)))) h) f ,
    mid (off-write w y (m-off M))
        (trans (evalS-same {setReg w y τ} {τ} e (λ n t → frame w y (regs τ) n (mid-no r e w x ok n (∈-there n (regName r) (namesE e) t))) (λ _ → refl)) (m-e M))
        (trans (cong (mod2 (bits (regW r))) (frame w y (regs σ) (regName r) (mid-no r e w x ok (regName r) (∈-here (regName r) (namesE e))))) (m-r M))
  mid-step {r} {e} {v} {σ} {τ} {Store a x} ok rd M (xStore {x = xa} {v = y} ha hx) =
    st (regs τ) (storeAt cp (bits (widthOf x)) xa y (bytes τ)) ,
    xStore (trans (sym (evalS-same {σ} {τ} a (λ n t → reads-ag (Store a x) rd (m-off M) n (∈-unionˡ n (namesE a) _ t)) (o-mem (m-off M)))) ha)
           (trans (sym (evalS-same {σ} {τ} x (λ n t → reads-ag (Store a x) rd (m-off M) n (∈-unionʳ n (namesE a) _ (∈-unionˡ n (namesE x) [] t))) (o-mem (m-off M)))) hx) ,
    mid (off (o-regs (m-off M)) (λ b → storeAt-same cp (bytes σ) (bytes τ) (o-mem (m-off M)) (bits (widthOf x)) xa y b) (o-ok₁ (m-off M)) (o-ok₂ (m-off M)))
        (trans (NoMem.nomem F (regs τ) (storeAt cp (bits (widthOf x)) xa y (bytes τ)) (bytes τ) e (not-T ok)) (m-e M))
        (m-r M)
  mid-step {s = Comment c} ok rd M xComment = _ , xComment , M

  -- -------------------------------------------------------------------------
  -- A write that decides every register overlapping rn

  part-or : ∀ {rn σ τ} w y p → Off rn σ τ → elem p (lcParts cfg (regName w)) ≡ True ⊎ not (elem p (ovs fc rn)) ≡ True
          → write w y (regs σ) p ≡ write w y (regs τ) p
  part-or {σ = σ} {τ} w y p O (inj₁ c) = covers w y (regs σ) (regs τ) p c
  part-or {σ = σ} {τ} w y p O (inj₂ n) = local w y (regs σ) (regs τ) p (o-regs O p (λ t → T≢F t (not-T n)))

  split-same : ∀ {rn σ τ} w y n → Off rn σ τ → splitBack fc rn w n ≡ True → ∀ l → lcSplit cfg n ≡ l
             → write w y (regs σ) n ≡ write w y (regs τ) n
  split-same w y n O sb [] eq = magic (T≢F (subst (λ l → not (null l) ≡ True) eq (HT.fst (&&-T sb))) refl)
  split-same {rn} {σ} {τ} w y n O sb (h ∷ hs) eq =
    halves (write w y (regs σ)) (write w y (regs τ)) n h hs (write-ok w y (regs σ) (o-ok₁ O)) (write-ok w y (regs τ) (o-ok₂ O)) eq
      (λ p pt → part-or w y p O (||-T (all-∈ (λ q → elem q (lcParts cfg (regName w)) || not (elem q (ovs fc rn))) (lcSplit cfg n) p
                                         (HT.snd (&&-T sb)) (subst (λ l → p ∈N l) (sym eq) pt))))

  full-or′ : ∀ {rn σ τ} w y n → Off rn σ τ → elem n (lcParts cfg (regName w)) ≡ True ⊎ splitBack fc rn w n ≡ True
           → write w y (regs σ) n ≡ write w y (regs τ) n
  full-or′ {σ = σ} {τ} w y n O (inj₁ c) = covers w y (regs σ) (regs τ) n c
  full-or′ w y n O (inj₂ sb) = split-same w y n O sb _ refl

  full-or : ∀ {rn σ τ} w y n → Off rn σ τ → (elem n (lcParts cfg (regName w)) || splitBack fc rn w n) ≡ True
          → write w y (regs σ) n ≡ write w y (regs τ) n
  full-or {σ = σ} {τ} w y n O h = full-or′ w y n O (||-T h)

  full-at : ∀ {rn σ τ} w y n → fullW fc rn w ≡ True → Off rn σ τ → memberN n (ovs fc rn) ≡ True ⊎ memberN n (ovs fc rn) ≡ False
          → write w y (regs σ) n ≡ write w y (regs τ) n
  full-at {rn} w y n h O (inj₁ t) =
    full-or w y n O (all-∈ (λ m → elem m (lcParts cfg (regName w)) || splitBack fc rn w m) (ovs fc rn) n (HT.snd (&&-T h)) t)
  full-at {σ = σ} {τ} w y n h O (inj₂ f) = local w y (regs σ) (regs τ) n (o-regs O n (λ t → T≢F t f))

  full-same : ∀ {rn σ τ} w y → fullW fc rn w ≡ True → Off rn σ τ → Same (setReg w y σ) (setReg w y τ)
  full-same {rn} {σ} {τ} w y h O =
    same (λ n → full-at w y n h O (bool (memberN n (ovs fc rn)))) (o-mem O)
         (write-ok w y (regs σ) (o-ok₁ O)) (write-ok w y (regs τ) (o-ok₂ O))

  -- -------------------------------------------------------------------------
  -- The use

  TypedX : Expr → Set
  TypedX x = Σ W (λ w → x ∶ w)

  TypedS : Stmt → Set
  TypedS u = ∀ x → In x (stmtExprs u) → TypedX x

  in-regs : ∀ x xs q → In x xs → q ∈R regsOf x → q ∈R concatMap regsOf xs
  in-regs x (x ∷ xs) q in-here t = ∈R-++ˡ t
  in-regs x (y ∷ xs) q (in-there i) t = ∈R-++ʳ (regsOf y) (in-regs x xs q i t)

  in-names : ∀ x xs n → In x xs → n ∈N namesE x → n ∈N concatMap namesE xs
  in-names x (x ∷ xs) n in-here t = ∈-unionˡ n (namesE x) (concatMap namesE xs) t
  in-names x (y ∷ xs) n (in-there i) t = ∈-unionʳ n (namesE y) (concatMap namesE xs) (in-names x xs n i t)

  in-map : ∀ {A B : Set} (f : A → B) (a : A) (xs : List A) → In a xs → In (f a) (HP.map f xs)
  in-map f a (a ∷ xs) in-here = in-here
  in-map f a (y ∷ xs) (in-there i) = in-there (in-map f a xs i)

  wk-or : ∀ (r q : Reg) → regName q ≡ regName r → not (regName q == regName r) ≡ True ⊎ eqW (regW q) (regW r) ≡ True → regW q ≡ regW r
  wk-or r q n (inj₁ a) = magic (T≢F (subst (λ z → (z == regName r) ≡ True) (sym n) (eqS-refl (regName r))) (not-T a))
  wk-or r q n (inj₂ b) = eqW-sound (regW q) (regW r) b

  -- Every read of r's name, at r's width.
  wk-gen : ∀ (r : Reg) (x : Expr) (xs : List Expr) → widthsAt r xs ≡ True → In x xs
         → ∀ q → q ∈R regsOf x → regName q ≡ regName r → regW q ≡ regW r
  wk-gen r x xs h i q t n =
    wk-or r q n (||-T (all-∈R (λ q′ → not (regName q′ == regName r) || eqW (regW q′) (regW r)) (concatMap regsOf xs) q h (in-regs x xs q i t)))

  -- Every other read, the same in both.
  ag-or : ∀ (rn n : String) → (n ≡ rn → ⊥) → n ∈N ovs fc rn → not (elem n (ovs fc rn)) ≡ True ⊎ (n == rn) ≡ True → ⊥
  ag-or rn n ne t (inj₁ a) = T≢F t (not-T a)
  ag-or rn n ne t (inj₂ b) = ne (eqS n rn b)

  ag-gen : ∀ {rn σ τ} (x : Expr) (xs : List Expr) → onlyR fc rn (concatMap namesE xs) ≡ True → In x xs → Off rn σ τ
         → ∀ q → q ∈R regsOf x → (regName q ≡ rn → ⊥) → regs σ (regName q) ≡ regs τ (regName q)
  ag-gen {rn} x xs h i O q t ne =
    o-regs O (regName q) (λ inov → ag-or rn (regName q) ne inov
      (||-T (all-∈ (λ n → not (elem n (ovs fc rn)) || n == rn) (concatMap namesE xs) (regName q) h (in-names x xs (regName q) i (reg-name q x t)))))

  record UseFacts (r : Reg) (e : Expr) (u : Stmt) : Set where
    constructor use-facts
    field
      f-only : onlyR fc (regName r) (stmtNames u) ≡ True
      f-wid  : widthsAt r (stmtExprs u) ≡ True
      f-call : callUse fc r e u ≡ True
  open UseFacts public

  facts : ∀ r e u → useOK fc r e u ≡ True → UseFacts r e u
  facts r e u h =
    use-facts (and4 (lengthI (filter (λ n → elem n (ovs fc (regName r))) (stmtNames u)) == 1) (elem (regName r) (stmtNames u))
                    (elem (regName r) (ovs fc (regName r))) (onlyR fc (regName r) (stmtNames u))
                    (proj₁ (and3 (readOnce fc r (stmtNames u)) (widthsAt r (stmtExprs u)) (callUse fc r e u) h)))
              (proj₁ (proj₂ (and3 (readOnce fc r (stmtNames u)) (widthsAt r (stmtExprs u)) (callUse fc r e u) h)))
              (proj₂ (proj₂ (and3 (readOnce fc r (stmtNames u)) (widthsAt r (stmtExprs u)) (callUse fc r e u) h)))

  -- An expression of the use, folded: its value.
  use-v : ∀ {r e v σ τ u x y} → Mid r e v σ τ → e ∶ regW r → UseFacts r e u → In x (stmtExprs u) → TypedX x
        → evalS σ x ≡ just y → evalS τ (subF fc r e x) ≡ just y
  use-v {r} {e} {v} {σ} {τ} {u} {x} M te uf i tx h =
    sub-v r e x te (proj₂ tx) (m-e M) (m-r M) (wk-gen r x (stmtExprs u) (f-wid uf) i)
          (ag-gen x (stmtExprs u) (f-only uf) i (m-off M)) (o-mem (m-off M)) h

  use-w : ∀ {r e u x} → (σ : St) → e ∶ regW r → UseFacts r e u → In x (stmtExprs u) → TypedX x → widthOf (subF fc r e x) ≡ widthOf x
  use-w {r} {e} {u} {x} σ te uf i tx = sub-w σ r e x te (proj₂ tx) (wk-gen r x (stmtExprs u) (f-wid uf) i)

  -- A write that is the use.
  use-assign : ∀ {r e v σ τ w x σ′ ev} → Mid r e v σ τ → e ∶ regW r → UseFacts r e (Assign w x) → TypedS (Assign w x)
             → Exec1 σ (Assign w x) σ′ ev
             → Σ St (λ τ′ → O.Exec1 τ (Assign w (subF fc r e x)) τ′ ev × (Off (regName r) σ′ τ′ × (fullW fc (regName r) w ≡ True → Same σ′ τ′)))
  use-assign {τ = τ} {w} {x} M te uf ty (xAssign {v = y} h f) =
    setReg w y τ , xAssign (use-v M te uf in-here (ty x in-here) h) f , off-write w y (m-off M) , (λ fw → full-same w y fw (m-off M))

  -- A store that is the use.
  use-store : ∀ {r e v σ τ a x σ′ ev} → Mid r e v σ τ → e ∶ regW r → UseFacts r e (Store a x) → TypedS (Store a x)
            → Exec1 σ (Store a x) σ′ ev
            → Σ St (λ τ′ → O.Exec1 τ (Store (subF fc r e a) (subF fc r e x)) τ′ ev × Off (regName r) σ′ τ′)
  use-store {r} {e} {σ = σ} {τ} {a} {x} M te uf ty (xStore {x = xa} {v = y} ha hx) =
    st (regs τ) (storeAt cp (bits (widthOf x)) xa y (bytes τ)) ,
    subst (λ W → O.Exec1 τ (Store (subF fc r e a) (subF fc r e x)) (st (regs τ) (storeAt cp (bits W) xa y (bytes τ))) [])
          (use-w τ te uf (in-there in-here) (ty x (in-there in-here)))
          (xStore (use-v M te uf in-here (ty a in-here) ha) (use-v M te uf (in-there in-here) (ty x (in-there in-here)) hx)) ,
    off (o-regs (m-off M)) (λ b → storeAt-same cp (bytes σ) (bytes τ) (o-mem (m-off M)) (bits (widthOf x)) xa y b) (o-ok₁ (m-off M)) (o-ok₂ (m-off M))

  -- The arguments, folded: their values.
  mutual
    args-v : ∀ (f : Expr → Expr) (σ τ : St) (args : List Arg) avs
           → (∀ a → In a args → ∀ y → evalS σ (argVal a) ≡ just y → evalS τ (f (argVal a)) ≡ just y)
           → evalAll σ (HP.map argVal args) ≡ just avs
           → evalAll τ (HP.map argVal (HP.map (λ a → MkArg (argReg a) (f (argVal a))) args)) ≡ just avs
    args-v f σ τ [] avs h e = e
    args-v f σ τ (a ∷ as) avs h e =
      args-c f σ τ a as avs h (bind-just (evalS σ (argVal a)) _ e)

    args-c : ∀ (f : Expr → Expr) (σ τ : St) (a : Arg) (as : List Arg) avs
           → (∀ b → In b (a ∷ as) → ∀ y → evalS σ (argVal b) ≡ just y → evalS τ (f (argVal b)) ≡ just y)
           → Σ ℕ (λ y → evalS σ (argVal a) ≡ just y × (evalAll σ (HP.map argVal as) >>= λ vs → just (y ∷ vs)) ≡ just avs)
           → evalAll τ (HP.map argVal (HP.map (λ b → MkArg (argReg b) (f (argVal b))) (a ∷ as))) ≡ just avs
    args-c f σ τ a as avs h (y , ea , rest) =
      args-d f σ τ a as avs y (h a in-here y ea) (λ vs → args-v f σ τ as vs (λ b i → h b (in-there i)))
             (bind-just (evalAll σ (HP.map argVal as)) _ rest)

    args-d : ∀ (f : Expr → Expr) (σ τ : St) (a : Arg) (as : List Arg) avs y
           → evalS τ (f (argVal a)) ≡ just y
           → (∀ vs → evalAll σ (HP.map argVal as) ≡ just vs → evalAll τ (HP.map argVal (HP.map (λ b → MkArg (argReg b) (f (argVal b))) as)) ≡ just vs)
           → Σ (List ℕ) (λ vs → evalAll σ (HP.map argVal as) ≡ just vs × just (y ∷ vs) ≡ just avs)
           → evalAll τ (HP.map argVal (HP.map (λ b → MkArg (argReg b) (f (argVal b))) (a ∷ as))) ≡ just avs
    args-d f σ τ a as avs y ha ih (vs , eas , fin) =
      trans (cong (λ z → z >>= λ v → evalAll τ (HP.map argVal (HP.map (λ b → MkArg (argReg b) (f (argVal b))) as)) >>= λ vs′ → just (v ∷ vs′)) ha)
            (trans (cong (λ z → z >>= λ vs′ → just (y ∷ vs′)) (ih vs eas)) fin)

  -- A call that is the use: what it reads by its target folded overlaps no r.
  crd-of : ∀ {rn σ τ} (live : NameSet) → anyLive live (ovs fc rn) ≡ False → Off rn σ τ → SameOn live τ σ
  crd-of {rn} live h O n t = sym (o-regs O n (λ inov → T≢F t (any-F-∈ (λ x → memberN x live) (ovs fc rn) n h inov)))

  crd-of′ : ∀ {rn σ τ} (live : NameSet) → anyLive live (ovs fc rn) ≡ False → Off rn σ τ → SameOn live σ τ
  crd-of′ {rn} live h O n t = o-regs O n (λ inov → T≢F t (any-F-∈ (λ x → memberN x live) (ovs fc rn) n h inov))

  -- A call reading nothing overlapping rn (callExtra): its convention's
  -- reads, and what it gives its callee, alike.
  crd-crd : ∀ {rn σ τ} g args → anyLive (callExtra cfg g args) (ovs fc rn) ≡ False → Off rn σ τ → SameOn (lcCallRd cfg g) σ τ
  crd-crd g args cr O n i = crd-of′ (callExtra cfg g args) cr O n (∈-unionˡ n (lcCallRd cfg g) (paramsRd cfg g args) i)

  crd-vals : ∀ {rn σ τ tv avs} g args → anyLive (callExtra cfg g args) (ovs fc rn) ≡ False → Off rn σ τ
           → evalS σ g ≡ just tv → evalAll σ (HP.map argVal args) ≡ just avs
           → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
  crd-vals {σ = σ} {τ} {tv} {avs} g args cr O ht hs =
    params-same-on cfg g args tv avs (regs σ) (regs τ)
      (λ n i → crd-of′ (callExtra cfg g args) cr O n (∈-unionʳ n (lcCallRd cfg g) (paramsRd cfg g args) i))
      (tgt-of ht) (evalAll-len (HP.map argVal args) hs)

  -- Folding keeps where each argument goes.
  argRegs-map : ∀ (f : Expr → Expr) (args : List Arg) → HP.map argReg (HP.map (λ a → MkArg (argReg a) (f (argVal a))) args) ≡ HP.map argReg args
  argRegs-map f []       = refl
  argRegs-map f (a ∷ as) = cong (argReg a ∷_) (argRegs-map f as)

  -- A call by the convention from states Off rn, the call reading nothing
  -- overlapping rn: Off after.
  off-fin : FoldWorld → ∀ {rn σ τ σ′ τ′ ks tv gs avs c e e′} (was : List Res) → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks)))
          → Off rn σ τ → done Wd tv gs avs c σ σ′ e → done Wd′ tv gs avs c τ τ′ e′
          → StdGives ks σ τ σ′ τ′ → Off rn (afterCall was σ′) (afterCall was τ′)
  off-fin W {rn} {σ′ = σ′} {τ′} was rk O d d₂ G =
    off (λ n no → put-same (λ m → m ∈N ovs fc rn → ⊥) σ′ τ′ was σ′ τ′
                    (λ x i → sg-reg G (regName (resReg x)) (inj₁ (rk (regName (resReg x)) (in-resRegs x was i))))
                    (λ m nm → sg-reg G m (inj₂ (o-regs O m nm))) n no)
        (λ a → trans (cong (λ b → b a) (put-bytes σ′ was σ′)) (trans (sg-mem G a) (sym (cong (λ b → b a) (put-bytes τ′ was τ′)))))
        (put-ok σ′ was σ′ (fw-ok₁ W d (o-ok₁ O))) (put-ok τ′ was τ′ (fw-ok₂ W d₂ (o-ok₂ O)))

  -- Folding keeps what a call gives its callee (where each argument goes).
  gs-map : ∀ (f : Expr → Expr) args tv avs → callGs cfg tv (HP.map (λ a → MkArg (argReg a) (f (argVal a))) args) avs ≡ callGs cfg tv args avs
  gs-map f args tv avs = cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (argRegs-map f args)

  gv-map : ∀ (f : Expr → Expr) args tv avs ρ → callGv cfg ρ tv (HP.map (λ a → MkArg (argReg a) (f (argVal a))) args) avs ≡ callGv cfg ρ tv args avs
  gv-map f args tv avs ρ = cong (λ z → callVals (sigAt (lcSigs cfg) tv) ρ z avs) (argRegs-map f args)

  use-done : FoldWorld → ∀ {r e σ τ σ′ g ks args was tv avs ev} → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks)))
          → Off (regName r) σ τ → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) σ σ′ ev → (∀ x → In x was → Fits (resVar x))
          → O.evalS τ (subF fc r e g) ≡ just tv
          → O.evalAll τ (HP.map argVal (HP.map (λ a → MkArg (argReg a) (subF fc r e (argVal a))) args)) ≡ just avs
          → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
          → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) τ τ′ ev × StdGives ks σ τ σ′ τ′)
          → Σ St (λ τ′ → O.Exec1 τ (Call (subF fc r e g) (Std ks) (HP.map (λ a → MkArg (argReg a) (subF fc r e (argVal a))) args) was) τ′ ev
                         × Off (regName r) (afterCall was σ′) τ′)
  use-done W {r} {e} {σ} {τ = τ} {ks = ks} {args = args} {was} {tv = tv} {avs} {ev} rk O d fr ht hs ve (τ′ , d₂ , G) =
    afterCall was τ′ ,
    xCall ht hs (subst₂ (λ gs vs → done Wd′ tv gs vs (Std ks) τ τ′ ev) (sym (gs-map (subF fc r e) args tv avs))
                        (sym (gv-map (subF fc r e) args tv avs (regs τ)))
                        (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ τ′ ev) ve d₂)) fr ,
    off-fin W was rk O d d₂ G

  -- The use's call reads nothing overlapping r (callUse).
  use-reads : ∀ {r e v σ τ g ks args was} → Mid r e v σ τ → UseFacts r e (Call g (Std ks) args was) → SameOn (callExtra cfg (subF fc r e g) args) σ τ
  use-reads {r} {e} {g = g} {args = args} M uf = crd-of′ (callExtra cfg (subF fc r e g) args) (not-T (f-call uf)) (m-off M)

  use-vals : ∀ {r e v σ τ g ks args was tv avs} → Mid r e v σ τ → UseFacts r e (Call g (Std ks) args was)
           → O.evalS τ (subF fc r e g) ≡ just tv → evalAll σ (HP.map argVal args) ≡ just avs
           → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
  use-vals {r} {e} {σ = σ} {τ} {g} {args = args} {tv = tv} {avs} M uf ht hs =
    params-same-on cfg (subF fc r e g) args tv avs (regs σ) (regs τ)
      (λ n i → use-reads M uf n (∈-unionʳ n (lcCallRd cfg (subF fc r e g)) (paramsRd cfg (subF fc r e g) args) i))
      (O.tgt-of ht) (evalAll-len (HP.map argVal args) hs)

  use-crd : ∀ {r e v σ τ g ks args was} → Mid r e v σ τ → UseFacts r e (Call g (Std ks) args was) → SameOn (lcCallRd cfg (subF fc r e g)) σ τ
  use-crd {r} {e} {g = g} {args = args} M uf n i = use-reads M uf n (∈-unionˡ n (lcCallRd cfg (subF fc r e g)) (paramsRd cfg (subF fc r e g) args) i)

  use-call : FoldWorld → ∀ {r e v σ τ g ks args was σ′ ev} → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks)))
           → Mid r e v σ τ → e ∶ regW r
           → UseFacts r e (Call g (Std ks) args was) → TypedS (Call g (Std ks) args was)
           → Exec1 σ (Call g (Std ks) args was) σ′ ev
           → Σ St (λ τ′ → O.Exec1 τ (Call (subF fc r e g) (Std ks) (HP.map (λ a → MkArg (argReg a) (subF fc r e (argVal a))) args) was) τ′ ev
                          × Off (regName r) σ′ τ′)
  use-call W {r} {e} {σ = σ} {τ} {g} {ks} {args} rk M te uf ty (xCall {tv = tv} {avs} ht hs d fr) =
    use-done W {r} {e} {g = g} {ks = ks} {args = args} rk (m-off M) d fr (use-v M te uf in-here (ty g in-here) ht)
      (args-v (subF fc r e) σ τ args avs
              (λ a i y h → use-v M te uf (in-there (in-map argVal a args i)) (ty (argVal a) (in-there (in-map argVal a args i))) h) hs)
      (use-vals M uf (use-v M te uf in-here (ty g in-here) ht) hs)
      (fw-std W (use-v M te uf in-here (ty g in-here) ht)
              (use-crd M uf) (o-mem (m-off M)) (o-ok₂ (m-off M)) d)

  -- The use, a call cut inside: cut alike.
  use-call-cut : FoldWorld → ∀ {r e v σ τ g ks args was ev} → Mid r e v σ τ → e ∶ regW r
               → UseFacts r e (Call g (Std ks) args was) → TypedS (Call g (Std ks) args was)
               → Cut1 σ (Call g (Std ks) args was) ev
               → O.Cut1 τ (Call (subF fc r e g) (Std ks) (HP.map (λ a → MkArg (argReg a) (subF fc r e (argVal a))) args) was) ev
  use-call-cut W {r} {e} {σ = σ} {τ} {g} {ks} {args} {ev = ev} M te uf ty (xCallCut {tv = tv} {avs} ht hs c) =
    xCallCut (use-v M te uf in-here (ty g in-here) ht)
      (args-v (subF fc r e) σ τ args avs
              (λ a i y h → use-v M te uf (in-there (in-map argVal a args i)) (ty (argVal a) (in-there (in-map argVal a args i))) h) hs)
      (subst₂ (λ gs vs → cut Wd′ tv gs vs (Std ks) τ ev) (sym (gs-map (subF fc r e) args tv avs)) (sym (gv-map (subF fc r e) args tv avs (regs τ)))
        (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ ev) (use-vals M uf (use-v M te uf in-here (ty g in-here) ht) hs)
             (fw-std-cut W (use-v M te uf in-here (ty g in-here) ht)
                         (use-crd M uf) (o-mem (m-off M)) (o-ok₂ (m-off M)) c)))

  -- -------------------------------------------------------------------------
  -- After the use, to the end

  -- At the end: what the end reads, and what is needed after it.
  endN : Term → NameSet → NameSet
  endN t out = unionN (termNames t) out

  EndAg : Term → NameSet → St → St → Set
  EndAg t out σ τ = Agree cfg RF (endN t out) σ τ

  same-end : ∀ t out {σ τ} → Same σ τ → EndAg t out σ τ
  same-end t out (same sr sm o₁ o₂) = agree (λ n _ → sr n) sm o₁ o₂

  end-or : ∀ (rn : String) (t : Term) (out : NameSet) n → hitsOv fc rn (termNames t) ≡ False → anyLive out (ovs fc rn) ≡ False
         → n ∈N termNames t ⊎ n ∈N out → n ∈N ovs fc rn → ⊥
  end-or rn t out n h l (inj₁ a) o = not-ov fc rn (termNames t) n h a o
  end-or rn t out n h l (inj₂ b) o = T≢F b (any-F-∈ (λ x → memberN x out) (ovs fc rn) n l o)

  off-end : ∀ {rn} t out {σ τ} → hitsOv fc rn (termNames t) ≡ False → anyLive out (ovs fc rn) ≡ False → Off rn σ τ → EndAg t out σ τ
  off-end {rn} t out h l O =
    agree (λ n u → o-regs O n (end-or rn t out n h l (∈-union n (termNames t) out u))) (o-mem O) (o-ok₁ O) (o-ok₂ O)

  -- Of a call that changes every register overlapping rn.
  killed-of : ∀ {n rs} → Σ String (λ k → (k ∈N rs) × (elem n (lcParts cfg k) ≡ True)) → Killed cfg n rs
  killed-of (k , kt , pt) = killedBy k kt pt

  kill-or : ∀ (rn : String) (ks : List Reg) n → killsAll fc rn (Std ks) ≡ True
          → memberN n (ovs fc rn) ≡ True ⊎ memberN n (ovs fc rn) ≡ False
          → ∀ {σ τ} → Off rn σ τ → Killed cfg n (lcClobbers cfg (Std ks)) ⊎ regs σ n ≡ regs τ n
  kill-or rn ks n h (inj₁ t) O = inj₁ (killed-of (any-T-∈ (λ k → elem n (lcParts cfg k)) (lcClobbers cfg (Std ks))
                                        (all-∈ (λ m → any (λ k → elem m (lcParts cfg k)) (lcClobbers cfg (Std ks))) (ovs fc rn) n
                                               (HT.snd (&&-T h)) t)))
  kill-or rn ks n h (inj₂ f) O = inj₂ (o-regs O n (λ t → T≢F t f))

  -- A call from states Off rn that changes them all: Same after.
  call-same : FoldWorld → ∀ {rn σ τ σ′ τ′ ks tv gs avs c e e′} → Off rn σ τ → killsAll fc rn (Std ks) ≡ True
            → done Wd tv gs avs c σ σ′ e → done Wd′ tv gs avs c τ τ′ e′ → StdGives ks σ τ σ′ τ′ → Same σ′ τ′
  call-same W {rn} {ks = ks} O k d d₂ G =
    same (λ n → sg-reg G n (kill-or rn ks n k (bool (memberN n (ovs fc rn))) O)) (sg-mem G) (fw-ok₁ W d (o-ok₁ O)) (fw-ok₂ W d₂ (o-ok₂ O))

  -- Where a statement reads nothing overlapping rn: its call, alike.
  call-ag : ∀ {rn σ τ} g c args was → readsR fc rn (Call g c args was) ≡ False → Off rn σ τ
          → (evalS σ g ≡ evalS τ g) × (evalAll σ (HP.map argVal args) ≡ evalAll τ (HP.map argVal args))
  call-ag g c args was rd O =
    evalS-same g (λ n t → reads-ag (Call g c args was) rd O n (∈-unionˡ n (namesE g) _ t)) (o-mem O) ,
    evalAll-same (HP.map argVal args) (λ n t → reads-ag (Call g c args was) rd O n (∈-unionʳ n (namesE g) _ t)) (o-mem O)

  WalkR : Term → NameSet → St → List Stmt → St → List Event → Set
  WalkR t out τ ss σ′ ev = Σ St (λ τ′ → O.Exec τ ss τ′ ev × EndAg t out σ′ τ′)

  walk-cons : ∀ t out {τ τ₁ s ss σ″ e e′} → O.Exec1 τ s τ₁ e → WalkR t out τ₁ ss σ″ e′ → WalkR t out τ (s ∷ ss) σ″ (e ++ˡ e′)
  walk-cons t out x (τ′ , xs , ag) = τ′ , xCons x xs , ag

  walk-same2 : ∀ t out {τ τ₁ s ss σ″ e e′} → O.Exec1 τ s τ₁ e → Σ St (λ τ′ → O.Exec τ₁ ss τ′ e′ × Same σ″ τ′)
             → WalkR t out τ (s ∷ ss) σ″ (e ++ˡ e′)
  walk-same2 t out x (τ′ , xs , S) = τ′ , xCons x xs , same-end t out S

  walk-same : FoldWorld → ∀ t out {τ τ₁ s ss σ₁ σ″ e e′} → O.Exec1 τ s τ₁ e → Same σ₁ τ₁ → Exec σ₁ ss σ″ e′
            → WalkR t out τ (s ∷ ss) σ″ (e ++ˡ e′)
  walk-same W t out x S xs = walk-same2 t out x (exec-same W S xs)

  store-ag : ∀ {rn σ τ} a x → readsR fc rn (Store a x) ≡ False → Off rn σ τ → (evalS σ a ≡ evalS τ a) × (evalS σ x ≡ evalS τ x)
  store-ag a x rd O =
    evalS-same a (λ n t → reads-ag (Store a x) rd O n (∈-unionˡ n (namesE a) _ t)) (o-mem O) ,
    evalS-same x (λ n t → reads-ag (Store a x) rd O n (∈-unionʳ n (namesE a) _ (∈-unionˡ n (namesE x) [] t))) (o-mem O)

  mutual
    walk : FoldWorld → ∀ {rn} out ss t {σ τ σ′ ev} → walkDead fc out rn ss t ≡ True → ResK ss → Off rn σ τ → Exec σ ss σ′ ev
         → WalkR t out τ ss σ′ ev
    walk W out [] t {τ = τ} h rk O xNil =
      τ , xNil , off-end t out (not-T (HT.fst (&&-T h))) (not-T (HT.snd (&&-T h))) O
    walk W out (s ∷ more) t h rk O (xCons x xs) = step W out s more t h rk O x xs

    step : FoldWorld → ∀ {rn} out s more t {σ τ σ₁ σ′ e e′} → stepDead fc out rn s more t ≡ True → ResK (s ∷ more) → Off rn σ τ
         → Exec1 σ s σ₁ e → Exec σ₁ more σ′ e′ → WalkR t out τ (s ∷ more) σ′ (e ++ˡ e′)
    step W {rn} out (Assign w x) more t {σ} {τ} h rk O (xAssign {v = y} hv f) xs =
      step-assign W out w x more t (proj₁ (ifF (hitsOv fc rn (namesE x)) _ h))
        (ifT (fullW fc rn w) (walkDead fc out rn more t) (proj₂ (ifF (hitsOv fc rn (namesE x)) _ h))) (rk-tail rk) O hv f xs
    step W {rn} out (Call g (Std ks) args was) more t {σ} {τ} h rk O (xCall {tv = tv} {avs} ht hs d fr) xs =
      step-call W out g ks args was more t (rk-call rk) (rk-tail rk)
        (orF (readsR fc rn (Call g (Std ks) args was)) (anyLive (callExtra cfg g args) (ovs fc rn))
             (proj₁ (ifF (readsR fc rn (Call g (Std ks) args was) || anyLive (callExtra cfg g args) (ovs fc rn)) _ h)))
        (ifT (killsAll fc rn (Std ks)) (walkDead fc out rn more t)
             (proj₂ (ifF (readsR fc rn (Call g (Std ks) args was) || anyLive (callExtra cfg g args) (ovs fc rn)) _ h))) O ht hs d fr xs
    step W out (Call g (Own ks) args was) more t () rk O x xs
    step W out (Todo _ _) more t () rk O x xs
    step W {rn} out (Store a x) more t {σ} {τ} h rk O (xStore {x = xa} {v = y} ha hx) xs =
      walk-cons t out (xStore (trans (sym (proj₁ (store-ag a x (proj₁ (ifF (readsR fc rn (Store a x)) _ h)) O))) ha)
                        (trans (sym (proj₂ (store-ag a x (proj₁ (ifF (readsR fc rn (Store a x)) _ h)) O))) hx))
                (walk W out more t (proj₂ (ifF (readsR fc rn (Store a x)) _ h)) (rk-tail rk)
                      (off (o-regs O) (λ b → storeAt-same cp (bytes σ) (bytes τ) (o-mem O) (bits (widthOf x)) xa y b) (o-ok₁ O) (o-ok₂ O)) xs)
    step W out (Comment _) more t h rk O xComment xs = walk-cons t out xComment (walk W out more t h (rk-tail rk) O xs)
    step W out (Intrinsic _) more t h rk O xIntrinsic xs = walk-cons t out xIntrinsic (walk W out more t h (rk-tail rk) O xs)
    step W out Ret more t h rk O () xs
    step W out (Goto _) more t h rk O () xs
    step W out (IfGoto _ _) more t h rk O () xs
    step W out (Switch _ _) more t h rk O () xs

    step-assign : FoldWorld → ∀ {rn} out w x more t {σ τ σ′ y e′} → hitsOv fc rn (namesE x) ≡ False
                → (fullW fc rn w ≡ True) ⊎ ((fullW fc rn w ≡ False) × (walkDead fc out rn more t ≡ True))
                → ResK more → Off rn σ τ → evalS σ x ≡ just y → Fits w → Exec (setReg w y σ) more σ′ e′
                → WalkR t out τ (Assign w x ∷ more) σ′ ([] ++ˡ e′)
    step-assign W {rn} out w x more t {σ} {τ} {y = y} nh (inj₁ fw) rk O hv f xs =
      walk-same W t out (xAssign (trans (sym (evalS-same x (λ n u → o-regs O n (not-ov fc rn (namesE x) n nh u)) (o-mem O))) hv) f)
                (full-same w y fw O) xs
    step-assign W {rn} out w x more t {σ} {τ} {y = y} nh (inj₂ (_ , h)) rk O hv f xs =
      walk-cons t out (xAssign (trans (sym (evalS-same x (λ n u → o-regs O n (not-ov fc rn (namesE x) n nh u)) (o-mem O))) hv) f)
                (walk W out more t h rk (off-write w y O) xs)

    step-call : FoldWorld → ∀ {rn} out g ks args was more t {σ τ σ₁ σ′ tv avs e e′}
              → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))) → ResK more
              → (readsR fc rn (Call g (Std ks) args was) ≡ False) × (anyLive (callExtra cfg g args) (ovs fc rn) ≡ False)
              → (killsAll fc rn (Std ks) ≡ True) ⊎ ((killsAll fc rn (Std ks) ≡ False) × (walkDead fc out rn more t ≡ True))
              → Off rn σ τ → evalS σ g ≡ just tv → evalAll σ (HP.map argVal args) ≡ just avs
              → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) σ σ₁ e → (∀ x → In x was → Fits (resVar x))
              → Exec (afterCall was σ₁) more σ′ e′
              → WalkR t out τ (Call g (Std ks) args was ∷ more) σ′ (e ++ˡ e′)
    step-call W {rn} out g ks args was more t rc rk (rd , cr) kk O ht hs d fr xs =
      step-call2 W out g ks args was more t rc rk kk O d fr
        (trans (sym (proj₁ (call-ag g (Std ks) args was rd O))) ht) (trans (sym (proj₂ (call-ag g (Std ks) args was rd O))) hs) xs
        (crd-vals g args cr O ht hs)
        (fw-std W (trans (sym (proj₁ (call-ag g (Std ks) args was rd O))) ht) (crd-crd g args cr O) (o-mem O) (o-ok₂ O) d)

    step-call2 : FoldWorld → ∀ {rn} out g ks args was more t {σ τ σ₁ σ′ tv avs e e′}
               → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))) → ResK more
               → (killsAll fc rn (Std ks) ≡ True) ⊎ ((killsAll fc rn (Std ks) ≡ False) × (walkDead fc out rn more t ≡ True))
               → Off rn σ τ → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) σ σ₁ e → (∀ x → In x was → Fits (resVar x))
               → O.evalS τ g ≡ just tv → O.evalAll τ (HP.map argVal args) ≡ just avs
               → Exec (afterCall was σ₁) more σ′ e′
               → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
               → Σ St (λ τ₁ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) τ τ₁ e × StdGives ks σ τ σ₁ τ₁)
               → WalkR t out τ (Call g (Std ks) args was ∷ more) σ′ (e ++ˡ e′)
    step-call2 W out g ks args was more t {τ = τ} {tv = tv} {avs} {e} rc rk (inj₁ k) O d fr ht hs xs ve (τ₁ , d₂ , G) =
      walk-same W t out (xCall ht hs (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ τ₁ e) ve d₂) fr) (same-after was (call-same W O k d d₂ G)) xs
    step-call2 W out g ks args was more t {τ = τ} {tv = tv} {avs} {e} rc rk (inj₂ (_ , h)) O d fr ht hs xs ve (τ₁ , d₂ , G) =
      walk-cons t out (xCall ht hs (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ τ₁ e) ve d₂) fr) (walk W out more t h rk (off-fin W was rc O d d₂ G) xs)

  -- -------------------------------------------------------------------------
  -- After the use, to the end, a run cut inside a call: cut alike

  -- A call that reads nothing overlapping rn, cut inside: cut alike.
  call-cut1 : FoldWorld → ∀ {rn σ τ ev} g ks args was
            → (readsR fc rn (Call g (Std ks) args was) ≡ False) × (anyLive (callExtra cfg g args) (ovs fc rn) ≡ False)
            → Off rn σ τ → Cut1 σ (Call g (Std ks) args was) ev → O.Cut1 τ (Call g (Std ks) args was) ev
  call-cut1 W {τ = τ} {ev} g ks args was (rd , cr) O (xCallCut {tv = tv} {avs = avs} ht hs c) =
    xCallCut (trans (sym (proj₁ (call-ag g (Std ks) args was rd O))) ht) (trans (sym (proj₂ (call-ag g (Std ks) args was rd O))) hs)
             (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ ev) (crd-vals g args cr O ht hs)
               (fw-std-cut W (trans (sym (proj₁ (call-ag g (Std ks) args was rd O))) ht) (crd-crd g args cr O) (o-mem O) (o-ok₂ O) c))

  mutual
    walk-cut : FoldWorld → ∀ {rn} out ss t {σ τ ev} → walkDead fc out rn ss t ≡ True → ResK ss → Off rn σ τ → ExecCut σ ss ev
             → O.ExecCut τ ss ev
    walk-cut W out (s ∷ more) t h rk O c = step-cut W out s more t h rk O c

    step-cut : FoldWorld → ∀ {rn} out s more t {σ τ ev} → stepDead fc out rn s more t ≡ True → ResK (s ∷ more) → Off rn σ τ
             → ExecCut σ (s ∷ more) ev → O.ExecCut τ (s ∷ more) ev
    step-cut W {rn} out (Assign w x) more t h rk O (cThere (xAssign {v = y} hv f) xs) =
      step-assign-cut W out w x more t (proj₁ (ifF (hitsOv fc rn (namesE x)) _ h))
        (ifT (fullW fc rn w) (walkDead fc out rn more t) (proj₂ (ifF (hitsOv fc rn (namesE x)) _ h))) (rk-tail rk) O hv f xs
    step-cut W out (Assign w x) more t h rk O (cHere ())
    step-cut W {rn} out (Call g (Std ks) args was) more t h rk O (cHere k) =
      cHere (call-cut1 W g ks args was
               (orF (readsR fc rn (Call g (Std ks) args was)) (anyLive (callExtra cfg g args) (ovs fc rn))
                    (proj₁ (ifF (readsR fc rn (Call g (Std ks) args was) || anyLive (callExtra cfg g args) (ovs fc rn)) _ h))) O k)
    step-cut W {rn} out (Call g (Std ks) args was) more t h rk O (cThere (xCall ht hs d fr) xs) =
      step-call-cut W out g ks args was more t (rk-call rk) (rk-tail rk)
        (orF (readsR fc rn (Call g (Std ks) args was)) (anyLive (callExtra cfg g args) (ovs fc rn))
             (proj₁ (ifF (readsR fc rn (Call g (Std ks) args was) || anyLive (callExtra cfg g args) (ovs fc rn)) _ h)))
        (ifT (killsAll fc rn (Std ks)) (walkDead fc out rn more t)
             (proj₂ (ifF (readsR fc rn (Call g (Std ks) args was) || anyLive (callExtra cfg g args) (ovs fc rn)) _ h))) O ht hs d fr xs
    step-cut W out (Call g (Own ks) args was) more t () rk O c
    step-cut W out (Todo _ _) more t () rk O c
    step-cut W {rn} out (Store a x) more t {σ} {τ} h rk O (cThere (xStore {x = xa} {v = y} ha hx) xs) =
      cThere (xStore (trans (sym (proj₁ (store-ag a x (proj₁ (ifF (readsR fc rn (Store a x)) _ h)) O))) ha)
                     (trans (sym (proj₂ (store-ag a x (proj₁ (ifF (readsR fc rn (Store a x)) _ h)) O))) hx))
             (walk-cut W out more t (proj₂ (ifF (readsR fc rn (Store a x)) _ h)) (rk-tail rk)
                   (off (o-regs O) (λ b → storeAt-same cp (bytes σ) (bytes τ) (o-mem O) (bits (widthOf x)) xa y b) (o-ok₁ O) (o-ok₂ O)) xs)
    step-cut W out (Store a x) more t h rk O (cHere ())
    step-cut W out (Comment _) more t h rk O (cThere xComment xs) = cThere xComment (walk-cut W out more t h (rk-tail rk) O xs)
    step-cut W out (Comment _) more t h rk O (cHere ())
    step-cut W out (Intrinsic _) more t h rk O (cThere xIntrinsic xs) = cThere xIntrinsic (walk-cut W out more t h (rk-tail rk) O xs)
    step-cut W out (Intrinsic _) more t h rk O (cHere ())
    step-cut W out Ret more t h rk O (cHere ())
    step-cut W out Ret more t h rk O (cThere () xs)
    step-cut W out (Goto _) more t h rk O (cHere ())
    step-cut W out (Goto _) more t h rk O (cThere () xs)
    step-cut W out (IfGoto _ _) more t h rk O (cHere ())
    step-cut W out (IfGoto _ _) more t h rk O (cThere () xs)
    step-cut W out (Switch _ _) more t h rk O (cHere ())
    step-cut W out (Switch _ _) more t h rk O (cThere () xs)

    step-assign-cut : FoldWorld → ∀ {rn} out w x more t {σ τ y e′} → hitsOv fc rn (namesE x) ≡ False
                    → (fullW fc rn w ≡ True) ⊎ ((fullW fc rn w ≡ False) × (walkDead fc out rn more t ≡ True))
                    → ResK more → Off rn σ τ → evalS σ x ≡ just y → Fits w → ExecCut (setReg w y σ) more e′
                    → O.ExecCut τ (Assign w x ∷ more) ([] ++ˡ e′)
    step-assign-cut W {rn} out w x more t {σ} {τ} {y = y} nh (inj₁ fw) rk O hv f xs =
      cThere (xAssign (trans (sym (evalS-same x (λ n u → o-regs O n (not-ov fc rn (namesE x) n nh u)) (o-mem O))) hv) f)
             (cut-same W (full-same w y fw O) xs)
    step-assign-cut W {rn} out w x more t {σ} {τ} {y = y} nh (inj₂ (_ , h)) rk O hv f xs =
      cThere (xAssign (trans (sym (evalS-same x (λ n u → o-regs O n (not-ov fc rn (namesE x) n nh u)) (o-mem O))) hv) f)
             (walk-cut W out more t h rk (off-write w y O) xs)

    step-call-cut : FoldWorld → ∀ {rn} out g ks args was more t {σ τ σ₁ tv avs e e′}
                  → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))) → ResK more
                  → (readsR fc rn (Call g (Std ks) args was) ≡ False) × (anyLive (callExtra cfg g args) (ovs fc rn) ≡ False)
                  → (killsAll fc rn (Std ks) ≡ True) ⊎ ((killsAll fc rn (Std ks) ≡ False) × (walkDead fc out rn more t ≡ True))
                  → Off rn σ τ → evalS σ g ≡ just tv → evalAll σ (HP.map argVal args) ≡ just avs
                  → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) σ σ₁ e → (∀ x → In x was → Fits (resVar x))
                  → ExecCut (afterCall was σ₁) more e′
                  → O.ExecCut τ (Call g (Std ks) args was ∷ more) (e ++ˡ e′)
    step-call-cut W {rn} out g ks args was more t rc rk (rd , cr) kk O ht hs d fr xs =
      step-call-cut2 W out g ks args was more t rc rk kk O d fr
        (trans (sym (proj₁ (call-ag g (Std ks) args was rd O))) ht) (trans (sym (proj₂ (call-ag g (Std ks) args was rd O))) hs) xs
        (crd-vals g args cr O ht hs)
        (fw-std W (trans (sym (proj₁ (call-ag g (Std ks) args was rd O))) ht) (crd-crd g args cr O) (o-mem O) (o-ok₂ O) d)

    step-call-cut2 : FoldWorld → ∀ {rn} out g ks args was more t {σ τ σ₁ tv avs e e′}
                   → (∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))) → ResK more
                   → (killsAll fc rn (Std ks) ≡ True) ⊎ ((killsAll fc rn (Std ks) ≡ False) × (walkDead fc out rn more t ≡ True))
                   → Off rn σ τ → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) σ σ₁ e → (∀ x → In x was → Fits (resVar x))
                   → O.evalS τ g ≡ just tv → O.evalAll τ (HP.map argVal args) ≡ just avs
                   → ExecCut (afterCall was σ₁) more e′
                   → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
                   → Σ St (λ τ₁ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) (Std ks) τ τ₁ e × StdGives ks σ τ σ₁ τ₁)
                   → O.ExecCut τ (Call g (Std ks) args was ∷ more) (e ++ˡ e′)
    step-call-cut2 W out g ks args was more t {τ = τ} {tv = tv} {avs} {e} rc rk (inj₁ k) O d fr ht hs xs ve (τ₁ , d₂ , G) =
      cThere (xCall ht hs (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ τ₁ e) ve d₂) fr) (cut-same W (same-after was (call-same W O k d d₂ G)) xs)
    step-call-cut2 W out g ks args was more t {τ = τ} {tv = tv} {avs} {e} rc rk (inj₂ (_ , h)) O d fr ht hs xs ve (τ₁ , d₂ , G) =
      cThere (xCall ht hs (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs (Std ks) τ τ₁ e) ve d₂) fr) (walk-cut W out more t h rk (off-fin W was rc O d d₂ G) xs)
