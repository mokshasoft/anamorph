-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- What the region's bindings say. At the root's
-- end, each binding Anamorph.Flow.Cases's knownAll keeps is the register's
-- value there. In the region, each binding setsR keeps is the register's
-- value now, as a value at the root's end; and a register not dirty holds
-- what it held there. So an expression substituted from them (substR) has,
-- at the root's end, the value it has now.
module Anamorph.Flow.Cases.Env where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (_<_; _^_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (fromMaybe; isJust)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; floats-closed)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; simplifyT-t; self)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value as V
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Target using (lcMachine; lcOverlaps; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl; fa)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameOn; eval-same)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Prop using (Env; Bind; MkBind; bReg; bVal; lookupE; lookupAt; substWith; regsOf)
open import Anamorph.Flow.Prop.Subst using (_∈R_; here; there; val; module Values)
open import Anamorph.Flow.Prop.Rel using (regs-in)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (not-T; not-I; T≢F; if-T; if-F; bool)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
open import Anamorph.Prim.Names.NameMaps using (lookup-in; in-insert; in-filter; in-filter-pass)
open import Anamorph.Flow.Cases
open import Anamorph.Flow.Cases.Typed using (typedE-ok)

-- ---------------------------------------------------------------------------
-- Booleans and lists

&&-l : ∀ (a b : Bool) → (a && b) ≡ True → a ≡ True
&&-l True  b e = refl
&&-l False b ()

&&-r : ∀ (a b : Bool) → (a && b) ≡ True → b ≡ True
&&-r True  b e = e
&&-r False b ()

||-F-l : ∀ (a b : Bool) → (a || b) ≡ False → a ≡ False
||-F-l False b e = refl
||-F-l True  b ()

||-F-r : ∀ (a b : Bool) → (a || b) ≡ False → b ≡ False
||-F-r False b e = e
||-F-r True  b ()

all-R : ∀ (P : Reg → Bool) (rs : List Reg) → all P rs ≡ True → ∀ r → r ∈R rs → P r ≡ True
all-R P (x ∷ xs) h r here      = &&-l (P x) (all P xs) h
all-R P (x ∷ xs) h r (there t) = all-R P xs (&&-r (P x) (all P xs) h) r t

-- None of the names of rs is one of ov.
none-R : ∀ (ov : List String) (rs : List Reg) → any (λ n → elem n ov) (map regName rs) ≡ False → ∀ r → r ∈R rs → elem (regName r) ov ≡ False
none-R ov (x ∷ xs) h r here      = ||-F-l (elem (regName x) ov) _ h
none-R ov (x ∷ xs) h r (there t) = none-R ov xs (||-F-r (elem (regName x) ov) _ h) r t

-- So none of the names an expression reads.
none-names : ∀ (ov : List String) e → anyIn (map regName (regsOf e)) ov ≡ False → ∀ n → n ∈N namesE e → n ∉N ov
none-names ov e h n t = subst (λ m → elem m ov ≡ False) (proj₂ (proj₂ (regs-in e n t)))
                              (none-R ov (regsOf e) h (proj₁ (regs-in e n t)) (proj₁ (proj₂ (regs-in e n t))))

elem-++F : ∀ (n : String) xs ys → elem n (xs ++ ys) ≡ False → elem n xs ≡ False × elem n ys ≡ False
elem-++F n []       ys h = refl , h
elem-++F n (x ∷ xs) ys h =
  cong₂ _||_ (||-F-l (n == x) _ h) (proj₁ (elem-++F n xs ys (||-F-r (n == x) _ h))) ,
  proj₂ (elem-++F n xs ys (||-F-r (n == x) _ h))

-- ---------------------------------------------------------------------------

module CEnv (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (FO : FloatsOK cfg F) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd using (CallsOK; AllCalls; calls-[]; calls-∷; CallSpec; call-ok)
  open CallSpec using (okC)

  MI : MachineI
  MI = lcMachine cfg

  CA : ∀ σ → ClosedAgree (mach F σ) MI
  CA σ = floats-closed (mach F σ) MI (fa FO σ)

  -- A binding: the register named, typed, and its value at σ₀ the
  -- register's at σ.
  record BOK (σ₀ σ : St) (k : String) (b : Bind) : Set where
    constructor bok
    field
      bk : k ≡ regName (bReg b)
      bt : bVal b ∶ regW (bReg b)
      bv : evalS σ₀ (bVal b) ≡ evalS σ (RegE (bReg b))
  open BOK public

  EnvOK : Env → St → St → Set
  EnvOK env σ₀ σ = ∀ k b → In (k HT., b) env → BOK σ₀ σ k b

  -- What is not dirty is as it was.
  record Clean (d : List String) (σ₀ σ : St) : Set where
    constructor clean
    field
      cl : ∀ n → elem n d ≡ False → regs σ n ≡ regs σ₀ n
  open Clean public

  empty-ok : ∀ σ₀ σ → EnvOK emptyNM σ₀ σ
  empty-ok σ₀ σ k b ()

  clean-refl : ∀ σ → Clean [] σ σ
  clean-refl σ = clean (λ n _ → refl)

  -- -------------------------------------------------------------------------
  -- What a register reads as, substituted

  record PtOK (σ₀ σ : St) (r : Reg) (y : Expr) : Set where
    constructor pt-ok
    field
      p-w : widthOf y ≡ regW r
      p-v : evalS σ₀ y ≡ evalS σ (RegE r)
  open PtOK public

  unbound : ∀ {σ₀ σ} d r → Clean d σ₀ σ → elem (regName r) d ≡ False → PtOK σ₀ σ r (RegE r)
  unbound d r c e = pt-ok refl (cong (λ z → just (mod2 (bits (regW r)) z)) (sym (cl c (regName r) e)))

  bound : ∀ {σ₀ σ} r b → BOK σ₀ σ (regName r) b → regW r ≡ regW (bReg b) → PtOK σ₀ σ r (bVal b)
  bound {σ = σ} r b B w =
    pt-ok (trans (widthOf-sound (bt B)) (sym w))
          (trans (bv B) (cong₂ (λ u n → just (mod2 (bits u) (regs σ n))) (sym w) (sym (bk B))))

  pt-w : ∀ {σ₀ σ env d} r → EnvOK env σ₀ σ → Clean d σ₀ σ → (b : Bind) → lookupNM (regName r) env ≡ HM.Just b
       → eqW (regW r) (regW (bReg b)) ≡ True ⊎ eqW (regW r) (regW (bReg b)) ≡ False
       → (isJust (lookupAt r (HM.Just b)) || not (elem (regName r) d)) ≡ True
       → PtOK σ₀ σ r (fromMaybe (RegE r) (lookupAt r (HM.Just b)))
  pt-w {env = env} r K c b e (inj₁ t) h =
    subst (λ z → PtOK _ _ r (fromMaybe (RegE r) z)) (sym (if-T t))
          (bound r b (K (regName r) b (lookup-in (regName r) env b e)) (eqW-sound (regW r) (regW (bReg b)) t))
  pt-w {d = d} r K c b e (inj₂ f) h =
    subst (λ z → PtOK _ _ r (fromMaybe (RegE r) z)) (sym (if-F f))
          (unbound d r c (not-T (subst (λ z → (isJust z || not (elem (regName r) d)) ≡ True) (if-F f) h)))

  pt-at : ∀ {σ₀ σ env d} r → EnvOK env σ₀ σ → Clean d σ₀ σ → (m : HM.Maybe Bind) → lookupNM (regName r) env ≡ m
        → (isJust (lookupAt r m) || not (elem (regName r) d)) ≡ True → PtOK σ₀ σ r (fromMaybe (RegE r) (lookupAt r m))
  pt-at {d = d} r K c HM.Nothing  e h = unbound d r c (not-T h)
  pt-at         r K c (HM.Just b) e h = pt-w r K c b e (bool (eqW (regW r) (regW (bReg b)))) h

  -- -------------------------------------------------------------------------
  -- An expression substituted and simplified

  module Sub {σ₀ σ : St} {env : Env} {d : List String} (K : EnvOK env σ₀ σ) (c : Clean d σ₀ σ) (hm : SameMem σ σ₀) where
    fs : Reg → HM.Maybe Expr
    fs r = lookupE r env

    pt : ∀ e → readsOk env d e ≡ True → ∀ r → r ∈R regsOf e → PtOK σ₀ σ r (val fs r)
    pt e h r t = pt-at r K c (lookupNM (regName r) env) refl
                   (all-R (λ r → isJust (lookupE r env) || not (elem (regName r) d)) (regsOf e) h r t)

    sub-val : ∀ e {u} → readsOk env d e ≡ True → typedE (substWith fs e) ≡ True → evalS σ e ≡ just u
            → evalS σ₀ (simplifyT MI (substWith fs e)) ≡ just u
    sub-val e h ty eu =
      run (V.simplifyT-ok (mach F σ₀) (fl FO σ₀) MI (CA σ₀) (substWith fs e) (typedE-ok (substWith fs e) ty))
          (trans (Values.eval-subst fs F σ σ₀ hm e (λ r t → p-w (pt e h r t)) (λ r t → p-v (pt e h r t))) eu)

  sub-t : ∀ σ₀ env e → typedE (substWith (λ r → lookupE r env) e) ≡ True
        → simplifyT MI (substWith (λ r → lookupE r env) e) ∶ widthOf (substWith (λ r → lookupE r env) e)
  sub-t σ₀ env e ty =
    simplifyT-t (mach F σ₀) MI (CA σ₀) (substWith (λ r → lookupE r env) e) (typedE-ok (substWith (λ r → lookupE r env) e) ty)

  -- What substR gives.
  record SubR (env : Env) (d : List String) (e e′ : Expr) : Set where
    constructor sub-r
    field
      s-reads : readsOk env d e ≡ True
      s-typed : typedE (substWith (λ r → lookupE r env) e) ≡ True
      s-is    : e′ ≡ simplifyT MI (substWith (λ r → lookupE r env) e)

  subR-by : ∀ env d e {e′} (a b : Bool) → readsOk env d e ≡ a → typedE (substWith (λ r → lookupE r env) e) ≡ b
          → (if a && b then HM.Just (simplifyT MI (substWith (λ r → lookupE r env) e)) else HM.Nothing) ≡ HM.Just e′
          → SubR env d e e′
  subR-by env d e True  True  ea eb refl = sub-r ea eb refl
  subR-by env d e True  False ea eb ()
  subR-by env d e False b     ea eb ()

  subR-ok : ∀ env d e {e′} → substR MI env d e ≡ HM.Just e′ → SubR env d e e′
  subR-ok env d e h = subR-by env d e (readsOk env d e) (typedE (substWith (λ r → lookupE r env) e)) refl refl h

  -- Its value, and its type.
  record NewV (σ₀ : St) (e′ : Expr) (u : Nat) : Set where
    constructor new-v
    field
      n-val : evalS σ₀ e′ ≡ just u
      n-ty  : e′ ∶ widthOf e′
  open NewV public

  subR-v : ∀ {σ₀ σ env d} → EnvOK env σ₀ σ → Clean d σ₀ σ → SameMem σ σ₀ → ∀ e {e′ u}
         → substR MI env d e ≡ HM.Just e′ → evalS σ e ≡ just u → NewV σ₀ e′ u
  subR-v {σ₀} {σ} {env} {d} K c hm e h eu =
    subst (λ z → NewV σ₀ z _) (sym (SubR.s-is (subR-ok env d e h)))
      (new-v (Sub.sub-val K c hm e (SubR.s-reads (subR-ok env d e h)) (SubR.s-typed (subR-ok env d e h)) eu)
             (self (sub-t σ₀ env e (SubR.s-typed (subR-ok env d e h)))))

  -- -------------------------------------------------------------------------
  -- One register written

  write-other : ∀ σ r u n → n ∉N lcOverlaps cfg (regName r) → regs (setReg r u σ) n ≡ regs σ n
  write-other σ r u n h = frame r u (regs σ) n h

  -- Written a value of its width, a register reads as it.
  write-same : ∀ σ r u → Ok (regs σ) → (Fits r × u < 2 ^ bits (regW r)) → evalS (setReg r u σ) (RegE r) ≡ just u
  write-same σ r u o lt = cong just (write-read r u (regs σ) o (proj₁ lt) (proj₂ lt))

  -- An expression that reads none of what is written has its value.
  write-eval : ∀ σ r u e → anyIn (map regName (regsOf e)) (lcOverlaps cfg (regName r)) ≡ False
             → evalS (setReg r u σ) e ≡ evalS σ e
  write-eval σ r u e h =
    eval-same F (setReg r u σ) σ (λ _ → refl) e (λ n t → write-other σ r u n (none-names (lcOverlaps cfg (regName r)) e h n t))

  -- -------------------------------------------------------------------------
  -- The root's statements: bindings of values now

  -- What forgetK keeps, still so after the write.
  keepQ : List String → String HT.× Bind → Bool
  keepQ ov kv = not (elem (HT.fst kv) ov) && not (anyIn (map regName (regsOf (bVal (HT.snd kv)))) ov)

  forget-b : ∀ σ r u k b → BOK σ σ k b → keepQ (lcOverlaps cfg (regName r)) (k HT., b) ≡ True
           → BOK (setReg r u σ) (setReg r u σ) k b
  forget-b σ r u k b B ps =
    bok (bk B) (bt B)
        (trans (write-eval σ r u (bVal b) (not-T (&&-r (not (elem k (lcOverlaps cfg (regName r)))) _ ps)))
        (trans (bv B)
               (cong (λ z → just (mod2 (bits (regW (bReg b))) z))
                     (sym (write-other σ r u (regName (bReg b))
                            (subst (λ m → elem m (lcOverlaps cfg (regName r)) ≡ False) (bk B)
                                   (not-T (&&-l (not (elem k (lcOverlaps cfg (regName r)))) _ ps))))))))

  forget-ok : ∀ {σ} env r u → EnvOK env σ σ → EnvOK (forgetK (lcOverlaps cfg (regName r)) env) (setReg r u σ) (setReg r u σ)
  forget-ok {σ} env r u K k b i =
    forget-b σ r u k b (K k b (in-filter (keepQ (lcOverlaps cfg (regName r))) (k HT., b) env i))
             (in-filter-pass (keepQ (lcOverlaps cfg (regName r))) (k HT., b) env i)

  -- An insertion, of a binding that holds.
  ins-case : ∀ {σ₀ σ} env k b k′ b′ → EnvOK env σ₀ σ → BOK σ₀ σ k b
           → (k′ HT., b′) ≡ (k HT., b) ⊎ In (k′ HT., b′) env → BOK σ₀ σ k′ b′
  ins-case env k b k′ b′ K B (inj₁ refl) = B
  ins-case env k b k′ b′ K B (inj₂ j)    = K k′ b′ j

  ins-ok : ∀ {σ₀ σ} env k b → EnvOK env σ₀ σ → BOK σ₀ σ k b → EnvOK (insertNM k b env) σ₀ σ
  ins-ok env k b K B k′ b′ i = ins-case env k b k′ b′ K B (in-insert (k′ HT., b′) k b env i)

  -- The register written, bound to what it was given.
  new-b : ∀ {σ₀} σ r u e′ → NewV σ₀ e′ u → eqW (widthOf e′) (regW r) ≡ True → Ok (regs σ) → (Fits r × u < 2 ^ bits (regW r))
        → evalS σ₀ e′ ≡ evalS (setReg r u σ) (RegE r) → BOK σ₀ (setReg r u σ) (regName r) (MkBind r e′)
  new-b σ r u e′ nv w o lt ev = bok refl (subst (e′ ∶_) (eqW-sound (widthOf e′) (regW r) w) (n-ty nv)) ev

  set-by : ∀ {σ} env r u e′ → EnvOK env (setReg r u σ) (setReg r u σ) → NewV σ e′ u → Ok (regs σ) → (Fits r × u < 2 ^ bits (regW r))
         → (c : Bool) → (small e′ && eqW (widthOf e′) (regW r) && not (anyIn (map regName (regsOf e′)) (lcOverlaps cfg (regName r)))) ≡ c
         → EnvOK (if c then insertNM (regName r) (MkBind r e′) env else env) (setReg r u σ) (setReg r u σ)
  set-by env r u e′ K nv o lt False h = K
  set-by {σ} env r u e′ K nv o lt True  h =
    ins-ok env (regName r) (MkBind r e′) K
      (new-b σ r u e′ (new-v (trans (write-eval σ r u e′ (not-T (&&-r (eqW (widthOf e′) (regW r)) _ (&&-r (small e′) _ h)))) (n-val nv)) (n-ty nv))
             (&&-l (eqW (widthOf e′) (regW r)) _ (&&-r (small e′) _ h)) o lt
             (trans (write-eval σ r u e′ (not-T (&&-r (eqW (widthOf e′) (regW r)) _ (&&-r (small e′) _ h))))
                    (trans (n-val nv) (sym (write-same σ r u o lt)))))

  known-m : ∀ {σ} env r u → EnvOK env σ σ → Ok (regs σ) → (Fits r × u < 2 ^ bits (regW r)) → (m : HM.Maybe Expr) → (∀ e′ → m ≡ HM.Just e′ → NewV σ e′ u)
          → EnvOK (knownSet r (lcOverlaps cfg (regName r)) (forgetK (lcOverlaps cfg (regName r)) env) m) (setReg r u σ) (setReg r u σ)
  known-m env r u K o lt HM.Nothing   nv = forget-ok env r u K
  known-m env r u K o lt (HM.Just e′) nv =
    set-by (forgetK (lcOverlaps cfg (regName r)) env) r u e′ (forget-ok env r u K) (nv e′ refl) o lt _ refl

  pure-new : ∀ {σ₀ σ} env d e {u} → EnvOK env σ₀ σ → Clean d σ₀ σ → SameMem σ σ₀ → evalS σ e ≡ just u
           → (p : Bool) → pureV e ≡ p → ∀ e′ → (if p then substR MI env d e else HM.Nothing) ≡ HM.Just e′ → NewV σ₀ e′ u
  pure-new env d e K c hm eu True  pe e′ h = subR-v K c hm e h eu
  pure-new env d e K c hm eu False pe e′ ()

  -- A statement keeps the register file's states.
  ok-step : ∀ {σ σ′ es} s → Ok (regs σ) → CallsOK s → Exec1 σ s σ′ es → Ok (regs σ′)
  ok-step (Assign r e)     o t (xAssign {v = u} _ _)            = write-ok r u _ o
  ok-step (Store a e)      o t (xStore _ _)                   = o
  ok-step (Call t c as rs) o s (xCall {σ′ = σc} et _ d _) = put-ok σc rs σc (call-ok s et o d)
  ok-step (Comment x)      o t xComment                       = o
  ok-step (Intrinsic x)    o t xIntrinsic                     = o

  knownS-ok : ∀ {σ σ′ es} env s → Ok (regs σ) → CallsOK s → EnvOK env σ σ → Exec1 σ s σ′ es → EnvOK (knownS cfg env s) σ′ σ′
  knownS-ok {σ} env (Assign r e) o te K (xAssign {v = u} eu f) =
    known-m env r u K o (f , range (mach F σ) te eu) (if pureV e then substR MI env [] e else HM.Nothing)
            (pure-new env [] e K (clean-refl σ) (λ _ → refl) eu (pureV e) refl)
  knownS-ok env (Store _ _)      o t K x = empty-ok _ _
  knownS-ok env Ret              o t K x = empty-ok _ _
  knownS-ok env (Call _ _ _ _)   o t K x = empty-ok _ _
  knownS-ok env (Goto _)         o t K x = empty-ok _ _
  knownS-ok env (IfGoto _ _)     o t K x = empty-ok _ _
  knownS-ok env (Switch _ _)     o t K x = empty-ok _ _
  knownS-ok env (Intrinsic _)    o t K x = empty-ok _ _
  knownS-ok env (Comment _)      o t K x = empty-ok _ _
  knownS-ok env (Todo _ _)       o t K x = empty-ok _ _

  -- At the root's end, each binding is the register's value there.
  knownAll-ok : ∀ {σ σ′ es} env ss → Ok (regs σ) → AllCalls ss → EnvOK env σ σ → Exec σ ss σ′ es
              → EnvOK (knownAll cfg env ss) σ′ σ′ × Ok (regs σ′)
  knownAll-ok env []       o calls-[]        K xNil        = K , o
  knownAll-ok env (s ∷ ss) o (calls-∷ c cs) K (xCons x xs) =
    knownAll-ok (knownS cfg env s) ss (ok-step s o c x) cs (knownS-ok env s o c K x) xs

  -- -------------------------------------------------------------------------
  -- The region's blocks: bindings of values at the root's end

  dropQ : List String → String HT.× Bind → Bool
  dropQ ov kv = not (elem (HT.fst kv) ov)

  drop-b : ∀ {σ₀} σ r u k b → BOK σ₀ σ k b → dropQ (lcOverlaps cfg (regName r)) (k HT., b) ≡ True
         → BOK σ₀ (setReg r u σ) k b
  drop-b σ r u k b B ps =
    bok (bk B) (bt B)
        (trans (bv B) (cong (λ z → just (mod2 (bits (regW (bReg b))) z))
                            (sym (write-other σ r u (regName (bReg b)) (subst (λ m → elem m (lcOverlaps cfg (regName r)) ≡ False) (bk B) (not-T ps))))))

  drop-ok : ∀ {σ₀ σ} env r u → EnvOK env σ₀ σ → EnvOK (dropK (lcOverlaps cfg (regName r)) env) σ₀ (setReg r u σ)
  drop-ok {σ = σ} env r u K k b i =
    drop-b σ r u k b (K k b (in-filter (dropQ (lcOverlaps cfg (regName r))) (k HT., b) env i))
           (in-filter-pass (dropQ (lcOverlaps cfg (regName r))) (k HT., b) env i)

  clean-set : ∀ {σ₀ σ} d r u → Clean d σ₀ σ → Clean (lcOverlaps cfg (regName r) ++ d) σ₀ (setReg r u σ)
  clean-set {σ = σ} d r u c = clean (λ n h →
    trans (write-other σ r u n (proj₁ (elem-++F n (lcOverlaps cfg (regName r)) d h))) (cl c n (proj₂ (elem-++F n (lcOverlaps cfg (regName r)) d h))))

  -- What the statements set is not live in L.
  NoLive : NameSet → List Stmt → Set
  NoLive L ss = ∀ r → In r (assignsOf ss) → ∀ n → n ∈N L → n ∉N lcOverlaps cfg (regName r)

  record RegRes (L : NameSet) (σ₀ σ : St) (env : Env) (d : List String) (σ′ : St) (es : List Event) : Set where
    constructor reg-res
    field
      r-env   : EnvOK env σ₀ σ′
      r-clean : Clean d σ₀ σ′
      r-mem   : SameMem σ′ σ₀
      r-ok    : Ok (regs σ′)
      r-quiet : es ≡ []
      r-live  : SameOn L σ σ′
  open RegRes public

  -- (the first write kept what is live)
  live-back : ∀ L {σ₀ σ′ es env d} σ r u → (∀ n → n ∈N L → n ∉N lcOverlaps cfg (regName r))
            → RegRes L σ₀ (setReg r u σ) env d σ′ es → RegRes L σ₀ σ env d σ′ es
  live-back L σ r u nr (reg-res e c m o q lv) =
    reg-res e c m o q (λ n t → trans (sym (write-other σ r u n (nr n t))) (lv n t))

  mutual
    setsR-ok : ∀ L {σ₀ σ σ′ es} env d ss {env′ d′} → setsR cfg env d ss ≡ HM.Just (env′ HT., d′) → AllCalls ss → Ok (regs σ)
             → EnvOK env σ₀ σ → Clean d σ₀ σ → SameMem σ σ₀ → NoLive L ss → Exec σ ss σ′ es → RegRes L σ₀ σ env′ d′ σ′ es
    setsR-ok L env d [] refl _ o K c hm nl xNil = reg-res K c hm o refl (λ _ _ → refl)
    setsR-ok L {σ = σ} env d (Assign r e ∷ ss) h (calls-∷ te cs) o K c hm nl (xCons (xAssign {v = u} eu f) xs) =
      setR-ok L env d r ss u o (f , range (mach F σ) te eu) K c hm (λ q i → nl q (in-there i)) (λ n t → nl r in-here n t)
              (if pureV e then substR MI env d e else HM.Nothing) (pure-new env d e K c hm eu (pureV e) refl) h cs xs
    setsR-ok L env d (Store _ _ ∷ _)     () _ _ _ _ _ _ _
    setsR-ok L env d (Ret ∷ _)           () _ _ _ _ _ _ _
    setsR-ok L env d (Call _ _ _ _ ∷ _)  () _ _ _ _ _ _ _
    setsR-ok L env d (Goto _ ∷ _)        () _ _ _ _ _ _ _
    setsR-ok L env d (IfGoto _ _ ∷ _)    () _ _ _ _ _ _ _
    setsR-ok L env d (Switch _ _ ∷ _)    () _ _ _ _ _ _ _
    setsR-ok L env d (Intrinsic _ ∷ _)   () _ _ _ _ _ _ _
    setsR-ok L env d (Comment _ ∷ _)     () _ _ _ _ _ _ _
    setsR-ok L env d (Todo _ _ ∷ _)      () _ _ _ _ _ _ _

    setR-ok : ∀ L {σ₀ σ σ′ es} env d r ss u {env′ d′} → Ok (regs σ) → (Fits r × u < 2 ^ bits (regW r))
            → EnvOK env σ₀ σ → Clean d σ₀ σ → SameMem σ σ₀ → NoLive L ss
            → (∀ n → n ∈N L → n ∉N lcOverlaps cfg (regName r))
            → (m : HM.Maybe Expr) → (∀ e′ → m ≡ HM.Just e′ → NewV σ₀ e′ u)
            → setR cfg env d r ss m ≡ HM.Just (env′ HT., d′) → AllCalls ss → Exec (setReg r u σ) ss σ′ es
            → RegRes L σ₀ σ env′ d′ σ′ es
    setR-ok L env d r ss u o lt K c hm nl nr HM.Nothing   nv () cs xs
    setR-ok L env d r ss u o lt K c hm nl nr (HM.Just e′) nv h  cs xs =
      setR-by L env d r ss u e′ o lt K c hm nl nr (nv e′ refl) (small e′ && eqW (widthOf e′) (regW r)) refl h cs xs

    setR-by : ∀ L {σ₀ σ σ′ es} env d r ss u e′ {env′ d′} → Ok (regs σ) → (Fits r × u < 2 ^ bits (regW r))
            → EnvOK env σ₀ σ → Clean d σ₀ σ → SameMem σ σ₀ → NoLive L ss
            → (∀ n → n ∈N L → n ∉N lcOverlaps cfg (regName r)) → NewV σ₀ e′ u
            → (b : Bool) → (small e′ && eqW (widthOf e′) (regW r)) ≡ b
            → (if b then setsR cfg (insertNM (regName r) (MkBind r e′) (dropK (lcOverlaps cfg (regName r)) env)) (lcOverlaps cfg (regName r) ++ d) ss
                    else HM.Nothing) ≡ HM.Just (env′ HT., d′)
            → AllCalls ss → Exec (setReg r u σ) ss σ′ es → RegRes L σ₀ σ env′ d′ σ′ es
    setR-by L env d r ss u e′ o lt K c hm nl nr nv False eb () cs xs
    setR-by L {σ = σ} env d r ss u e′ o lt K c hm nl nr nv True eb h cs xs =
      live-back L σ r u nr
        (setsR-ok L (insertNM (regName r) (MkBind r e′) (dropK (lcOverlaps cfg (regName r)) env)) (lcOverlaps cfg (regName r) ++ d) ss h cs
           (write-ok r u (regs σ) o)
           (ins-ok (dropK (lcOverlaps cfg (regName r)) env) (regName r) (MkBind r e′) (drop-ok env r u K)
                   (new-b σ r u e′ nv (&&-r (small e′) _ eb) o lt (trans (n-val nv) (sym (write-same σ r u o lt)))))
           (clean-set d r u c) hm nl xs)

  -- What setsR takes are assignments alone: none is cut.
  mutual
    sets-nocut : ∀ env d ss {p σ e} → setsR cfg env d ss ≡ HM.Just p → ExecCut σ ss e → ∀ {A : Set} → A
    sets-nocut env d (Assign r e ∷ ss) h (cHere ())
    sets-nocut env d (Assign r e ∷ ss) h (cThere x xs) = set-nocut env d r ss (if pureV e then substR MI env d e else HM.Nothing) h xs
    sets-nocut env d (Store _ _ ∷ _)     () c
    sets-nocut env d (Ret ∷ _)           () c
    sets-nocut env d (Call _ _ _ _ ∷ _)  () c
    sets-nocut env d (Goto _ ∷ _)        () c
    sets-nocut env d (IfGoto _ _ ∷ _)    () c
    sets-nocut env d (Switch _ _ ∷ _)    () c
    sets-nocut env d (Intrinsic _ ∷ _)   () c
    sets-nocut env d (Comment _ ∷ _)     () c
    sets-nocut env d (Todo _ _ ∷ _)      () c

    set-nocut : ∀ env d r ss (m : HM.Maybe Expr) {p σ e} → setR cfg env d r ss m ≡ HM.Just p → ExecCut σ ss e → ∀ {A : Set} → A
    set-nocut env d r ss HM.Nothing   () c
    set-nocut env d r ss (HM.Just e′) h  c = set-by-nocut env d r ss e′ (small e′ && eqW (widthOf e′) (regW r)) h c

    set-by-nocut : ∀ env d r ss e′ (b : Bool) {p σ e}
                 → (if b then setsR cfg (insertNM (regName r) (MkBind r e′) (dropK (lcOverlaps cfg (regName r)) env)) (lcOverlaps cfg (regName r) ++ d) ss
                         else HM.Nothing) ≡ HM.Just p
                 → ExecCut σ ss e → ∀ {A : Set} → A
    set-by-nocut env d r ss e′ False () c
    set-by-nocut env d r ss e′ True  h  c =
      sets-nocut (insertNM (regName r) (MkBind r e′) (dropK (lcOverlaps cfg (regName r)) env)) (lcOverlaps cfg (regName r) ++ d) ss h c
