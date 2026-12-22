-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- One statement of backBlock, sound (plan 0.16, section 3): from two
-- states that agree on what backBlock says is live before it, the
-- statement run in the first and what backBlock keeps of it run in the
-- second are seen the same, and end in states that agree on what was live
-- after it.
module Anamorph.Flow.Live.Step where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_)
open import Haskell.Prim using (magic)
open import Haskell.Prim.List using () renaming (_++_ to _++ʰ_)
open import Data.List.Base using (foldr) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (_>>=_; just)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ) renaming (_,_ to _,ᵖ_)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
open import Anamorph.IR.Typing using (bits; _∶_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Live.Sets
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws

module Steps (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wd Wd′ : World) where
  open RegFile RF
  open Run cfg F RF Wd
  module O = Run cfg F RF Wd′

  one : ∀ {σ s σ′ e} → O.Exec1 σ s σ′ e → O.Exec σ (s ∷ []) σ′ e
  one {σ} {s} {σ′} {e} x = subst (O.Exec σ (s ∷ []) σ′) (++-identityʳ e) (xCons x xNil)

  -- What the second state does: a run of what was kept, seen as the first
  -- was, to a state that agrees on L.
  record Out (σ₂ : St) (out : List Stmt) (e : List Event) (L : NameSet) (σ₁′ : St) : Set where
    constructor out-ok
    field
      σ₂′ : St
      run : O.Exec σ₂ out σ₂′ e
      agr : Agree cfg RF L σ₁′ σ₂′

  Sim : List Stmt → Stmt → NameSet → NameSet → Set
  Sim out s L′ L = ∀ {σ₁ σ₂ σ₁′ e} → Agree cfg RF L′ σ₁ σ₂ → Exec1 σ₁ s σ₁′ e → Out σ₂ out e L σ₁′

  -- -------------------------------------------------------------------------
  -- Values

  evalS-same : ∀ {σ₁ σ₂} (e : Expr) → SameOn (namesE e) σ₁ σ₂ → SameMem σ₁ σ₂ → evalS σ₁ e ≡ evalS σ₂ e
  evalS-same {σ₁} {σ₂} e h m = eval-same F σ₁ σ₂ m e h

  evalAll-same : ∀ {σ₁ σ₂} (es : List Expr) → SameOn (concatMap namesE es) σ₁ σ₂ → SameMem σ₁ σ₂ → evalAll σ₁ es ≡ evalAll σ₂ es
  evalAll-same []       h m = refl
  evalAll-same (e ∷ es) h m =
    cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs))
      (evalS-same e (λ n t → h n (∈-unionˡ n (namesE e) (concatMap namesE es) t)) m)
      (evalAll-same es (λ n t → h n (∈-unionʳ n (namesE e) (concatMap namesE es) t)) m)

  reads-same : ∀ {σ₁ σ₂} (es : List Expr) → Agree cfg RF (readsE cfg es) σ₁ σ₂ → SameOn (concatMap namesE es) σ₁ σ₂
  reads-same {σ₁} {σ₂} es a = expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (fromListN (concatMap namesE es)) (same a)

  one-names : ∀ (e : Expr) (n : String) → n ∈N namesE e → n ∈N concatMap namesE (e ∷ [])
  one-names e n t = ∈-unionˡ n (namesE e) [] t

  -- -------------------------------------------------------------------------
  -- A register write

  in-one′ : ∀ (q r : String) → q ≡ r ⊎ q ∈N [] → q ≡ r
  in-one′ q r (inj₁ e) = e

  in-one : ∀ (q r : String) → q ∈N (r ∷ []) → q ≡ r
  in-one q r t = in-one′ q r (∈-∷ q r [] t)

  kept-name : ∀ {σ₁ σ₂} (r : Reg) (v : Nat) (L K : NameSet) (n : String) → SameOn K σ₁ σ₂
            → n ∈N killAll cfg L (regName r ∷ []) ⊎ Killed cfg n (regName r ∷ [])
            → (∀ x → x ∈N killAll cfg L (regName r ∷ []) → x ∈N K)
            → write r v (regs σ₁) n ≡ write r v (regs σ₂) n
  kept-name {σ₁} {σ₂} r v L K n s (inj₁ k) sub = local r v (regs σ₁) (regs σ₂) n (s n (sub n k))
  kept-name {σ₁} {σ₂} r v L K n s (inj₂ (killedBy q hq hp)) sub =
    covers r v (regs σ₁) (regs σ₂) n (subst (λ z → n ∈N lcParts cfg z) (in-one q (regName r) hq) hp)

  kept-sim : ∀ (r : Reg) (e : Expr) (L : NameSet) → Sim (Assign r e ∷ []) (Assign r e) (unionN (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ []))) L
  kept-sim r e L {σ₁} {σ₂} a (xAssign {v = v} ev) =
    out-ok (setReg r v σ₂)
      (one (xAssign (trans (sym (evalS-same e (λ n t → reads-same (e ∷ []) (agree-sub cfg RF (λ x u → ∈-unionˡ x (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ [])) u) a) n (one-names e n t)) (mem a))) ev)))
      (agree (λ n t → kept-name {σ₁} {σ₂} r v L (unionN (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ []))) n (same a) (killAll-or cfg n L (regName r ∷ []) t) (λ x u → ∈-unionʳ x (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ [])) u))
             (mem a) (write-ok r v (regs σ₁) (ok₁ a)) (write-ok r v (regs σ₂) (ok₂ a)))

  dead-live : ∀ (L : NameSet) (r : Reg) (e : Expr) → deadSet cfg L r e ≡ True → anyLive L (lcOverlaps cfg (regName r)) ≡ False
  dead-live L r e d = not-T (fst (&&-T d))

  dead-sim : ∀ (r : Reg) (e : Expr) (L : NameSet) → deadSet cfg L r e ≡ True → Sim [] (Assign r e) L L
  dead-sim r e L d {σ₁} {σ₂} a (xAssign {v = v} ev) =
    out-ok σ₂ xNil
      (agree (λ n t → trans (frame r v (regs σ₁) n (anyLive-F L (lcOverlaps cfg (regName r)) n (dead-live L r e d) t)) (same a n t))
             (mem a) (write-ok r v (regs σ₁) (ok₁ a)) (ok₂ a))

  -- -------------------------------------------------------------------------
  -- Statements that read and change no register

  read-same : ∀ {σ₁ σ₂} (s : Stmt) (L : NameSet) → Agree cfg RF (unionN L (expandLive cfg (fromListN (stmtNames s)))) σ₁ σ₂ → SameOn (stmtNames s) σ₁ σ₂
  read-same {σ₁} {σ₂} s L a = expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (fromListN (stmtNames s)) (λ n t → same a n (∈-unionʳ n L (expandLive cfg (fromListN (stmtNames s))) t))

  store-sim : ∀ (a e : Expr) (L : NameSet) → Sim (Store a e ∷ []) (Store a e) (unionN L (expandLive cfg (fromListN (stmtNames (Store a e))))) L
  store-sim a e L {σ₁} {σ₂} ag (xStore {x = x} {v = v} ea ee) =
    out-ok (st (regs σ₂) (storeAt (bits (widthOf e)) x v (bytes σ₂)))
      (one (xStore (trans (sym (evalS-same a (λ n t → read-same (Store a e) L ag n (∈-unionˡ n (namesE a) _ t)) (mem ag))) ea)
                   (trans (sym (evalS-same e (λ n t → read-same (Store a e) L ag n (∈-unionʳ n (namesE a) _ (∈-unionˡ n (namesE e) [] t))) (mem ag))) ee)))
      (agree (λ n t → same ag n (∈-unionˡ n L _ t))
             (λ y → storeAt-same (bytes σ₁) (bytes σ₂) (mem ag) (bits (widthOf e)) x v y)
             (ok₁ ag) (ok₂ ag))

  comment-sim : ∀ (x : String) (L : NameSet) → Sim (Comment x ∷ []) (Comment x) (unionN L (expandLive cfg (fromListN (stmtNames (Comment x))))) L
  comment-sim x L {σ₁} {σ₂} a xComment = out-ok σ₂ (one xComment) (agree-sub cfg RF (λ n t → ∈-unionˡ n L _ t) a)

  intrinsic-sim : ∀ (x : String) (L : NameSet) → Sim (Intrinsic x ∷ []) (Intrinsic x) (unionN L (expandLive cfg (fromListN (stmtNames (Intrinsic x))))) L
  intrinsic-sim x L {σ₁} {σ₂} a xIntrinsic = out-ok σ₂ (one xIntrinsic) (agree-sub cfg RF (λ n t → ∈-unionˡ n L _ t) a)

  -- No step: nothing to show.
  ret-sim : ∀ (out : List Stmt) (L′ L : NameSet) → Sim out Ret L′ L
  ret-sim out L′ L a ()

  goto-sim : ∀ (g : Integer) (out : List Stmt) (L′ L : NameSet) → Sim out (Goto g) L′ L
  goto-sim g out L′ L a ()

  ifgoto-sim : ∀ (c : Expr) (g : Integer) (out : List Stmt) (L′ L : NameSet) → Sim out (IfGoto c g) L′ L
  ifgoto-sim c g out L′ L a ()

  switch-sim : ∀ (e : Expr) (ts : List Integer) (out : List Stmt) (L′ L : NameSet) → Sim out (Switch e ts) L′ L
  switch-sim e ts out L′ L a ()

  todo-sim : ∀ (x : String) (r : Reads) (out : List Stmt) (L′ L : NameSet) → Sim out (Todo x r) L′ L
  todo-sim x r out L′ L a ()

  -- -------------------------------------------------------------------------
  -- A call: where the function meets the world, what it is assumed to do

  resNames : List Res → List String
  resNames was = map (λ x → regName (resVar x)) was

  argNames : Expr → List Arg → List String
  argNames t args = concatMap namesE (t ∷ map argVal args)

  -- What a call may read: by the convention, its target, its arguments and
  -- the slots of its stack arguments; a helper with its own convention,
  -- what unknown code reads.
  callReads : Expr → Conv → List Arg → NameSet
  callReads t (Std ks) args = unionN (argNames t args) (lcCallRd cfg t)
  callReads t (Own ks) args = lcAll cfg

  -- What a call changes all of, from what it reads alone: by the
  -- convention, the caller-save registers (but those it keeps) and their
  -- parts.
  data CallKills : Conv → String → Set where
    kills-std : ∀ {ks n} → Killed cfg n (lcClobbers cfg (Std ks)) → CallKills (Std ks) n

  -- What a call done in the input's world from σ₁ gives, done in the
  -- output's from σ₂.
  record CallGives (c : Conv) (was : List Res) (σ₁ σ₂ σ₁′ σ₂′ : St) : Set where
    constructor gives-ok
    field
      g-mem  : SameMem σ₁′ σ₂′
      g-ok₁  : Ok (regs σ₁′)
      g-ok₂  : Ok (regs σ₂′)
      g-regs : ∀ n → n ∈N resNames was ⊎ CallKills c n ⊎ regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
  open CallGives public

  -- The premise, of each call: from states that agree on what it reads (and
  -- memory), a call done in the input's world is done in the output's, the
  -- same seen, and what it gives (each register, and memory) agrees, but a
  -- register it changes all of (or gives as a result) where it did not
  -- before; a cut inside it is too. Of the function its target names, where
  -- the target is read.
  record CallSpec (t : Expr) (c : Conv) (args : List Arg) (was : List Res) : Set where
    field
      sees  : ∀ n → n ∈N argNames t args → n ∈N callReads t c args
      stepC : ∀ {tv avs σ₁ σ₂ σ₁′ ev} → evalS σ₁ t ≡ just tv → SameOn (callReads t c args) σ₁ σ₂ → SameMem σ₁ σ₂
            → Ok (regs σ₁) → Ok (regs σ₂) → done Wd tv (map argReg args) avs c σ₁ σ₁′ ev
            → Σ St (λ σ₂′ → done Wd′ tv (map argReg args) avs c σ₂ σ₂′ ev × CallGives c was σ₁ σ₂ σ₁′ σ₂′)
      cutC  : ∀ {tv avs σ₁ σ₂ ev} → evalS σ₁ t ≡ just tv → SameOn (callReads t c args) σ₁ σ₂ → SameMem σ₁ σ₂
            → Ok (regs σ₁) → Ok (regs σ₂) → cut Wd tv (map argReg args) avs c σ₁ ev → cut Wd′ tv (map argReg args) avs c σ₂ ev
  open CallSpec public

  -- A call keeps the input's register file's states.
  call-ok2 : ∀ {c was σ σ′ tv gs avs ev} → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ σ₂′ ev × CallGives c was σ σ σ′ σ₂′) → Ok (regs σ′)
  call-ok2 (σ₂′ ,ᵖ (d₂ , G)) = g-ok₁ G

  call-ok : ∀ {t c args was tv avs σ σ′ ev} → CallSpec t c args was → evalS σ t ≡ just tv → Ok (regs σ)
          → done Wd tv (map argReg args) avs c σ σ′ ev → Ok (regs σ′)
  call-ok cs et o d = call-ok2 (stepC cs et (λ _ _ → refl) (λ _ → refl) o o d)

  -- By the convention, what it sees it reads.
  std-sees : ∀ (t : Expr) (ks : List Reg) (args : List Arg) (n : String) → n ∈N argNames t args → n ∈N callReads t (Std ks) args
  std-sees t ks args n h = ∈-unionˡ n (argNames t args) (lcCallRd cfg t) h

  newRes : Expr → List Res → NameSet → List Res
  newRes t was L = map (λ r → MkRes r r) (lcResults cfg t L) ++ʰ filter (keptRes cfg L) was

  afterCall : List Res → NameSet → NameSet
  afterCall was L = differenceN L (fromListN (resNames was))

  -- What is live after a call: a result it gives, or still live before it.
  after-or′ : ∀ (was : List Res) (L : NameSet) (n : String) → n ∈N L → memberN n (resNames was) ≡ True ⊎ memberN n (resNames was) ≡ False
            → n ∈N resNames was ⊎ n ∈N afterCall was L
  after-or′ was L n t (inj₁ r) = inj₁ r
  after-or′ was L n t (inj₂ f) = inj₂ (∈-difference-I n L (resNames was) t f)

  after-or : ∀ (was : List Res) (L : NameSet) (n : String) → n ∈N L → n ∈N resNames was ⊎ n ∈N afterCall was L
  after-or was L n t = after-or′ was L n t (bool (memberN n (resNames was)))

  -- The target and arguments evaluate alike, so the call is seen alike.
  call-exec : ∀ {σ₁ σ₂ σ₂′ tv avs ev} (t : Expr) (c : Conv) (args : List Arg) (was res : List Res) → SameOn (argNames t args) σ₁ σ₂ → SameMem σ₁ σ₂
            → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs → done Wd′ tv (map argReg args) avs c σ₂ σ₂′ ev
            → O.Exec1 σ₂ (Call t c args res) σ₂′ ev
  call-exec t c args was res h m et ea d =
    xCall (trans (sym (evalS-same t (λ n u → h n (∈-unionˡ n (namesE t) _ u)) m)) et)
          (trans (sym (evalAll-same (map argVal args) (λ n u → h n (∈-unionʳ n (namesE t) _ u)) m)) ea) d

  -- The call cut inside, seen alike.
  call-cut : ∀ {σ₁ σ₂ tv avs ev} (t : Expr) (c : Conv) (args : List Arg) (res : List Res) → SameOn (argNames t args) σ₁ σ₂ → SameMem σ₁ σ₂
           → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs → cut Wd′ tv (map argReg args) avs c σ₂ ev
           → O.Cut1 σ₂ (Call t c args res) ev
  call-cut t c args res h m et ea k =
    xCallCut (trans (sym (evalS-same t (λ n u → h n (∈-unionˡ n (namesE t) _ u)) m)) et)
             (trans (sym (evalAll-same (map argVal args) (λ n u → h n (∈-unionʳ n (namesE t) _ u)) m)) ea) k

  -- A call's step, from what its premise gives.
  call-out : ∀ {σ₁ σ₂ σ₁′ tv avs ev L} (t : Expr) (c : Conv) (args : List Arg) (was res : List Res)
           → SameOn (argNames t args) σ₁ σ₂ → SameMem σ₁ σ₂ → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs
           → (∀ n → n ∈N L → n ∈N resNames was ⊎ CallKills c n ⊎ regs σ₁ n ≡ regs σ₂ n)
           → Σ St (λ σ₂′ → done Wd′ tv (map argReg args) avs c σ₂ σ₂′ ev × CallGives c was σ₁ σ₂ σ₁′ σ₂′)
           → Out σ₂ (Call t c args res ∷ []) ev L σ₁′
  call-out t c args was res h m et ea nm (σ₂′ ,ᵖ (d , g)) =
    out-ok σ₂′ (one (call-exec t c args was res h m et ea d))
      (agree (λ n u → g-regs g n (nm n u)) (g-mem g) (g-ok₁ g) (g-ok₂ g))

  -- By the convention
  module _ (t : Expr) (ks : List Reg) (args : List Arg) (was : List Res) (L : NameSet) where
    private
      K = killAll cfg (afterCall was L) (lcClobbers cfg (Std ks))
      R = readsE cfg (t ∷ map argVal args)
      C = expandLive cfg (lcCallRd cfg t)
      L′ = callBefore cfg (Std ks) (afterCall was L) t args

    std-K : ∀ n → n ∈N K → n ∈N L′
    std-K n u = ∈-unionˡ n K _ u

    std-R : ∀ n → n ∈N R → n ∈N L′
    std-R n u = ∈-unionʳ n K _ (∈-unionˡ n R _ u)

    std-C : ∀ n → n ∈N C → n ∈N L′
    std-C n u = ∈-unionʳ n K _ (∈-unionʳ n R _ (∈-unionˡ n C [] u))

    std-reads′ : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
               → n ∈N argNames t args ⊎ n ∈N lcCallRd cfg t → regs σ₁ n ≡ regs σ₂ n
    std-reads′ {σ₁} {σ₂} a n (inj₁ v) = reads-same (t ∷ map argVal args) (agree-sub cfg RF std-R a) n v
    std-reads′ {σ₁} {σ₂} a n (inj₂ v) =
      expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (lcCallRd cfg t) (λ x w → same a x (std-C x w)) n v

    std-reads : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → SameOn (callReads t (Std ks) args) σ₁ σ₂
    std-reads a n u = std-reads′ a n (∈-union n (argNames t args) (lcCallRd cfg t) u)

    std-name′ : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
              → n ∈N K ⊎ Killed cfg n (lcClobbers cfg (Std ks))
              → n ∈N resNames was ⊎ CallKills (Std ks) n ⊎ regs σ₁ n ≡ regs σ₂ n
    std-name′ a n (inj₁ k)  = inj₂ (inj₂ (same a n (std-K n k)))
    std-name′ a n (inj₂ kd) = inj₂ (inj₁ (kills-std kd))

    std-name : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
             → n ∈N resNames was ⊎ n ∈N afterCall was L
             → n ∈N resNames was ⊎ CallKills (Std ks) n ⊎ regs σ₁ n ≡ regs σ₂ n
    std-name a n (inj₁ r)  = inj₁ r
    std-name a n (inj₂ af) = std-name′ a n (killAll-or cfg n (afterCall was L) (lcClobbers cfg (Std ks)) af)

    std-call-sim : CallSpec t (Std ks) args was
                 → Sim (Call t (Std ks) args (newRes t was L) ∷ []) (Call t (Std ks) args was) L′ L
    std-call-sim cs {σ₁} {σ₂} a (xCall et ea d) =
      call-out t (Std ks) args was (newRes t was L) (λ n u → std-reads a n (sees cs n u)) (mem a) et ea
        (λ n u → std-name a n (after-or was L n u))
        (stepC cs et (std-reads a) (mem a) (ok₁ a) (ok₂ a) d)

    std-call-cut : CallSpec t (Std ks) args was → ∀ {σ₁ σ₂ e} → Agree cfg RF L′ σ₁ σ₂ → Cut1 σ₁ (Call t (Std ks) args was) e
                 → O.Cut1 σ₂ (Call t (Std ks) args (newRes t was L)) e
    std-call-cut cs a (xCallCut et ea k) =
      call-cut t (Std ks) args (newRes t was L) (λ n u → std-reads a n (sees cs n u)) (mem a) et ea
        (cutC cs et (std-reads a) (mem a) (ok₁ a) (ok₂ a) k)

  -- With a convention of its own
  module _ (t : Expr) (ks : List Reg) (args : List Arg) (was : List Res) (L : NameSet) where
    private
      L′ = callBefore cfg (Own ks) (afterCall was L) t args

    own-reads : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → SameOn (callReads t (Own ks) args) σ₁ σ₂
    own-reads {σ₁} {σ₂} a = expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (lcAll cfg)
                              (λ x w → same a x (∈-unionʳ x (afterCall was L) _ w))

    own-name : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
             → n ∈N resNames was ⊎ n ∈N afterCall was L
             → n ∈N resNames was ⊎ CallKills (Own ks) n ⊎ regs σ₁ n ≡ regs σ₂ n
    own-name a n (inj₁ r)  = inj₁ r
    own-name a n (inj₂ af) = inj₂ (inj₂ (same a n (∈-unionˡ n (afterCall was L) _ af)))

    own-call-sim : CallSpec t (Own ks) args was
                 → Sim (Call t (Own ks) args (newRes t was L) ∷ []) (Call t (Own ks) args was) L′ L
    own-call-sim cs {σ₁} {σ₂} a (xCall et ea d) =
      call-out t (Own ks) args was (newRes t was L) (λ n u → own-reads a n (sees cs n u)) (mem a) et ea
        (λ n u → own-name a n (after-or was L n u))
        (stepC cs et (own-reads a) (mem a) (ok₁ a) (ok₂ a) d)

    own-call-cut : CallSpec t (Own ks) args was → ∀ {σ₁ σ₂ e} → Agree cfg RF L′ σ₁ σ₂ → Cut1 σ₁ (Call t (Own ks) args was) e
                 → O.Cut1 σ₂ (Call t (Own ks) args (newRes t was L)) e
    own-call-cut cs a (xCallCut et ea k) =
      call-cut t (Own ks) args (newRes t was L) (λ n u → own-reads a n (sees cs n u)) (mem a) et ea
        (cutC cs et (own-reads a) (mem a) (ok₁ a) (ok₂ a) k)

  -- -------------------------------------------------------------------------
  -- Every statement, and a list of them

  -- The premises of the statements: what each call reads and changes, and
  -- each register write well typed.
  CallsOK : Stmt → Set
  CallsOK (Call t c args was) = CallSpec t c args was
  CallsOK (Assign r e)        = e ∶ regW r
  CallsOK (Store _ _)         = ⊤
  CallsOK Ret                 = ⊤
  CallsOK (Goto _)            = ⊤
  CallsOK (IfGoto _ _)        = ⊤
  CallsOK (Switch _ _)        = ⊤
  CallsOK (Intrinsic _)       = ⊤
  CallsOK (Comment _)         = ⊤
  CallsOK (Todo _ _)          = ⊤

  data AllCalls : List Stmt → Set where
    calls-[] : AllCalls []
    calls-∷  : ∀ {s ss} → CallsOK s → AllCalls ss → AllCalls (s ∷ ss)

  record PartsRun (r : Reg) (e : Expr) (L : NameSet) (ss : List Stmt) (σ : St) (v : Nat) : Set where
    constructor parts-run
    field
      σ″    : St
      prun  : Exec σ ss σ″ []
      psame : SameOn L (setReg r v σ) σ″
      pmem  : SameMem (setReg r v σ) σ″
      pok   : Ok (regs σ″)

  -- What the parts of a register written whole are to meet (proved in
  -- Anamorph.Flow.Live.Parts): written one after another, they give what
  -- the whole write gives, on what is live after it.
  PartsEquiv : Set
  PartsEquiv = ∀ r e L ss σ v → e ∶ regW r → usedParts cfg r e L ≡ Just ss → Ok (regs σ) → evalS σ e ≡ just v
             → PartsRun r e L ss σ v
