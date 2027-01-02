-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- One statement of backBlock, sound: from two
-- states that agree on what backBlock says is live before it, the
-- statement run in the first and what backBlock keeps of it run in the
-- second are seen the same, and end in states that agree on what was live
-- after it.
module Anamorph.Flow.Live.Step where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_)
open import Haskell.Prim using (magic)
open import Haskell.Prim.List using () renaming (_++_ to _++ʰ_)
open import Data.List.Base using (foldr) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (_>>=_; just)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.Flow.Sem.Params using (params-same-on)
open import Data.Product.Base using (Σ) renaming (_,_ to _,ᵖ_)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
open import Haskell.Data.Maybe using (isNothing)
open import Data.Integer.Base using () renaming (+_ to ℤ+_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Sets
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (storeAt-same)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws

module Steps (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) where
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
  kept-sim r e L {σ₁} {σ₂} a (xAssign {v = v} ev f) =
    out-ok (setReg r v σ₂)
      (one (xAssign (trans (sym (evalS-same e (λ n t → reads-same (e ∷ []) (agree-sub cfg RF (λ x u → ∈-unionˡ x (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ [])) u) a) n (one-names e n t)) (mem a))) ev) f))
      (agree (λ n t → kept-name {σ₁} {σ₂} r v L (unionN (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ []))) n (same a) (killAll-or cfg n L (regName r ∷ []) t) (λ x u → ∈-unionʳ x (readsE cfg (e ∷ [])) (killAll cfg L (regName r ∷ [])) u))
             (mem a) (write-ok r v (regs σ₁) (ok₁ a)) (write-ok r v (regs σ₂) (ok₂ a)))

  dead-live : ∀ (L : NameSet) (r : Reg) (e : Expr) → deadSet cfg L r e ≡ True → anyLive L (lcOverlaps cfg (regName r)) ≡ False
  dead-live L r e d = not-T (fst (&&-T d))

  dead-sim : ∀ (r : Reg) (e : Expr) (L : NameSet) → deadSet cfg L r e ≡ True → Sim [] (Assign r e) L L
  dead-sim r e L d {σ₁} {σ₂} a (xAssign {v = v} ev _) =
    out-ok σ₂ xNil
      (agree (λ n t → trans (frame r v (regs σ₁) n (anyLive-F L (lcOverlaps cfg (regName r)) n (dead-live L r e d) t)) (same a n t))
             (mem a) (write-ok r v (regs σ₁) (ok₁ a)) (ok₂ a))

  -- -------------------------------------------------------------------------
  -- Statements that read and change no register

  read-same : ∀ {σ₁ σ₂} (s : Stmt) (L : NameSet) → Agree cfg RF (unionN L (expandLive cfg (fromListN (stmtNames s)))) σ₁ σ₂ → SameOn (stmtNames s) σ₁ σ₂
  read-same {σ₁} {σ₂} s L a = expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (fromListN (stmtNames s)) (λ n t → same a n (∈-unionʳ n L (expandLive cfg (fromListN (stmtNames s))) t))

  store-sim : ∀ (a e : Expr) (L : NameSet) → Sim (Store a e ∷ []) (Store a e) (unionN L (expandLive cfg (fromListN (stmtNames (Store a e))))) L
  store-sim a e L {σ₁} {σ₂} ag (xStore {x = x} {v = v} ea ee) =
    out-ok (st (regs σ₂) (storeAt cp (bits (widthOf e)) x v (bytes σ₂)))
      (one (xStore (trans (sym (evalS-same a (λ n t → read-same (Store a e) L ag n (∈-unionˡ n (namesE a) _ t)) (mem ag))) ea)
                   (trans (sym (evalS-same e (λ n t → read-same (Store a e) L ag n (∈-unionʳ n (namesE a) _ (∈-unionˡ n (namesE e) [] t))) (mem ag))) ee)))
      (agree (λ n t → same ag n (∈-unionˡ n L _ t))
             (λ y → storeAt-same cp (bytes σ₁) (bytes σ₂) (mem ag) (bits (widthOf e)) x v y)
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

  resRegs : List Res → List String
  resRegs was = map (λ x → regName (resReg x)) was

  -- A result giving a register to itself comes before any result giving a
  -- variable that overlaps that register another's value (the results are
  -- set in turn: so it gives back what the callee left).
  SelfFirst : List Res → Set
  SelfFirst []       = ⊤
  SelfFirst (y ∷ ys) = (selfRes y ≡ False → ∀ x → In x ys → selfRes x ≡ True → regName (resReg x) ∉N lcOverlaps cfg (regName (resVar y)))
                     × SelfFirst ys

  -- What a call's results must be, for backBlock to set those it keeps
  -- after its own: each variable among its own overlaps and parts (as the
  -- register model has every register), and SelfFirst.
  record ResFacts (was : List Res) : Set where
    field
      rf-ov    : ∀ x → In x was → regName (resVar x) ∈N lcOverlaps cfg (regName (resVar x))
      rf-part  : ∀ x → In x was → regName (resVar x) ∈N lcParts cfg (regName (resVar x))
      rf-order : SelfFirst was
      rf-fit   : ∀ x → In x was → Fits (resVar x)
  open ResFacts public

  argNames : Expr → List Arg → List String
  argNames t args = concatMap namesE (t ∷ map argVal args)

  -- What a call may read: by the convention, its target, its arguments and
  -- the slots of its stack arguments; a helper with its own convention,
  -- its target and arguments and what unknown code reads.
  callReads : Expr → Conv → List Arg → NameSet
  callReads t (Std ks) args = unionN (argNames t args) (callExtra cfg t args)
  callReads t (Own ks) args = unionN (argNames t args) (unionN (lcAll cfg) (paramsRd cfg t args))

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
      g-regs : ∀ n → n ∈N resRegs was ⊎ CallKills c n ⊎ regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
  open CallGives public

  -- The premise, of each call: from states that agree on what it reads (and
  -- memory), a call done in the input's world is done in the output's, the
  -- same seen, and what it gives (each register, and memory) agrees, but a
  -- register it changes all of (or gives as a result) where it did not
  -- before; a cut inside it is too. Of the function its target names, where
  -- the target is read. Its results' laws.
  record CallSpec (t : Expr) (c : Conv) (args : List Arg) (was : List Res) : Set where
    field
      sees  : ∀ n → n ∈N argNames t args → n ∈N callReads t c args
      resFacts : ResFacts was
      stepC : ∀ {tv gs vs σ₁ σ₂ σ₁′ ev} → evalS σ₁ t ≡ just tv → SameOn (callReads t c args) σ₁ σ₂ → SameMem σ₁ σ₂
            → Ok (regs σ₁) → Ok (regs σ₂) → done Wd tv gs vs c σ₁ σ₁′ ev
            → Σ St (λ σ₂′ → done Wd′ tv gs vs c σ₂ σ₂′ ev × CallGives c was σ₁ σ₂ σ₁′ σ₂′)
      cutC  : ∀ {tv gs vs σ₁ σ₂ ev} → evalS σ₁ t ≡ just tv → SameOn (callReads t c args) σ₁ σ₂ → SameMem σ₁ σ₂
            → Ok (regs σ₁) → Ok (regs σ₂) → cut Wd tv gs vs c σ₁ ev → cut Wd′ tv gs vs c σ₂ ev
  open CallSpec public

  -- A call keeps the input's register file's states.
  call-ok2 : ∀ {c was σ σ′ tv gs avs ev} → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ σ₂′ ev × CallGives c was σ σ σ′ σ₂′) → Ok (regs σ′)
  call-ok2 (σ₂′ ,ᵖ (d₂ , G)) = g-ok₁ G

  call-ok : ∀ {t c args was tv gs vs σ σ′ ev} → CallSpec t c args was → evalS σ t ≡ just tv → Ok (regs σ)
          → done Wd tv gs vs c σ σ′ ev → Ok (regs σ′)
  call-ok cs et o d = call-ok2 (stepC cs et (λ _ _ → refl) (λ _ → refl) o o d)

  -- By the convention, what it sees it reads.
  std-sees : ∀ (t : Expr) (ks : List Reg) (args : List Arg) (n : String) → n ∈N argNames t args → n ∈N callReads t (Std ks) args
  std-sees t ks args n h = ∈-unionˡ n (argNames t args) (callExtra cfg t args) h

  newRes : Expr → List Res → NameSet → List Res
  newRes t was L = map (λ r → MkRes r r) (lcResults cfg t L) ++ʰ filter (keptRes cfg L) was

  liveAfter : List Res → NameSet → NameSet
  liveAfter was L = differenceN L (fromListN (resNames was))

  -- What is live after a call: a result it gives, or still live before it.
  after-or′ : ∀ (was : List Res) (L : NameSet) (n : String) → n ∈N L → memberN n (resNames was) ≡ True ⊎ memberN n (resNames was) ≡ False
            → n ∈N resNames was ⊎ n ∈N liveAfter was L
  after-or′ was L n t (inj₁ r) = inj₁ r
  after-or′ was L n t (inj₂ f) = inj₂ (∈-difference-I n L (resNames was) t f)

  after-or : ∀ (was : List Res) (L : NameSet) (n : String) → n ∈N L → n ∈N resNames was ⊎ n ∈N liveAfter was L
  after-or was L n t = after-or′ was L n t (bool (memberN n (resNames was)))

  -- -------------------------------------------------------------------------
  -- The results set after a call: the input's, and what backBlock keeps
  -- (the configuration's results, each a register given to itself, then
  -- the input's it keeps) agree on what is live after it.

  if-T′ : ∀ {A : Set} {g : Bool} {x y : A} → g ≡ True → (if g then x else y) ≡ x
  if-T′ {g = True} _ = refl

  if-F′ : ∀ {A : Set} {g : Bool} {x y : A} → g ≡ False → (if g then x else y) ≡ y
  if-F′ {g = False} _ = refl

  filter-T : ∀ (q : Res → Bool) x ys → q x ≡ True → filter q (x ∷ ys) ≡ x ∷ filter q ys
  filter-T q x ys e = if-T′ e

  filter-F : ∀ (q : Res → Bool) x ys → q x ≡ False → filter q (x ∷ ys) ≡ filter q ys
  filter-F q x ys e = if-F′ e

  ||-True : ∀ b → (b || True) ≡ True
  ||-True True  = refl
  ||-True False = refl

  self-name : ∀ x → selfRes x ≡ True → regName (resReg x) ≡ regName (resVar x)
  self-name x e = eqS (regName (resReg x)) (regName (resVar x)) (&&-l (regName (resReg x) == regName (resVar x)) _ e)

  self-w : ∀ x → selfRes x ≡ True → regW (resReg x) ≡ regW (resVar x)
  self-w x e = eqW-sound (regW (resReg x)) (regW (resVar x)) (&&-r (regName (resReg x) == regName (resVar x)) _ e)

  -- A result it does not keep, not giving a register to itself: its
  -- variable overlaps nothing live.
  dead-of : ∀ (L : NameSet) x → selfRes x ≡ False → keptRes cfg L x ≡ False → anyLive L (lcOverlaps cfg (regName (resVar x))) ≡ False
  dead-of L x es ek =
    trans (sym (cong (λ b → b && anyLive L (lcOverlaps cfg (regName (resVar x))))
                     (trans (cong (λ s′ → isNothing (lcRegAt cfg (regName (resReg x))) || not s′) es)
                            (||-True (isNothing (lcRegAt cfg (regName (resReg x))))))))
          ek

  in-resRegs : ∀ x (was : List Res) → In x was → regName (resReg x) ∈N resRegs was
  in-resRegs x (y ∷ ys) in-here      = ∈-here (regName (resReg x)) (resRegs ys)
  in-resRegs x (y ∷ ys) (in-there i) = ∈-there (regName (resReg x)) (regName (resReg y)) (resRegs ys) (in-resRegs x ys i)

  -- Each result giving a register to itself, of a state where it holds
  -- what the callee left in it.
  SelfInv : St → List Res → St → Set
  SelfInv σc rs σ = ∀ x → In x rs → selfRes x ≡ True → mod2 (bits (regW (resVar x))) (regs σ (regName (resVar x))) ≡ resVal σc x

  Apart : List Res → Set
  Apart rs = SelfFirst rs

  ap-head : ∀ x xs → Apart (x ∷ xs) → selfRes x ≡ False → ∀ z → In z xs → selfRes z ≡ True → regName (resReg z) ∉N lcOverlaps cfg (regName (resVar x))
  ap-head x xs (h , _) = h

  self-init : ∀ σc rs → SelfInv σc rs σc
  self-init σc rs x i e =
    sym (trans (cong₂ (λ w m → mod2 (bits (regW (resVar x))) (ℤ+ mod2 (bits w) (regs σc m))) (self-w x e) (self-name x e))
               (mod2-mod2 (bits (regW (resVar x))) (regs σc (regName (resVar x)))))

  -- Set after the callee left σ: the register given to itself, as it was.
  self-nop : ∀ σc σ x n → Ok (regs σ) → Fits (resVar x) → mod2 (bits (regW (resVar x))) (regs σ (regName (resVar x))) ≡ resVal σc x
           → write (resVar x) (resVal σc x) (regs σ) n ≡ regs σ n
  self-nop σc σ x n o f p = write-self (resVar x) (regs σ) (resVal σc x) n o f p

  ap-tail : ∀ x xs → Apart (x ∷ xs) → Apart xs
  ap-tail x xs (_ , t) = t

  inv-step′ : ∀ σc x xs σ → Ok (regs σ) → Fits (resVar x) → SelfInv σc (x ∷ xs) σ → Apart (x ∷ xs) → selfRes x ≡ True ⊎ selfRes x ≡ False
            → SelfInv σc xs (st (write (resVar x) (resVal σc x) (regs σ)) (bytes σ))
  inv-step′ σc x xs σ o f inv ap (inj₁ sx) z i ez =
    trans (cong (mod2 (bits (regW (resVar z)))) (self-nop σc σ x (regName (resVar z)) o f (inv x in-here sx))) (inv z (in-there i) ez)
  inv-step′ σc x xs σ o f inv ap (inj₂ sx) z i ez =
    trans (cong (mod2 (bits (regW (resVar z))))
                (frame (resVar x) (resVal σc x) (regs σ) (regName (resVar z))
                       (subst (λ m → m ∉N lcOverlaps cfg (regName (resVar x))) (self-name z ez) (ap-head x xs ap sx z i ez))))
          (inv z (in-there i) ez)

  inv-step : ∀ σc x xs σ → Ok (regs σ) → Fits (resVar x) → SelfInv σc (x ∷ xs) σ → Apart (x ∷ xs)
           → SelfInv σc xs (st (write (resVar x) (resVal σc x) (regs σ)) (bytes σ))
  inv-step σc x xs σ o f inv ap = inv-step′ σc x xs σ o f inv ap (bool (selfRes x))

  -- Of one name live after the call.
  module ResAt (L : NameSet) (σc₁ σc₂ : St) (n : String) (nL : n ∈N L) where
    HR : List Res → Set
    HR rs = ∀ x → In x rs → regs σc₁ (regName (resReg x)) ≡ regs σc₂ (regName (resReg x))

    Parts : List Res → Set
    Parts rs = ∀ x → In x rs → regName (resVar x) ∈N lcParts cfg (regName (resVar x))

    Start : List Res → St → St → Set
    Start rs σ τ = regs σ n ≡ regs τ n ⊎ n ∈N resNames (filter (keptRes cfg L) rs)

    Goal : List Res → St → St → Set
    Goal rs σ τ = regs (putRes σc₁ rs σ) n ≡ regs (putRes σc₂ (filter (keptRes cfg L) rs) τ) n

    -- both written: alike, from alike
    both : ∀ x σ τ → HR (x ∷ []) → regs σ n ≡ regs τ n
         → write (resVar x) (resVal σc₁ x) (regs σ) n ≡ write (resVar x) (resVal σc₂ x) (regs τ) n
    both x σ τ hr h =
      trans (local (resVar x) (resVal σc₁ x) (regs σ) (regs τ) n h)
            (cong (λ v → write (resVar x) v (regs τ) n) (resVal-eq σc₁ σc₂ x (hr x in-here)))

    -- both written, the variable the name: alike, whatever was there
    cov : ∀ x σ τ → HR (x ∷ []) → Parts (x ∷ []) → n ≡ regName (resVar x)
        → write (resVar x) (resVal σc₁ x) (regs σ) n ≡ write (resVar x) (resVal σc₂ x) (regs τ) n
    cov x σ τ hr hp e =
      trans (covers (resVar x) (resVal σc₁ x) (regs σ) (regs τ) n (subst (λ m → m ∈N lcParts cfg (regName (resVar x))) (sym e) (hp x in-here)))
            (cong (λ v → write (resVar x) v (regs τ) n) (resVal-eq σc₁ σc₂ x (hr x in-here)))

    kept-start2 : ∀ x xs σ τ → HR (x ∷ []) → Parts (x ∷ [])
                → n ≡ regName (resVar x) ⊎ n ∈N resNames (filter (keptRes cfg L) xs)
                → Start xs (st (write (resVar x) (resVal σc₁ x) (regs σ)) (bytes σ)) (st (write (resVar x) (resVal σc₂ x) (regs τ)) (bytes τ))
    kept-start2 x xs σ τ hr hp (inj₁ e) = inj₁ (cov x σ τ hr hp e)
    kept-start2 x xs σ τ hr hp (inj₂ m) = inj₂ m

    kept-start : ∀ x xs σ τ → HR (x ∷ []) → Parts (x ∷ [])
               → regs σ n ≡ regs τ n ⊎ n ∈N (regName (resVar x) ∷ resNames (filter (keptRes cfg L) xs))
               → Start xs (st (write (resVar x) (resVal σc₁ x) (regs σ)) (bytes σ)) (st (write (resVar x) (resVal σc₂ x) (regs τ)) (bytes τ))
    kept-start x xs σ τ hr hp (inj₁ h) = inj₁ (both x σ τ hr h)
    kept-start x xs σ τ hr hp (inj₂ m) = kept-start2 x xs σ τ hr hp (∈-∷ n (regName (resVar x)) (resNames (filter (keptRes cfg L) xs)) m)

    -- not kept: the name as it was
    gone-n : ∀ x xs σ → Ok (regs σ) → Fits (resVar x) → SelfInv σc₁ (x ∷ xs) σ → keptRes cfg L x ≡ False → selfRes x ≡ True ⊎ selfRes x ≡ False
           → write (resVar x) (resVal σc₁ x) (regs σ) n ≡ regs σ n
    gone-n x xs σ o f inv ek (inj₁ sx) = self-nop σc₁ σ x n o f (inv x in-here sx)
    gone-n x xs σ o f inv ek (inj₂ sx) =
      frame (resVar x) (resVal σc₁ x) (regs σ) n (anyLive-F L (lcOverlaps cfg (regName (resVar x))) n (dead-of L x sx ek) nL)

    gone-start : ∀ x xs σ τ → write (resVar x) (resVal σc₁ x) (regs σ) n ≡ regs σ n
               → regs σ n ≡ regs τ n ⊎ n ∈N resNames (filter (keptRes cfg L) xs)
               → Start xs (st (write (resVar x) (resVal σc₁ x) (regs σ)) (bytes σ)) τ
    gone-start x xs σ τ g (inj₁ h) = inj₁ (trans g h)
    gone-start x xs σ τ g (inj₂ m) = inj₂ m

    hr-tail : ∀ x xs → HR (x ∷ xs) → HR xs
    hr-tail x xs hr y i = hr y (in-there i)

    hr-head : ∀ x xs → HR (x ∷ xs) → HR (x ∷ [])
    hr-head x xs hr y in-here = hr y in-here

    hp-tail : ∀ x xs → Parts (x ∷ xs) → Parts xs
    hp-tail x xs hp y i = hp y (in-there i)

    hp-head : ∀ x xs → Parts (x ∷ xs) → Parts (x ∷ [])
    hp-head x xs hp y in-here = hp y in-here

    mutual
      core : ∀ rs σ τ → HR rs → Parts rs → Apart rs → (∀ y → In y rs → Fits (resVar y)) → Ok (regs σ) → SelfInv σc₁ rs σ → Start rs σ τ → Goal rs σ τ
      core []       σ τ hr hp ap fs o inv (inj₁ h) = h
      core (x ∷ xs) σ τ hr hp ap fs o inv s₀       = core-k x xs σ τ hr hp ap fs o inv s₀ (bool (keptRes cfg L x))

      core-k : ∀ x xs σ τ → HR (x ∷ xs) → Parts (x ∷ xs) → Apart (x ∷ xs) → (∀ y → In y (x ∷ xs) → Fits (resVar y)) → Ok (regs σ) → SelfInv σc₁ (x ∷ xs) σ
             → Start (x ∷ xs) σ τ → keptRes cfg L x ≡ True ⊎ keptRes cfg L x ≡ False → Goal (x ∷ xs) σ τ
      core-k x xs σ τ hr hp ap fs o inv s₀ (inj₁ ek) =
        subst (λ l → regs (putRes σc₁ (x ∷ xs) σ) n ≡ regs (putRes σc₂ l τ) n) (sym (filter-T (keptRes cfg L) x xs ek))
          (core xs _ _ (hr-tail x xs hr) (hp-tail x xs hp) (ap-tail x xs ap) (λ y i → fs y (in-there i)) (write-ok (resVar x) (resVal σc₁ x) (regs σ) o)
                (inv-step σc₁ x xs σ o (fs x in-here) inv ap)
                (kept-start x xs σ τ (hr-head x xs hr) (hp-head x xs hp)
                   (subst (λ l → regs σ n ≡ regs τ n ⊎ n ∈N resNames l) (filter-T (keptRes cfg L) x xs ek) s₀)))
      core-k x xs σ τ hr hp ap fs o inv s₀ (inj₂ ek) =
        subst (λ l → regs (putRes σc₁ (x ∷ xs) σ) n ≡ regs (putRes σc₂ l τ) n) (sym (filter-F (keptRes cfg L) x xs ek))
          (core xs _ τ (hr-tail x xs hr) (hp-tail x xs hp) (ap-tail x xs ap) (λ y i → fs y (in-there i)) (write-ok (resVar x) (resVal σc₁ x) (regs σ) o)
                (inv-step σc₁ x xs σ o (fs x in-here) inv ap)
                (gone-start x xs σ τ (gone-n x xs σ o (fs x in-here) inv ek (bool (selfRes x)))
                   (subst (λ l → regs σ n ≡ regs τ n ⊎ n ∈N resNames l) (filter-F (keptRes cfg L) x xs ek) s₀)))

  -- A result's variable, live: it is kept, or a register given to itself.
  res-split2 : ∀ (L : NameSet) n → n ∈N L → ∀ x (xs : List Res) → ResFacts (x ∷ xs)
             → n ≡ regName (resVar x) → keptRes cfg L x ≡ True ⊎ keptRes cfg L x ≡ False → selfRes x ≡ True ⊎ selfRes x ≡ False
             → n ∈N resNames (filter (keptRes cfg L) (x ∷ xs)) ⊎ n ∈N resRegs (x ∷ xs)
  res-split2 L n nL x xs rf e (inj₁ ek) _ =
    inj₁ (subst (λ l → n ∈N resNames l) (sym (filter-T (keptRes cfg L) x xs ek))
                (subst (λ m → m ∈N resNames (x ∷ filter (keptRes cfg L) xs)) (sym e) (∈-here (regName (resVar x)) (resNames (filter (keptRes cfg L) xs)))))
  res-split2 L n nL x xs rf e (inj₂ ek) (inj₁ sx) =
    inj₂ (subst (λ m → m ∈N resRegs (x ∷ xs)) (trans (self-name x sx) (sym e)) (∈-here (regName (resReg x)) (resRegs xs)))
  res-split2 L n nL x xs rf e (inj₂ ek) (inj₂ sx) =
    magic (∉→¬∈ n (lcOverlaps cfg (regName (resVar x))) (anyLive-F L (lcOverlaps cfg (regName (resVar x))) n (dead-of L x sx ek) nL)
                (subst (λ m → m ∈N lcOverlaps cfg (regName (resVar x))) (sym e) (rf-ov rf x in-here)))

  res-lift : ∀ (L : NameSet) n x (xs : List Res) → keptRes cfg L x ≡ True ⊎ keptRes cfg L x ≡ False
           → n ∈N resNames (filter (keptRes cfg L) xs) → n ∈N resNames (filter (keptRes cfg L) (x ∷ xs))
  res-lift L n x xs (inj₁ ek) m =
    subst (λ l → n ∈N resNames l) (sym (filter-T (keptRes cfg L) x xs ek)) (∈-there n (regName (resVar x)) (resNames (filter (keptRes cfg L) xs)) m)
  res-lift L n x xs (inj₂ ek) m = subst (λ l → n ∈N resNames l) (sym (filter-F (keptRes cfg L) x xs ek)) m

  rf-tail : ∀ x xs → ResFacts (x ∷ xs) → ResFacts xs
  rf-tail x xs rf = record
    { rf-ov = λ y i → rf-ov rf y (in-there i) ; rf-part = λ y i → rf-part rf y (in-there i)
    ; rf-order = ap-tail x xs (rf-order rf) ; rf-fit = λ y i → rf-fit rf y (in-there i) }

  -- What backBlock keeps of a call's results, with its own first, keeps
  -- their laws (of a register model whose every register is among its own
  -- overlaps and parts).
  mutual
    in-filter : ∀ (p : Res → Bool) x (ys : List Res) → In x (filter p ys) → In x ys
    in-filter p x []       ()
    in-filter p x (y ∷ ys) i = in-filter2 p x y ys i (bool (p y))

    in-filter2 : ∀ (p : Res → Bool) x y (ys : List Res) → In x (filter p (y ∷ ys)) → p y ≡ True ⊎ p y ≡ False → In x (y ∷ ys)
    in-filter2 p x y ys i (inj₁ e) = in-filter3 p x y ys (subst (In x) (filter-T p y ys e) i)
    in-filter2 p x y ys i (inj₂ e) = in-there (in-filter p x ys (subst (In x) (filter-F p y ys e) i))

    in-filter3 : ∀ (p : Res → Bool) x y (ys : List Res) → In x (y ∷ filter p ys) → In x (y ∷ ys)
    in-filter3 p x y ys in-here      = in-here
    in-filter3 p x y ys (in-there i) = in-there (in-filter p x ys i)

  mutual
    first-filter : ∀ (p : Res → Bool) (ys : List Res) → SelfFirst ys → SelfFirst (filter p ys)
    first-filter p []       f = tt
    first-filter p (y ∷ ys) f = first-filter2 p y ys f (bool (p y))

    first-filter2 : ∀ (p : Res → Bool) y (ys : List Res) → SelfFirst (y ∷ ys) → p y ≡ True ⊎ p y ≡ False → SelfFirst (filter p (y ∷ ys))
    first-filter2 p y ys (h , f) (inj₁ e) =
      subst SelfFirst (sym (filter-T p y ys e)) ((λ sy x i sx → h sy x (in-filter p x ys i) sx) , first-filter p ys f)
    first-filter2 p y ys (h , f) (inj₂ e) = subst SelfFirst (sym (filter-F p y ys e)) (first-filter p ys f)

  eqW-same : ∀ w → eqW w w ≡ True
  eqW-same W1  = refl
  eqW-same W8  = refl
  eqW-same W16 = refl
  eqW-same W32 = refl
  eqW-same W64 = refl

  self-refl : ∀ (r : Reg) → selfRes (MkRes r r) ≡ True
  self-refl r = trans (cong (λ b → b && eqW (regW r) (regW r)) (eqS-refl (regName r))) (eqW-same (regW r))

  first-++ : ∀ (rs : List Reg) (ys : List Res) → SelfFirst ys → SelfFirst (map (λ r → MkRes r r) rs ++ʰ ys)
  first-++ []       ys f = f
  first-++ (r ∷ rs) ys f = (λ sy → magic (T≢F (self-refl r) sy)) , first-++ rs ys f

  -- the results kept fit, and the registers given to themselves
  res-++r′ : ∀ (x y : Res) xs ys → In x xs ⊎ In x ys → In x (y ∷ xs) ⊎ In x ys
  res-++r : ∀ (x : Res) xs ys → In x (xs ++ʰ ys) → In x xs ⊎ In x ys
  res-++r x []       ys i            = inj₂ i
  res-++r x (y ∷ xs) ys in-here      = inj₁ in-here
  res-++r x (y ∷ xs) ys (in-there i) = res-++r′ x y xs ys (res-++r x xs ys i)

  res-++r′ x y xs ys (inj₁ i) = inj₁ (in-there i)
  res-++r′ x y xs ys (inj₂ i) = inj₂ i

  res-self : ∀ x (rs : List Reg) → In x (map (λ r → MkRes r r) rs) → (∀ r → In r rs → Fits r) → Fits (resVar x)
  res-self x (r ∷ rs) in-here      fs = fs r in-here
  res-self x (r ∷ rs) (in-there i) fs = res-self x rs i (λ q j → fs q (in-there j))

  new-fit′ : ∀ t was L x → (∀ r → In r (lcResults cfg t L) → Fits r) → (∀ y → In y was → Fits (resVar y))
           → In x (map (λ r → MkRes r r) (lcResults cfg t L)) ⊎ In x (filter (keptRes cfg L) was) → Fits (resVar x)
  new-fit′ t was L x fr fw (inj₁ i) = res-self x (lcResults cfg t L) i fr
  new-fit′ t was L x fr fw (inj₂ i) = fw x (in-filter (keptRes cfg L) x was i)

  new-fit : ∀ t was L → (∀ r → In r (lcResults cfg t L) → Fits r) → (∀ y → In y was → Fits (resVar y))
          → ∀ x → In x (newRes t was L) → Fits (resVar x)
  new-fit t was L fr fw x i = new-fit′ t was L x fr fw (res-++r x (map (λ r → MkRes r r) (lcResults cfg t L)) (filter (keptRes cfg L) was) i)

  facts-new : ∀ (t : Expr) (was : List Res) (L : NameSet) → (∀ n → n ∈N lcOverlaps cfg n) → (∀ n → n ∈N lcParts cfg n)
            → (∀ r → In r (lcResults cfg t L) → Fits r) → ResFacts was → ResFacts (newRes t was L)
  facts-new t was L ov pt fr rf = record
    { rf-ov = λ x _ → ov (regName (resVar x)) ; rf-part = λ x _ → pt (regName (resVar x))
    ; rf-order = first-++ (lcResults cfg t L) (filter (keptRes cfg L) was) (first-filter (keptRes cfg L) was (rf-order rf))
    ; rf-fit = new-fit t was L fr (rf-fit rf) }

  mutual
    res-split : ∀ (L : NameSet) n → n ∈N L → (was : List Res) → ResFacts was → n ∈N resNames was
              → n ∈N resNames (filter (keptRes cfg L) was) ⊎ n ∈N resRegs was
    res-split L n nL (x ∷ xs) rf m = res-split′ L n nL x xs rf (∈-∷ n (regName (resVar x)) (resNames xs) m)

    res-split′ : ∀ (L : NameSet) n → n ∈N L → ∀ x (xs : List Res) → ResFacts (x ∷ xs) → n ≡ regName (resVar x) ⊎ n ∈N resNames xs
               → n ∈N resNames (filter (keptRes cfg L) (x ∷ xs)) ⊎ n ∈N resRegs (x ∷ xs)
    res-split′ L n nL x xs rf (inj₁ e) = res-split2 L n nL x xs rf e (bool (keptRes cfg L x)) (bool (selfRes x))
    res-split′ L n nL x xs rf (inj₂ m) = res-split3 L n x xs (bool (keptRes cfg L x)) (res-split L n nL xs (rf-tail x xs rf) m)

    res-split3 : ∀ (L : NameSet) n x (xs : List Res) → keptRes cfg L x ≡ True ⊎ keptRes cfg L x ≡ False
               → n ∈N resNames (filter (keptRes cfg L) xs) ⊎ n ∈N resRegs xs
               → n ∈N resNames (filter (keptRes cfg L) (x ∷ xs)) ⊎ n ∈N resRegs (x ∷ xs)
    res-split3 L n x xs k (inj₁ m) = inj₁ (res-lift L n x xs k m)
    res-split3 L n x xs k (inj₂ m) = inj₂ (∈-there n (regName (resReg x)) (resRegs xs) m)

  -- The configuration's results, each a register given to itself: as it was.
  sels : ∀ σc (rs : List Reg) σ → Ok (regs σ) → (∀ r → In r rs → Fits r) → (∀ m → regs σ m ≡ regs σc m)
       → ∀ m → regs (putRes σc (map (λ r → MkRes r r) rs) σ) m ≡ regs σc m
  sels σc []       σ o fs h = h
  sels σc (r ∷ rs) σ o fs h =
    sels σc rs _ (write-ok r _ (regs σ) o) (λ q i → fs q (in-there i))
      (λ m → trans (write-self r (regs σ) _ m o (fs r in-here) (trans (cong (mod2 (bits (regW r))) (h (regName r)))
                                                        (sym (mod2-mod2 (bits (regW r)) (regs σc (regName r))))))
                   (h m))

  put-++ : ∀ σc (xs ys : List Res) σ → putRes σc (xs ++ʰ ys) σ ≡ putRes σc ys (putRes σc xs σ)
  put-++ σc []       ys σ = refl
  put-++ σc (x ∷ xs) ys σ = put-++ σc xs ys _

  bytes-at : ∀ σc rs σ a → bytes (putRes σc rs σ) a ≡ bytes σ a
  bytes-at σc rs σ a = cong (λ b → b a) (put-bytes σc rs σ)

  -- What a call gives its callee is the same from states the same on what
  -- it reads (the call rule: a parameter the annotation gives no value of
  -- is read from its register, Sem.Params).
  params-in : ∀ t c args n → n ∈N paramsRd cfg t args → n ∈N callReads t c args
  params-in t (Std ks) args n i =
    ∈-unionʳ n (argNames t args) (callExtra cfg t args) (∈-unionʳ n (lcCallRd cfg t) (paramsRd cfg t args) i)
  params-in t (Own ks) args n i = ∈-unionʳ n (argNames t args) _ (∈-unionʳ n (lcAll cfg) (paramsRd cfg t args) i)

  params-same : ∀ {σ₁ σ₂ tv avs} t c args → SameOn (callReads t c args) σ₁ σ₂ → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs
              → callGv cfg (regs σ₁) tv args avs ≡ callGv cfg (regs σ₂) tv args avs
  params-same {σ₁} {σ₂} {tv} {avs} t c args so et ea =
    params-same-on cfg t args tv avs (regs σ₁) (regs σ₂) (λ n i → so n (params-in t c args n i)) (tgt-of et) (evalAll-len (map argVal args) ea)

  -- The target and arguments evaluate alike, so the call is seen alike.
  call-exec : ∀ {σ₁ σ₂ σ₂′ tv avs ev} (t : Expr) (c : Conv) (args : List Arg) (was res : List Res) → SameOn (argNames t args) σ₁ σ₂ → SameMem σ₁ σ₂
            → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ₂) tv args avs) c σ₂ σ₂′ ev
            → (∀ x → In x res → Fits (resVar x))
            → O.Exec1 σ₂ (Call t c args res) (afterCall res σ₂′) ev
  call-exec t c args was res h m et ea d fs =
    xCall (trans (sym (evalS-same t (λ n u → h n (∈-unionˡ n (namesE t) _ u)) m)) et)
          (trans (sym (evalAll-same (map argVal args) (λ n u → h n (∈-unionʳ n (namesE t) _ u)) m)) ea) d fs


  -- The call cut inside, seen alike.
  call-cut : ∀ {σ₁ σ₂ tv avs ev} (t : Expr) (c : Conv) (args : List Arg) (res : List Res) → SameOn (argNames t args) σ₁ σ₂ → SameMem σ₁ σ₂
           → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs
           → callGv cfg (regs σ₁) tv args avs ≡ callGv cfg (regs σ₂) tv args avs
           → cut Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₂ ev
           → O.Cut1 σ₂ (Call t c args res) ev
  call-cut {σ₂ = σ₂} {tv} {avs} {ev} t c args res h m et ea ve k =
    xCallCut (trans (sym (evalS-same t (λ n u → h n (∈-unionˡ n (namesE t) _ u)) m)) et)
             (trans (sym (evalAll-same (map argVal args) (λ n u → h n (∈-unionʳ n (namesE t) _ u)) m)) ea)
             (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs c σ₂ ev) ve k)

  start-of2 : ∀ {c σ₁ σ₂ σ₁′ σ₂′} (L : NameSet) (was : List Res) n → CallGives c was σ₁ σ₂ σ₁′ σ₂′
            → n ∈N resNames (filter (keptRes cfg L) was) ⊎ n ∈N resRegs was
            → regs σ₁′ n ≡ regs σ₂′ n ⊎ n ∈N resNames (filter (keptRes cfg L) was)
  start-of2 L was n g (inj₁ m) = inj₂ m
  start-of2 L was n g (inj₂ m) = inj₁ (g-regs g n (inj₁ m))

  -- Of a name live after the call: where it starts, for ResAt.
  start-of : ∀ {c σ₁ σ₂ σ₁′ σ₂′} (L : NameSet) (was : List Res) n → n ∈N L → ResFacts was → CallGives c was σ₁ σ₂ σ₁′ σ₂′
           → n ∈N resNames was ⊎ CallKills c n ⊎ regs σ₁ n ≡ regs σ₂ n
           → regs σ₁′ n ≡ regs σ₂′ n ⊎ n ∈N resNames (filter (keptRes cfg L) was)
  start-of L was n nL rf g (inj₁ r) = start-of2 L was n g (res-split L n nL was rf r)
  start-of L was n nL rf g (inj₂ k) = inj₁ (g-regs g n (inj₂ k))

  -- The results set: of a name live after it, the input's and what
  -- backBlock keeps alike.
  after-same : ∀ {c σ₁ σ₂ σ₁′ σ₂′} (t : Expr) (L : NameSet) (was : List Res) → ResFacts was → (∀ r → In r (lcResults cfg t L) → Fits r)
             → CallGives c was σ₁ σ₂ σ₁′ σ₂′
             → (∀ n → n ∈N L → n ∈N resNames was ⊎ CallKills c n ⊎ regs σ₁ n ≡ regs σ₂ n)
             → ∀ n → n ∈N L → regs (afterCall was σ₁′) n ≡ regs (afterCall (newRes t was L) σ₂′) n
  after-same {σ₁′ = σ₁′} {σ₂′} t L was rf fr g nm n u =
    trans (ResAt.core L σ₁′ σ₂′ n u was σ₁′ σ₂′
             (λ x i → g-regs g (regName (resReg x)) (inj₁ (in-resRegs x was i))) (rf-part rf) (rf-order rf) (rf-fit rf) (g-ok₁ g)
             (self-init σ₁′ was) (start-of L was n u rf g (nm n u)))
          (sym (trans (cong (λ σ → regs σ n) (put-++ σ₂′ (map (λ r → MkRes r r) (lcResults cfg t L)) (filter (keptRes cfg L) was) σ₂′))
                      (put-same (λ _ → ⊤) σ₂′ σ₂′ (filter (keptRes cfg L) was) _ σ₂′ (λ r i → refl)
                                (λ m _ → sels σ₂′ (lcResults cfg t L) σ₂′ (g-ok₂ g) fr (λ _ → refl) m) n tt)))

  -- A call's step, from what its premise gives.
  call-out : ∀ {σ₁ σ₂ σ₁′ tv avs ev L} (t : Expr) (c : Conv) (args : List Arg) (was : List Res) → ResFacts was → (∀ r → In r (lcResults cfg t L) → Fits r)
           → SameOn (argNames t args) σ₁ σ₂ → SameMem σ₁ σ₂ → evalS σ₁ t ≡ just tv → evalAll σ₁ (map argVal args) ≡ just avs
           → (∀ n → n ∈N L → n ∈N resNames was ⊎ CallKills c n ⊎ regs σ₁ n ≡ regs σ₂ n)
           → callGv cfg (regs σ₁) tv args avs ≡ callGv cfg (regs σ₂) tv args avs
           → Σ St (λ σ₂′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₂ σ₂′ ev × CallGives c was σ₁ σ₂ σ₁′ σ₂′)
           → Out σ₂ (Call t c args (newRes t was L) ∷ []) ev L (afterCall was σ₁′)
  call-out {σ₂ = σ₂} {σ₁′ = σ₁′} {tv} {avs} {ev} {L = L} t c args was rf fr h m et ea nm ve (σ₂′ ,ᵖ (d , g)) =
    out-ok (afterCall (newRes t was L) σ₂′)
      (one (call-exec t c args was (newRes t was L) h m et ea (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs c σ₂ σ₂′ ev) ve d) (new-fit t was L fr (rf-fit rf))))
      (agree (after-same t L was rf fr g nm)
             (λ a → trans (bytes-at σ₁′ was σ₁′ a) (trans (g-mem g a) (sym (bytes-at σ₂′ (newRes t was L) σ₂′ a))))
             (put-ok σ₁′ was σ₁′ (g-ok₁ g)) (put-ok σ₂′ (newRes t was L) σ₂′ (g-ok₂ g)))

  -- By the convention
  module _ (t : Expr) (ks : List Reg) (args : List Arg) (was : List Res) (L : NameSet) where
    private
      K = killAll cfg (liveAfter was L) (lcClobbers cfg (Std ks))
      R = readsE cfg (t ∷ map argVal args)
      C = expandLive cfg (callExtra cfg t args)
      L′ = callBefore cfg (Std ks) (liveAfter was L) t args

    std-K : ∀ n → n ∈N K → n ∈N L′
    std-K n u = ∈-unionˡ n K _ u

    std-R : ∀ n → n ∈N R → n ∈N L′
    std-R n u = ∈-unionʳ n K _ (∈-unionˡ n R _ u)

    std-C : ∀ n → n ∈N C → n ∈N L′
    std-C n u = ∈-unionʳ n K _ (∈-unionʳ n R _ (∈-unionˡ n C [] u))

    std-reads′ : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
               → n ∈N argNames t args ⊎ n ∈N callExtra cfg t args → regs σ₁ n ≡ regs σ₂ n
    std-reads′ {σ₁} {σ₂} a n (inj₁ v) = reads-same (t ∷ map argVal args) (agree-sub cfg RF std-R a) n v
    std-reads′ {σ₁} {σ₂} a n (inj₂ v) =
      expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (callExtra cfg t args) (λ x w → same a x (std-C x w)) n v

    std-reads : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → SameOn (callReads t (Std ks) args) σ₁ σ₂
    std-reads a n u = std-reads′ a n (∈-union n (argNames t args) (callExtra cfg t args) u)

    std-name′ : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
              → n ∈N K ⊎ Killed cfg n (lcClobbers cfg (Std ks))
              → n ∈N resNames was ⊎ CallKills (Std ks) n ⊎ regs σ₁ n ≡ regs σ₂ n
    std-name′ a n (inj₁ k)  = inj₂ (inj₂ (same a n (std-K n k)))
    std-name′ a n (inj₂ kd) = inj₂ (inj₁ (kills-std kd))

    std-name : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
             → n ∈N resNames was ⊎ n ∈N liveAfter was L
             → n ∈N resNames was ⊎ CallKills (Std ks) n ⊎ regs σ₁ n ≡ regs σ₂ n
    std-name a n (inj₁ r)  = inj₁ r
    std-name a n (inj₂ af) = std-name′ a n (killAll-or cfg n (liveAfter was L) (lcClobbers cfg (Std ks)) af)

    std-call-sim : CallSpec t (Std ks) args was → (∀ r → In r (lcResults cfg t L) → Fits r)
                 → Sim (Call t (Std ks) args (newRes t was L) ∷ []) (Call t (Std ks) args was) L′ L
    std-call-sim cs fr {σ₁} {σ₂} a (xCall et ea d _) =
      call-out t (Std ks) args was (resFacts cs) fr (λ n u → std-reads a n (sees cs n u)) (mem a) et ea
        (λ n u → std-name a n (after-or was L n u)) (params-same {σ₁} {σ₂} t (Std ks) args (std-reads a) et ea)
        (stepC cs et (std-reads a) (mem a) (ok₁ a) (ok₂ a) d)

    std-call-cut : CallSpec t (Std ks) args was → ∀ {σ₁ σ₂ e} → Agree cfg RF L′ σ₁ σ₂ → Cut1 σ₁ (Call t (Std ks) args was) e
                 → O.Cut1 σ₂ (Call t (Std ks) args (newRes t was L)) e
    std-call-cut cs {σ₁} {σ₂} a (xCallCut et ea k) =
      call-cut t (Std ks) args (newRes t was L) (λ n u → std-reads a n (sees cs n u)) (mem a) et ea (params-same {σ₁} {σ₂} t (Std ks) args (std-reads a) et ea)
        (cutC cs et (std-reads a) (mem a) (ok₁ a) (ok₂ a) k)

  -- With a convention of its own
  module _ (t : Expr) (ks : List Reg) (args : List Arg) (was : List Res) (L : NameSet) where
    private
      R = readsE cfg (t ∷ map argVal args)
      C = expandLive cfg (unionN (lcAll cfg) (paramsRd cfg t args))
      L′ = callBefore cfg (Own ks) (liveAfter was L) t args

    own-R : ∀ n → n ∈N R → n ∈N L′
    own-R n u = ∈-unionʳ n (liveAfter was L) _ (∈-unionˡ n R _ u)

    own-C : ∀ n → n ∈N C → n ∈N L′
    own-C n u = ∈-unionʳ n (liveAfter was L) _ (∈-unionʳ n R _ (∈-unionˡ n C [] u))

    own-reads′ : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
               → n ∈N argNames t args ⊎ n ∈N unionN (lcAll cfg) (paramsRd cfg t args) → regs σ₁ n ≡ regs σ₂ n
    own-reads′ {σ₁} {σ₂} a n (inj₁ v) = reads-same (t ∷ map argVal args) (agree-sub cfg RF own-R a) n v
    own-reads′ {σ₁} {σ₂} a n (inj₂ v) =
      expand-same cfg RF {σ₁} {σ₂} (ok₁ a) (ok₂ a) (unionN (lcAll cfg) (paramsRd cfg t args)) (λ x w → same a x (own-C x w)) n v

    own-reads : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → SameOn (callReads t (Own ks) args) σ₁ σ₂
    own-reads a n u = own-reads′ a n (∈-union n (argNames t args) _ u)

    own-name : ∀ {σ₁ σ₂} → Agree cfg RF L′ σ₁ σ₂ → ∀ n
             → n ∈N resNames was ⊎ n ∈N liveAfter was L
             → n ∈N resNames was ⊎ CallKills (Own ks) n ⊎ regs σ₁ n ≡ regs σ₂ n
    own-name a n (inj₁ r)  = inj₁ r
    own-name a n (inj₂ af) = inj₂ (inj₂ (same a n (∈-unionˡ n (liveAfter was L) _ af)))

    own-call-sim : CallSpec t (Own ks) args was → (∀ r → In r (lcResults cfg t L) → Fits r)
                 → Sim (Call t (Own ks) args (newRes t was L) ∷ []) (Call t (Own ks) args was) L′ L
    own-call-sim cs fr {σ₁} {σ₂} a (xCall et ea d _) =
      call-out t (Own ks) args was (resFacts cs) fr (λ n u → own-reads a n (sees cs n u)) (mem a) et ea
        (λ n u → own-name a n (after-or was L n u)) (params-same {σ₁} {σ₂} t (Own ks) args (own-reads a) et ea)
        (stepC cs et (own-reads a) (mem a) (ok₁ a) (ok₂ a) d)

    own-call-cut : CallSpec t (Own ks) args was → ∀ {σ₁ σ₂ e} → Agree cfg RF L′ σ₁ σ₂ → Cut1 σ₁ (Call t (Own ks) args was) e
                 → O.Cut1 σ₂ (Call t (Own ks) args (newRes t was L)) e
    own-call-cut cs {σ₁} {σ₂} a (xCallCut et ea k) =
      call-cut t (Own ks) args (newRes t was L) (λ n u → own-reads a n (sees cs n u)) (mem a) et ea (params-same {σ₁} {σ₂} t (Own ks) args (own-reads a) et ea)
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
