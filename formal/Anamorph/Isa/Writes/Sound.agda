-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- An instruction's writes, run one after another (Anamorph.Isa.Writes),
-- do what they do all at once: where each value is as it is in the state
-- before, the statements run, and end in the state that has every value
-- written, in the order of the list, but for the temporaries. For any
-- register file, any order, and any writes, those of registers that overlap
-- too.
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem

module Anamorph.Isa.Writes.Sound (cfg : LiveCfg) {cp : _} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where

open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Haskell.Prim using (Bool; True; False)
open import Haskell.Prelude using (any; elem; _||_; String)
import Haskell.Prelude as H
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.Fold.NoMem using (module NoMem)
open import Anamorph.Flow.Prop using (hasMem)
open import Anamorph.Flow.Sem.Eval using (SameOn; SameMem; eval-same)
open import Anamorph.IR.Expr
open import Anamorph.IR.Range using (range; widthOf-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing
open import Anamorph.Isa.Writes
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; ∈-∷; ||-F; bool)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open RegFile RF
open Run cfg F RF Wd

private
  ov = lcOverlaps cfg

  -- (agda2hs's ++ is not the standard library's, but joins the same)
  app : ∀ (a b : List Stmt) → a ++ b ≡ a H.++ b
  app []      b = refl
  app (s ∷ a) b = cong (s ∷_) (app a b)

  exec-++ : ∀ {σ σ′ σ″ a b} → Exec σ a σ′ [] → Exec σ′ b σ″ [] → Exec σ (a H.++ b) σ″ []
  exec-++ {σ} {σ″ = σ″} {a} {b} x y = subst (λ ss → Exec σ ss σ″ []) (app a b) (RunL.exec-++ cfg F RF x y)

-- ---------------------------------------------------------------------------
-- The temporaries: registers of their own, as many as are asked for.

record Temps (tmp : ℕ → W → Reg) : Set where
  field
    wide  : ∀ k w → regW (tmp k w) ≡ w
    fit   : ∀ k w → Fits (tmp k w)
    alone : ∀ j u k w → (j ≡ k → ⊥) → regName (tmp j u) ∉N ov (regName (tmp k w))

module _ (tmp : ℕ → W → Reg) (T : Temps tmp) where
  open Temps T

  -- A name no temporary from the k-th on overlaps; an expression of such.
  -- (Records, so that the name and the expression are found from them.)
  record Old (k : ℕ) (n : Name) : Set where
    constructor old
    field out : ∀ j w → k ≤ j → n ∉N ov (regName (tmp j w))
  open Old

  record OldE (k : ℕ) (e : Expr) : Set where
    constructor oldE
    field each : ∀ n → n ∈N namesE e → Old k n
  open OldE

  old-≤ : ∀ {k k′ n} → k ≤ k′ → Old k n → Old k′ n
  old-≤ le o = old (λ j w h → out o j w (NP.≤-trans le h))

  oldE-≤ : ∀ {k k′ e} → k ≤ k′ → OldE k e → OldE k′ e
  oldE-≤ le o = oldE (λ n i → old-≤ le (each o n i))

  -- -------------------------------------------------------------------------
  -- What a write writes

  data Val : Set where
    VReg : Reg → ℕ → Val
    VMem : W → ℕ → ℕ → Val

  apply : Val → St → St
  apply (VReg r v)   σ = setReg r v σ
  apply (VMem w x v) σ = st (regs σ) (storeAt cp (bits w) x v (bytes σ))

  applyAll : List Val → St → St
  applyAll []       σ = σ
  applyAll (v ∷ vs) σ = applyAll vs (apply v σ)

  -- | A write's values, in a state: typed, and (of a register) one that no
  -- temporary is part of.
  data Gives (σ : St) : Write → Val → Set where
    gReg : ∀ {r e v} → Fits r → (∀ j w → regName (tmp j w) ∉N ov (regName r))
         → e ∶ regW r → evalS σ e ≡ just v → Gives σ (ToReg r e) (VReg r v)
    gMem : ∀ {a e u w x v} → a ∶ u → e ∶ w → evalS σ a ≡ just x → evalS σ e ≡ just v
         → Gives σ (ToMem a e) (VMem w x v)

  data GivesAll (σ : St) : List Write → List Val → Set where
    []  : GivesAll σ [] []
    _∷_ : ∀ {w v ws vs} → Gives σ w v → GivesAll σ ws vs → GivesAll σ (w ∷ ws) (v ∷ vs)

  data OldW (k : ℕ) : Write → Set where
    oReg : ∀ {r e} → OldE k e → OldW k (ToReg r e)
    oMem : ∀ {a e} → OldE k a → OldE k e → OldW k (ToMem a e)

  data OldWs (k : ℕ) : List Write → Set where
    []  : OldWs k []
    _∷_ : ∀ {w ws} → OldW k w → OldWs k ws → OldWs k (w ∷ ws)

  -- | No write of the list reads what w changes.
  data Free (w : Write) : List Write → Set where
    []   : Free w []
    fReg : ∀ {r e ws} → clobbers ov w e ≡ False → Free w ws → Free w (ToReg r e ∷ ws)
    fMem : ∀ {a e ws} → clobbers ov w a ≡ False → clobbers ov w e ≡ False → Free w ws → Free w (ToMem a e ∷ ws)

  -- -------------------------------------------------------------------------
  -- States that differ in temporaries from the k-th on, only

  record Like (k : ℕ) (σ τ : St) : Set where
    constructor like
    field
      names : ∀ n → Old k n → regs τ n ≡ regs σ n
      cells : SameMem τ σ
  open Like

  like-refl : ∀ {k σ} → Like k σ σ
  like-refl = like (λ n o → refl) (λ a → refl)

  like-trans : ∀ {k k′ σ τ υ} → k ≤ k′ → Like k σ τ → Like k′ τ υ → Like k σ υ
  like-trans le p q = like (λ n o → trans (names q n (old-≤ le o)) (names p n o)) (λ a → trans (cells q a) (cells p a))

  like-eval : ∀ {k σ τ v} e → OldE k e → Like k σ τ → evalS σ e ≡ just v → evalS τ e ≡ just v
  like-eval {σ = σ} {τ} e o l h = trans (eval-same F τ σ (cells l) e (λ n i → names l n (each o n i))) h

  like-gives : ∀ {k σ τ w v} → OldW k w → Like k σ τ → Gives σ w v → Gives τ w v
  like-gives (oReg {e = e} o) l (gReg f a t h) = gReg f a t (like-eval e o l h)
  like-gives (oMem {a} {e} p q) l (gMem ta te ha he) = gMem ta te (like-eval a p l ha) (like-eval e q l he)

  like-givesAll : ∀ {k σ τ ws vs} → OldWs k ws → Like k σ τ → GivesAll σ ws vs → GivesAll τ ws vs
  like-givesAll []       l []       = []
  like-givesAll (o ∷ os) l (g ∷ gs) = like-gives o l g ∷ like-givesAll os l gs

  -- a write of both, and all of them
  like-apply : ∀ {k σ τ} v → Like k σ τ → Like k (apply v σ) (apply v τ)
  like-apply {σ = σ} {τ} (VReg r v)   l = like (λ n o → local r v (regs τ) (regs σ) n (names l n o)) (cells l)
  like-apply {σ = σ} {τ} (VMem w x v) l = like (names l) (λ a → storeAt-same cp (bytes τ) (bytes σ) (cells l) (bits w) x v a)

  like-applyAll : ∀ {k σ τ} vs → Like k σ τ → Like k (applyAll vs σ) (applyAll vs τ)
  like-applyAll []       l = l
  like-applyAll (v ∷ vs) l = like-applyAll vs (like-apply v l)

  -- -------------------------------------------------------------------------
  -- One value saved, or left

  record SavedE (w : Write) (k : ℕ) (σ : St) (u : W) (v : ℕ) (ss : List Stmt) (e′ : Expr) (k′ : ℕ) : Set where
    constructor savedE
    field
      after : St
      runs  : Exec σ ss after []
      ok    : Ok (regs after)
      near  : Like k σ after
      more  : k ≤ k′
      typed : e′ ∶ u
      value : evalS after e′ ≡ just v
      older : OldE k′ e′
      free  : clobbers ov w e′ ≡ False

  -- w writes no temporary
  Apart : Write → Set
  Apart (ToReg r _) = ∀ j w → regName (tmp j w) ∉N ov (regName r)
  Apart (ToMem _ _) = ⊥ → ⊥

  private
    tmp-free : ∀ w k u → Apart w → clobbers ov w (RegE (tmp k u)) ≡ False
    tmp-free (ToReg r e) k u a = cong (_|| False) (a k u)
    tmp-free (ToMem _ _) k u a = refl

    own : ∀ k u n → n ∈N (regName (tmp k u) ∷ []) → n ≡ regName (tmp k u)
    own k u n i = at (∈-∷ n (regName (tmp k u)) [] i)
      where at : n ≡ regName (tmp k u) ⊎ n ∈N [] → n ≡ regName (tmp k u)
            at (inj₁ e) = e
            at (inj₂ ())

    tmp-old : ∀ k u → OldE (suc k) (RegE (tmp k u))
    tmp-old k u = oldE (λ n i → old (λ j w le → subst (λ m → m ∉N ov (regName (tmp j w))) (sym (own k u n i))
      (alone k u j w (λ e → NP.<-irrefl e le))))

  save-one : ∀ w k σ u v e → Apart w → Ok (regs σ) → e ∶ u → evalS σ e ≡ just v → OldE k e
           → SavedE w k σ u v (saveE ov tmp w k e) (readE ov tmp w k e) (nextE ov tmp w k e)
  save-one w k σ u v e ap ok t h o = by (clobbers ov w e) refl
    where
    open import Haskell.Prim using (if_then_else_)
    tk = tmp k (widthOf e)
    we : regW tk ≡ u
    we = trans (wide k (widthOf e)) (widthOf-sound t)
    by : ∀ b → clobbers ov w e ≡ b
       → SavedE w k σ u v (if b then Assign tk e ∷ [] else []) (if b then RegE tk else e) (if b then suc k else k)
    by False c = savedE σ xNil ok like-refl NP.≤-refl t h o c
    by True  c = savedE (setReg tk v σ) (xCons (xAssign h (fit k (widthOf e))) xNil) (write-ok tk v (regs σ) ok)
      (like (λ n q → frame tk v (regs σ) n (out q k (widthOf e) NP.≤-refl)) (λ a → refl))
      (NP.n≤1+n k) (subst (RegE tk ∶_) we tReg)
      (cong just (write-read tk v (regs σ) ok (fit k (widthOf e)) (subst (λ z → v ℕ.< 2 ℕ.^ bits z) (sym we) (range (mach F σ) t h))))
      (tmp-old k (widthOf e)) (tmp-free w k (widthOf e) ap)

  -- -------------------------------------------------------------------------
  -- All that are after w

  record SavedAll (w : Write) (k : ℕ) (σ : St) (vs : List Val) (ss : List Stmt) (ws′ : List Write) (k′ : ℕ) : Set where
    constructor savedAll
    field
      after : St
      runs  : Exec σ ss after []
      ok    : Ok (regs after)
      near  : Like k σ after
      more  : k ≤ k′
      gives : GivesAll after ws′ vs
      older : OldWs k′ ws′
      free  : Free w ws′

  save-all : ∀ w k σ ws vs → Apart w → Ok (regs σ) → GivesAll σ ws vs → OldWs k ws
           → SavedAll w k σ vs (saves ov tmp w k ws) (rest ov tmp w k ws) (next ov tmp w k ws)
  save-all w k σ [] [] ap ok [] [] = savedAll σ xNil ok like-refl NP.≤-refl [] [] []
  save-all w k σ (ToReg r e ∷ ws) (VReg .r v ∷ vs) ap ok (gReg f a t h ∷ gs) (oReg o ∷ os) =
    one (save-one w k σ (regW r) v e ap ok t h o)
    where
    k₁ = nextE ov tmp w k e
    one : SavedE w k σ (regW r) v (saveE ov tmp w k e) (readE ov tmp w k e) k₁ → _
    one (savedE σ₁ x₁ ok₁ l₁ m₁ t₁ h₁ o₁ c₁) =
      two (save-all w k₁ σ₁ ws vs ap ok₁ (like-givesAll os l₁ gs) (up os))
      where
      up : ∀ {ws} → OldWs k ws → OldWs k₁ ws
      up []              = []
      up (oReg p ∷ os)   = oReg (oldE-≤ m₁ p) ∷ up os
      up (oMem p q ∷ os) = oMem (oldE-≤ m₁ p) (oldE-≤ m₁ q) ∷ up os
      two : SavedAll w k₁ σ₁ vs (saves ov tmp w k₁ ws) (rest ov tmp w k₁ ws) (next ov tmp w k₁ ws) → _
      two (savedAll σ₂ x₂ ok₂ l₂ m₂ g₂ o₂ c₂) =
        savedAll σ₂ (exec-++ x₁ x₂) ok₂ (like-trans m₁ l₁ l₂) (NP.≤-trans m₁ m₂)
          (gReg f a t₁ (like-eval (readE ov tmp w k e) o₁ l₂ h₁) ∷ g₂) (oReg (oldE-≤ m₂ o₁) ∷ o₂) (fReg c₁ c₂)
  save-all w k σ (ToMem a e ∷ ws) (VMem u x v ∷ vs) ap ok (gMem {u = ua} ta te ha he ∷ gs) (oMem p q ∷ os) =
    one (save-one w k σ ua x a ap ok ta ha p)
    where
    k₁ = nextE ov tmp w k a
    k₂ = nextE ov tmp w k₁ e
    up : ∀ {k k′ ws} → k ≤ k′ → OldWs k ws → OldWs k′ ws
    up m []              = []
    up m (oReg p ∷ os)   = oReg (oldE-≤ m p) ∷ up m os
    up m (oMem p q ∷ os) = oMem (oldE-≤ m p) (oldE-≤ m q) ∷ up m os
    one : SavedE w k σ ua x (saveE ov tmp w k a) (readE ov tmp w k a) k₁ → _
    one (savedE σ₁ x₁ ok₁ l₁ m₁ t₁ h₁ o₁ c₁) =
      two (save-one w k₁ σ₁ u v e ap ok₁ te (like-eval e q l₁ he) (oldE-≤ m₁ q))
      where
      two : SavedE w k₁ σ₁ u v (saveE ov tmp w k₁ e) (readE ov tmp w k₁ e) k₂ → _
      two (savedE σ₂ x₂ ok₂ l₂ m₂ t₂ h₂ o₂ c₂) =
        three (save-all w k₂ σ₂ ws vs ap ok₂ (like-givesAll (up m₁ os) l₂ (like-givesAll os l₁ gs)) (up m₂ (up m₁ os)))
        where
        three : SavedAll w k₂ σ₂ vs (saves ov tmp w k₂ ws) (rest ov tmp w k₂ ws) (next ov tmp w k₂ ws) → _
        three (savedAll σ₃ x₃ ok₃ l₃ m₃ g₃ o₃ c₃) =
          savedAll σ₃ (exec-++ x₁ (exec-++ x₂ x₃)) ok₃ (like-trans m₁ l₁ (like-trans m₂ l₂ l₃)) (NP.≤-trans m₁ (NP.≤-trans m₂ m₃))
            (gMem t₁ t₂ (like-eval (readE ov tmp w k a) (oldE-≤ m₂ o₁) l₃ (like-eval (readE ov tmp w k a) o₁ l₂ h₁)) (like-eval (readE ov tmp w k₁ e) o₂ l₃ h₂) ∷ g₃)
            (oMem (oldE-≤ m₃ (oldE-≤ m₂ o₁)) (oldE-≤ m₃ o₂) ∷ o₃) (fMem c₁ c₂ c₃)

  -- -------------------------------------------------------------------------
  -- After the write, what reads nothing of it is as it was

  private
    any-F : ∀ (ns : List String) (os : List String) → any (λ n → elem n os) ns ≡ False → ∀ n → n ∈N ns → n ∉N os
    any-F (m ∷ ns) os c n i = at (∈-∷ n m ns i)
      where at : n ≡ m ⊎ n ∈N ns → n ∉N os
            at (inj₁ refl) = HT.fst (||-F {elem m os} c)
            at (inj₂ j)    = any-F ns os (HT.snd (||-F {elem m os} c)) n j

  free-eval : ∀ w v σ e {x} → Gives σ w v → clobbers ov w e ≡ False → evalS σ e ≡ just x → evalS (apply v σ) e ≡ just x
  free-eval (ToReg r _) (VReg .r v) σ e (gReg _ _ _ _) c h =
    trans (eval-same F (setReg r v σ) σ (λ a → refl) e (λ n i → frame r v (regs σ) n (any-F (namesE e) (ov (regName r)) c n i))) h
  free-eval (ToMem _ _) (VMem w x v) σ e (gMem _ _ _ _) c h = trans (sym (nomem-eval e c)) h
    where
    nomem-eval : ∀ e → hasMem e ≡ False → evalS σ e ≡ evalS (apply (VMem w x v) σ) e
    nomem-eval = NoMem.nomem F (regs σ) (bytes σ) (storeAt cp (bits w) x v (bytes σ))

  free-gives : ∀ w v σ {ws vs} → Gives σ w v → Free w ws → GivesAll σ ws vs → GivesAll (apply v σ) ws vs
  free-gives w v σ g []            []                          = []
  free-gives w v σ g (fReg {e = e} c f) (gReg t a y h ∷ gs)          = gReg t a y (free-eval w v σ e g c h) ∷ free-gives w v σ g f gs
  free-gives w v σ g (fMem {a} {e} c d f) (gMem ta te ha he ∷ gs)  =
    gMem ta te (free-eval w v σ a g c ha) (free-eval w v σ e g d he) ∷ free-gives w v σ g f gs

  -- -------------------------------------------------------------------------
  -- All of them

  private
    step : ∀ {σ w v} → Ok (regs σ) → Gives σ w v → Exec1 σ (stmtOf w) (apply v σ) [] × Ok (regs (apply v σ))
    step {σ} ok (gReg {r} {v = v} f _ _ h) = xAssign h f , write-ok r v (regs σ) ok
    step {σ} ok (gMem {a} {e} {x = x} {v} ta te ha he) =
      subst (λ u → Exec1 σ (Store a e) (st (regs σ) (storeAt cp (bits u) x v (bytes σ))) []) (widthOf-sound te) (xStore ha he) , ok

    apart : ∀ {σ w v} → Gives σ w v → Apart w
    apart (gReg _ a _ _) = a
    apart (gMem _ _ _ _) = λ x → x

  record Ran (k : ℕ) (σ : St) (vs : List Val) (ss : List Stmt) : Set where
    constructor ran
    field
      end   : St
      runs  : Exec σ ss end []
      ok    : Ok (regs end)
      right : Like k (applyAll vs σ) end

  in-turn : ∀ (sh : List Write) k σ ws vs → Data.List.Base.length sh ≡ Data.List.Base.length ws → Ok (regs σ) → GivesAll σ ws vs → OldWs k ws
          → Ran k σ vs (inTurn ov tmp sh k ws)
  in-turn []       k σ []       []       len ok []       os = ran σ xNil ok like-refl
  in-turn (_ ∷ sh) k σ []       []       ()
  in-turn []       k σ (w ∷ ws) vs       ()
  in-turn (_ ∷ sh) k σ (w ∷ ws) (v ∷ vs) len ok (g ∷ gs) (o ∷ os) = one (save-all w k σ ws vs (apart g) ok gs os)
    where
    one : SavedAll w k σ vs (saves ov tmp w k ws) (rest ov tmp w k ws) (next ov tmp w k ws) → _
    one (savedAll σ₁ x₁ ok₁ l₁ m₁ g₁ o₁ c₁) = two (step ok₁ g′)
      where
      g′ = like-gives o l₁ g
      len′ : ∀ k ws → Data.List.Base.length (rest ov tmp w k ws) ≡ Data.List.Base.length ws
      len′ k []               = refl
      len′ k (ToReg r e ∷ ws) = cong suc (len′ _ ws)
      len′ k (ToMem a e ∷ ws) = cong suc (len′ _ ws)
      two : Exec1 σ₁ (stmtOf w) (apply v σ₁) [] × Ok (regs (apply v σ₁)) → _
      two (x₂ , ok₂) = three (in-turn sh _ (apply v σ₁) (rest ov tmp w k ws) vs (trans (NP.suc-injective len) (sym (len′ k ws))) ok₂
                                (free-gives w v σ₁ g′ c₁ g₁) o₁)
        where
        three : Ran (next ov tmp w k ws) (apply v σ₁) vs (inTurn ov tmp sh (next ov tmp w k ws) (rest ov tmp w k ws)) → _
        three (ran τ x₃ ok₃ r₃) = ran τ (exec-++ x₁ (xCons x₂ x₃)) ok₃ (like-trans m₁ (like-applyAll vs (like-apply v l₁)) r₃)

  -- | The writes of an instruction, all from the state before it.
  together-ok : ∀ σ ws vs → Ok (regs σ) → GivesAll σ ws vs → OldWs 0 ws → Ran 0 σ vs (together ov tmp ws)
  together-ok σ ws vs ok gs os = in-turn ws 0 σ ws vs refl ok gs os
