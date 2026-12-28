-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The structurer's check is sound (plan 0.16, section 4, C4): where
-- Anamorph.C.Check's checkStruct holds of the structured C of a function
-- and its blocks, each run of the blocks from the entry (Graph.agda's) is
-- one of the C (C2's, Anamorph.C.Sem), with the same calls in the same
-- order and the same end. By induction on the run of the blocks: a
-- block's code is made by the C's steps from the position the table
-- gives it, or from where a jump to it hands over (its code made in
-- place), and each of its ends goes where the block's does.
module Anamorph.C.Check.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; map; ⊥)
import Haskell.Prelude as HP
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Data.Maybe using (isNothing)
open import Haskell.Law.Eq.Instances
open import Data.Maybe.Base using (just)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; proj₁; proj₂) renaming (_×_ to _⊗_; _,_ to _⸴_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Equal.Sound using (eqE-sound)
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (||-T)
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Cases.Conds using (elem-in; in-elem)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; Next; goTo; goRet; goEnd; module Graph)
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.C.Equal
open import Anamorph.C.Equal.Sound using (eqStmt-sound; eqArgs-sound; eqCases-sound; eqPos-sound)
open import Anamorph.C.Sem
open import Anamorph.C.Check
open import Anamorph.C.Check.Reach using (Sil; sil0; sil+; maybe-T; Found; reachP-sound)
open import Anamorph.C.Check.Lift using (module Lift)
open import Anamorph.C.Check.Neg using (module Neg1)

-- (a Just is one value)
just-inj : ∀ {A : Set} {x y : A} → HP.Just x ≡ HP.Just y → x ≡ y
just-inj refl = refl

-- What all of a list passes, each passes.
all-in : ∀ {A : Set} (p : A → Bool) (xs : List A) (x : A) → all p xs ≡ True → In x xs → p x ≡ True
all-in p (y ∷ xs) x h in-here      = &&-l (p y) _ h
all-in p (y ∷ xs) x h (in-there t) = all-in p xs x (&&-r (p y) _ h) t

-- (True is not False)
tf-no : ∀ {A : Set} → True ≡ False → A
tf-no ()

-- (Nothing is not Just)
absurd-nj : ∀ {A B : Set} {b : A} → HP.Nothing ≡ HP.Just b → B
absurd-nj ()

-- (a table's entry is in it)
lookupT-if : ∀ a b (p : Pos) t {q} (c : Bool) → (b == a) ≡ c → (if c then HP.Just p else lookupT a t) ≡ HP.Just q → In (a , q) ((b , p) ∷ t)
lookupT-in : ∀ a t {q} → lookupT a t ≡ HP.Just q → In (a , q) t

lookupT-if a b p t True  e refl = subst (λ x → In (a , p) ((x , p) ∷ t)) (sym (equality b a e)) in-here
lookupT-if a b p t False _ h    = in-there (lookupT-in a t h)

lookupT-in a ((b , p) ∷ t) h = lookupT-if a b p t (b == a) refl h

-- (the tests the check is made of, taken apart)
null-T : ∀ {A : Set} (xs : List A) → null xs ≡ True → xs ≡ []
null-T [] _ = refl

isEnd-T : ∀ q → isEnd q ≡ True → q ≡ At [] Kstop
isEnd-T (At [] Kstop) _ = refl
isEnd-T (At [] (Kseq _ _)) ()
isEnd-T (At [] (Kloop _ _ _)) ()
isEnd-T (At [] (Kswitch _)) ()
isEnd-T (At (_ ∷ _) _) ()
isEnd-T (Cnd _ _ _) ()

-- (a return of these values)
IsRet : List Arg → Pos → Set
IsRet xs q = Σ (List CTree) (λ ss → Σ Cont (λ k → q ≡ At (CRet xs ∷ ss) k))

isRet-T : ∀ xs q → isRet xs q ≡ True → IsRet xs q
isRet-T xs (At (CRet ys ∷ ss) k) h = ss ⸴ (k ⸴ subst (λ y → At (CRet ys ∷ ss) k ≡ At (CRet y ∷ ss) k) (sym (eqArgs-sound xs ys h)) refl)
isRet-T _ (At [] _) ()
isRet-T _ (At (CStmt _ ∷ _) _) ()
isRet-T _ (At (CIf _ _ _ ∷ _) _) ()
isRet-T _ (At (CLoop _ _ ∷ _) _) ()
isRet-T _ (At (CGoto _ ∷ _) _) ()
isRet-T _ (At (CIfGoto _ _ ∷ _) _) ()
isRet-T _ (At (CBreak ∷ _) _) ()
isRet-T _ (At (CIfBreak _ ∷ _) _) ()
isRet-T _ (At (CContinue ∷ _) _) ()
isRet-T _ (At (CLabel _ ∷ _) _) ()
isRet-T _ (At (CSwitch _ _ ∷ _) _) ()
isRet-T _ (At (CRetCall _ ∷ _) _) ()
isRet-T _ (At (CSwitchS _ _ ∷ _) _) ()
isRet-T _ (Cnd _ _ _) ()

-- (a goto out of the function, to g)
IsOut : List CTree → Integer → Pos → Set
IsOut body g q = Σ (List CTree) (λ ss → Σ Cont (λ k → q ≡ At (CGoto g ∷ ss) k ⊗ findLabel g body Kstop ≡ HP.Nothing))

isNothing-T : ∀ {A : Set} (m : HP.Maybe A) → isNothing m ≡ True → m ≡ HP.Nothing
isNothing-T HP.Nothing _ = refl

isOut-eq : ∀ {body g l ss k} → l ≡ g → findLabel l body Kstop ≡ HP.Nothing → IsOut body g (At (CGoto l ∷ ss) k)
isOut-eq {ss = ss} {k} refl fl = ss ⸴ (k ⸴ (refl ⸴ fl))

isOut-goto : ∀ body g l ss k → (l == g && isNothing (findLabel l body Kstop)) ≡ True → IsOut body g (At (CGoto l ∷ ss) k)
isOut-goto body g l ss k h = isOut-eq {body = body} (equality l g (&&-l (l == g) _ h)) (isNothing-T _ (&&-r (l == g) _ h))

isOut-T : ∀ body g q → isOut body g q ≡ True → IsOut body g q
isOut-T body g (At (CGoto l ∷ ss) k) h = isOut-goto body g l ss k h
isOut-T _ _ (At [] _) ()
isOut-T _ _ (At (CStmt _ ∷ _) _) ()
isOut-T _ _ (At (CIf _ _ _ ∷ _) _) ()
isOut-T _ _ (At (CLoop _ _ ∷ _) _) ()
isOut-T _ _ (At (CIfGoto _ _ ∷ _) _) ()
isOut-T _ _ (At (CBreak ∷ _) _) ()
isOut-T _ _ (At (CIfBreak _ ∷ _) _) ()
isOut-T _ _ (At (CContinue ∷ _) _) ()
isOut-T _ _ (At (CLabel _ ∷ _) _) ()
isOut-T _ _ (At (CRet _ ∷ _) _) ()
isOut-T _ _ (At (CSwitch _ _ ∷ _) _) ()
isOut-T _ _ (At (CRetCall _ ∷ _) _) ()
isOut-T _ _ (At (CSwitchS _ _ ∷ _) _) ()
isOut-T _ _ (Cnd _ _ _) ()

module Sound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  (body : List CTree) (bs : List Block) (tab : Tab) (nn : Fuel)
  -- every entry of the table checked
  (tabOk : all (pairOk nn body (byAddr bs) tab) tab ≡ True) where
  open Run cfg F RF Wd
  module C = CSemCore cfg F RF Wd body
  module G = Graph cfg F RF Wd
  open Lift cfg F RF Wd body using (lift-sil; lift-next)

  bm : AddrMap Block
  bm = byAddr bs

  -- (the events of a statement, then of the rest of a block, then of
  -- what follows it)
  assoc-runs : ∀ {p σ} e0 e1 e2 {fin} → C.Runs ⟪ p , σ ⟫ (e0 ++ˡ (e1 ++ˡ e2)) fin → C.Runs ⟪ p , σ ⟫ ((e0 ++ˡ e1) ++ˡ e2) fin
  assoc-runs {p} {σ} e0 e1 e2 {fin} r = subst (λ e → C.Runs ⟪ p , σ ⟫ e fin) (sym (++-assoc e0 e1 e2)) r

  found-runs : ∀ {ok p σ e fin} → (f : Found body ok p) → C.Runs ⟪ proj₁ f , σ ⟫ e fin → C.Runs ⟪ p , σ ⟫ e fin
  found-runs (_ ⸴ (s ⸴ _)) r = lift-sil s r

  -- (the block of a lookup is one block)
  same-blk : ∀ {g b b′} → lookupM g bm ≡ HP.Just b′ → lookupM g bm ≡ HP.Just b → b′ ≡ b
  same-blk lk lb = just-inj (trans (sym lk) lb)

  no-blk : ∀ {g b} {A : Set} → lookupM g bm ≡ HP.Nothing → lookupM g bm ≡ HP.Just b → A
  no-blk lk lb = absurd-nj (trans (sym lk) lb)

  maybeN-T : ∀ {A B : Set} (f : A → HP.Maybe B) (m : HP.Maybe A) {y} → maybe HP.Nothing f m ≡ HP.Just y → Σ A (λ x → m ≡ HP.Just x ⊗ f x ≡ HP.Just y)
  maybeN-T f (HP.Just x) h = x ⸴ (refl ⸴ h)

  ifnull-T : ∀ {B : Set} (ss : List Stmt) (m : HP.Maybe B) {y} → (if null ss then m else HP.Nothing) ≡ HP.Just y → ss ≡ [] ⊗ m ≡ HP.Just y
  ifnull-T [] m h = refl ⸴ h

  ifeq-sel : ∀ {B : Set} (g h : Integer) (m : HP.Maybe B) {y} → ∀ b → (g == h) ≡ b → (if b then m else HP.Nothing) ≡ HP.Just y → g ≡ h ⊗ m ≡ HP.Just y
  ifeq-sel g h m True  e hh = equality g h e ⸴ hh

  ifeq-T : ∀ {B : Set} (g h : Integer) (m : HP.Maybe B) {y} → (if g == h then m else HP.Nothing) ≡ HP.Just y → g ≡ h ⊗ m ≡ HP.Just y
  ifeq-T g h m hh = ifeq-sel g h m (g == h) refl hh

  -- What follows `return f(…)`'s call: through blocks with no statements,
  -- a return of these values, or a cut.
  RetEnd : List Arg → St → List Event → Final → Set
  RetEnd xs σ e fin = e ≡ [] ⊗ (fin ≡ fRet xs σ ⊎ fin ≡ fCut)

  retEnds-run : ∀ n t {σ nx e fin xs} → retEnds n bm t ≡ HP.Just xs → G.Go σ t nx → G.Then bs nx σ e fin → RetEnd xs σ e fin
  retEnds-blk : ∀ n g {σ e fin xs} → Σ Block (λ b → lookupM g bm ≡ HP.Just b ⊗ (if null (bStmts b) then retEnds n bm (bTerm b) else HP.Nothing) ≡ HP.Just xs)
              → G.Runs bs g σ e fin → RetEnd xs σ e fin
  retEnds-same : ∀ n b b′ {σ e fin xs} → b′ ≡ b → (if null (bStmts b) then retEnds n bm (bTerm b) else HP.Nothing) ≡ HP.Just xs
               → ∀ {σ′ e1 nx e2} → Exec σ (bStmts b′) σ′ e1 → G.Go σ′ (bTerm b′) nx → G.Then bs nx σ′ e2 fin → e ≡ e1 ++ˡ e2 → RetEnd xs σ e fin
  retEnds-nil : ∀ n t (ss : List Stmt) {σ σ′ e1 nx e2 fin xs} → ss ≡ [] → retEnds n bm t ≡ HP.Just xs
              → Exec σ ss σ′ e1 → G.Go σ′ t nx → G.Then bs nx σ′ e2 fin → RetEnd xs σ (e1 ++ˡ e2) fin
  stop-nil : ∀ n b b′ {σ σ′ e xs} → b′ ≡ b → (if null (bStmts b) then retEnds n bm (bTerm b) else HP.Nothing) ≡ HP.Just xs
           → Exec σ (bStmts b′) σ′ e → e ≡ []
  stop-nil′ : ∀ (ss : List Stmt) {σ σ′ e} → ss ≡ [] → Exec σ ss σ′ e → e ≡ []
  cut-nil : ∀ n b b′ {σ e xs} {A : Set} → b′ ≡ b → (if null (bStmts b) then retEnds n bm (bTerm b) else HP.Nothing) ≡ HP.Just xs
          → ExecCut σ (bStmts b′) e → A
  cut-nil′ : ∀ (ss : List Stmt) {σ e} {A : Set} → ss ≡ [] → ExecCut σ ss e → A

  retEnds-run _        (TRet _)  h G.gRet  G.tRet    = refl ⸴ inj₁ (cong (λ x → fRet x _) (just-inj h))
  retEnds-run (More n) (TGoto g) h G.gGoto (G.tTo r) = retEnds-blk n g (maybeN-T _ (lookupM g bm) h) r
  retEnds-run (More n) (TFall g) h G.gFall (G.tTo r) = retEnds-blk n g (maybeN-T _ (lookupM g bm) h) r
  retEnds-run Done     (TGoto _)     () _ _
  retEnds-run Done     (TFall _)     () _ _
  retEnds-run Done     TEnd          () _ _
  retEnds-run (More _) TEnd          () _ _
  retEnds-run (More n) (TIf _ g h) hh (G.gIfT _) (G.tTo r) = retEnds-blk n g (maybeN-T _ (lookupM g bm) (proj₂ (ifeq-T g h _ hh))) r
  retEnds-run (More n) (TIf _ g h) hh (G.gIfF _) (G.tTo r) =
    retEnds-blk n h (subst (λ x → Σ Block (λ b → lookupM x bm ≡ HP.Just b ⊗ (if null (bStmts b) then retEnds n bm (bTerm b) else HP.Nothing) ≡ HP.Just _))
                           (proj₁ (ifeq-T g h _ hh)) (maybeN-T _ (lookupM g bm) (proj₂ (ifeq-T g h _ hh)))) r
  retEnds-run Done     (TIf _ _ _)   () _ _
  retEnds-run Done     (TSwitch _ _) () _ _
  retEnds-run (More _) (TSwitch _ _) () _ _

  retEnds-blk _ _ _ G.rCut = refl ⸴ inj₂ refl
  retEnds-blk n _ (b ⸴ (lb ⸴ hb)) (G.rStop lk x) = stop-nil n b _ (same-blk lk lb) hb x ⸴ inj₂ refl
  retEnds-blk n _ (b ⸴ (lb ⸴ hb)) (G.rStopIn lk x) = cut-nil n b _ (same-blk lk lb) hb x
  retEnds-blk _ _ (_ ⸴ (lb ⸴ _)) (G.rOut lk) = no-blk lk lb
  retEnds-blk n _ (b ⸴ (lb ⸴ hb)) (G.rBlock lk x go th) = retEnds-same n b _ (same-blk lk lb) hb x go th refl

  retEnds-same n b .b refl hb x go th refl =
    retEnds-nil n (bTerm b) (bStmts b) (proj₁ (ifnull-T (bStmts b) _ hb)) (proj₂ (ifnull-T (bStmts b) _ hb)) x go th

  retEnds-nil n t [] refl h xNil go th = retEnds-run n t h go th

  stop-nil n b .b refl hb x = stop-nil′ (bStmts b) (proj₁ (ifnull-T (bStmts b) _ hb)) x
  stop-nil′ [] refl xNil = refl

  cut-nil n b .b refl hb x = cut-nil′ (bStmts b) (proj₁ (ifnull-T (bStmts b) _ hb)) x
  cut-nil′ [] refl ()

  -- (a statement made, then the rest)
  step-stmt : ∀ {s s2 rest k σ σ1 e0 e′ fin} → s ≡ s2 → Exec1 σ s σ1 e0 → C.Runs ⟪ At rest k , σ1 ⟫ e′ fin
            → C.Runs ⟪ At (CStmt s2 ∷ rest) k , σ ⟫ (e0 ++ˡ e′) fin
  step-stmt refl x1 r = C.rStep (C.sStmt x1) r

  step-after : ∀ {s s2 d u f σ σ1 e0 e′ fin} → s ≡ s2 → Exec1 σ s σ1 e0 → C.Runs ⟪ Cnd d u f , σ1 ⟫ e′ fin
             → C.Runs ⟪ Cnd (After s2 d) u f , σ ⟫ (e0 ++ˡ e′) fin
  step-after refl x1 r = C.rStep (C.sAfter x1) r

  step-forE : ∀ {s i c u b rest k σ σ1 e0 e′ fin} → s ≡ i → Exec1 σ s σ1 e0
            → C.Runs ⟪ Cnd c (At b (Kloop (For i c u) b (Kseq rest k))) (At [] (Kseq rest k)) , σ1 ⟫ e′ fin
            → C.Runs ⟪ At (CLoop (For i c u) b ∷ rest) k , σ ⟫ (e0 ++ˡ e′) fin
  step-forE refl x1 r = C.rStep (C.sForE x1) r

  step-forR : ∀ {s i c u b k σ σ1 e0 e′ fin} → s ≡ u → Exec1 σ s σ1 e0
            → C.Runs ⟪ Cnd c (At b (Kloop (For i c u) b k)) (At [] k) , σ1 ⟫ e′ fin
            → C.Runs ⟪ At [] (Kloop (For i c u) b k) , σ ⟫ (e0 ++ˡ e′) fin
  step-forR refl x1 r = C.rStep (C.sForR x1) r

  -- `return f(…)`: its call, then the return (or a cut)
  rc-end : ∀ {tg c args rs rest k σ σ1 e0 e2 fin xs} → Exec1 σ (Call tg c args rs) σ1 e0 → xs ≡ retArgs rs → RetEnd xs σ1 e2 fin
         → C.Runs ⟪ At (CRetCall (Call tg c args rs) ∷ rest) k , σ ⟫ ((e0 ++ˡ []) ++ˡ e2) fin
  rc-end {rest = rest} {k} {σ} {e0 = e0} x1 refl (refl ⸴ inj₁ refl) =
    subst (λ e → C.Runs ⟪ At (CRetCall _ ∷ rest) k , σ ⟫ e _) (sym (trans (++-identityʳ _) (++-identityʳ e0))) (C.rStop (C.eRetCall x1))
  rc-end {rest = rest} {k} {σ} {e0 = e0} x1 _ (refl ⸴ inj₂ refl) =
    subst (λ e → C.Runs ⟪ At (CRetCall _ ∷ rest) k , σ ⟫ e fCut) (sym (trans (++-identityʳ _) (++-identityʳ e0))) (C.rStop (C.kRetDone x1))

  rc-call : ∀ n s2 t {rest k σ σ1 e0 nx e2 fin} → retCallOk n bm s2 t ≡ True → Exec1 σ s2 σ1 e0 → G.Go σ1 t nx → G.Then bs nx σ1 e2 fin
          → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ ((e0 ++ˡ []) ++ˡ e2) fin
  rc-xs : ∀ n tg c args rs t {rest k σ σ1 e0 nx e2 fin} → Σ (List Arg) (λ xs → retEnds n bm t ≡ HP.Just xs ⊗ eqArgs xs (retArgs rs) ≡ True)
        → Exec1 σ (Call tg c args rs) σ1 e0 → G.Go σ1 t nx → G.Then bs nx σ1 e2 fin
        → C.Runs ⟪ At (CRetCall (Call tg c args rs) ∷ rest) k , σ ⟫ ((e0 ++ˡ []) ++ˡ e2) fin
  rc-xs n tg c args rs t (xs ⸴ (re ⸴ ea)) x1 go th = rc-end x1 (eqArgs-sound xs (retArgs rs) ea) (retEnds-run n t re go th)
  rc-call n (Call tg c args rs) t h x1 go th = rc-xs n tg c args rs t (maybe-T _ (retEnds n bm t) h) x1 go th

  rc-stmt : ∀ {s s2 rest k σ σ1 e0 e′ fin} → s ≡ s2 → Exec1 σ s σ1 e0
          → (Exec1 σ s2 σ1 e0 → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ e′ fin) → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ e′ fin
  rc-stmt refl x1 f = f x1

  rc-nil : ∀ n s s2 (ss : List Stmt) t {rest k σ σ′ e1 nx e2 fin} → ss ≡ [] → s ≡ s2 → retCallOk n bm s2 t ≡ True
         → Exec σ (s ∷ ss) σ′ e1 → G.Go σ′ t nx → G.Then bs nx σ′ e2 fin → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ (e1 ++ˡ e2) fin
  rc-nil n s s2 [] t refl es h (xCons x1 xNil) go th = rc-stmt es x1 (λ x2 → rc-call n s2 t h x2 go th)

  -- (a goto out of the function, as a run of the blocks there)
  out-run : ∀ {g q ss k σ e fin} → q ≡ At (CGoto g ∷ ss) k → findLabel g body Kstop ≡ HP.Nothing → lookupM g bm ≡ HP.Nothing
          → G.Runs bs g σ e fin → C.Runs ⟪ q , σ ⟫ e fin
  out-run _    _  _  G.rCut = C.rCut
  out-run refl fl _  (G.rOut _) = C.rStop (C.eOut fl)
  out-run _    _  lk (G.rStop lb _) = no-blk lk lb
  out-run _    _  lk (G.rStopIn lb _) = no-blk lk lb
  out-run _    _  lk (G.rBlock lb _ _ _) = no-blk lk lb

  out-found : ∀ g {p σ e fin} → (f : Found body (isOut body g) p) → lookupM g bm ≡ HP.Nothing → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
  out-isOut : ∀ g {q σ e fin} → IsOut body g q → lookupM g bm ≡ HP.Nothing → G.Runs bs g σ e fin → C.Runs ⟪ q , σ ⟫ e fin
  out-isOut g (_ ⸴ (_ ⸴ (eq ⸴ fl))) lk r = out-run eq fl lk r
  out-found g (q ⸴ (s ⸴ h)) lk r = lift-sil s (out-isOut g (isOut-T body g q h) lk r)

  -- (a position reached that is the table's)
  eq-runs : ∀ {q q′ σ e fin} → q ≡ q′ → C.Runs ⟪ q , σ ⟫ e fin → C.Runs ⟪ q′ , σ ⟫ e fin
  eq-runs refl r = r

  -- (an end, a return)
  end-found : ∀ {p σ} → Found body isEnd p → C.Runs ⟪ p , σ ⟫ [] (fEnd σ)
  end-found (q ⸴ (s ⸴ h)) = lift-sil s (eq-runs (sym (isEnd-T q h)) (C.rStop C.eEnd))

  ret-found : ∀ xs {p σ} → Found body (isRet xs) p → C.Runs ⟪ p , σ ⟫ [] (fRet xs σ)
  ret-isRet : ∀ xs {q σ} → IsRet xs q → C.Runs ⟪ q , σ ⟫ [] (fRet xs σ)
  ret-isRet xs (_ ⸴ (_ ⸴ refl)) = C.rStop C.eRet
  ret-found xs (q ⸴ (s ⸴ h)) = lift-sil s (ret-isRet xs (isRet-T xs q h))

  -- A run of the blocks cut after a block's statements, or inside one.
  cut-eq : ∀ {s s2 σ e} → s ≡ s2 → Cut1 σ s e → Cut1 σ s2 e
  cut-eq refl c = c

  rc-done : ∀ {s s2 rest k σ σ1 e0} → s ≡ s2 → Exec1 σ s σ1 e0 → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ (e0 ++ˡ []) fCut
  rc-done {rest = rest} {k} {σ} {e0 = e0} refl x1 =
    subst (λ e → C.Runs ⟪ At (CRetCall _ ∷ rest) k , σ ⟫ e fCut) (sym (++-identityʳ e0)) (C.rStop (C.kRetDone x1))

  rc-stop : ∀ s s2 (ss : List Stmt) {rest k σ σ′ e} → ss ≡ [] → s ≡ s2 → Exec σ (s ∷ ss) σ′ e
          → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ e fCut
  rc-stop s s2 [] refl es (xCons x1 xNil) = rc-done es x1

  rc-in : ∀ s s2 (ss : List Stmt) {rest k σ e} → ss ≡ [] → s ≡ s2 → ExecCut σ (s ∷ ss) e
        → C.Runs ⟪ At (CRetCall s2 ∷ rest) k , σ ⟫ e fCut
  rc-in s s2 [] refl es (cHere c1) = C.rStop (C.kRetCall (cut-eq es c1))
  rc-in s s2 [] refl es (cThere _ ())

  mutual
    matchB-stop : ∀ d n p ss t {σ σ′ e} → matchB nn d n body bm tab p ss t ≡ True → Exec σ ss σ′ e → C.Runs ⟪ p , σ ⟫ e fCut
    matchB-stop d (More n) p []       t h xNil = C.rCut
    matchB-stop d (More n) p (s ∷ ss) t h x    = ms-or d n p s ss t (||-T h) x

    ms-or : ∀ d n p s ss t {σ σ′ e}
          → stmtAt nn d n body bm tab p s ss t ≡ True ⊎ maybe False (λ p2 → matchB nn d n body bm tab p2 (s ∷ ss) t) (nextC body p) ≡ True
          → Exec σ (s ∷ ss) σ′ e → C.Runs ⟪ p , σ ⟫ e fCut
    ms-or d n p s ss t (inj₁ h) x = stmt-stop d n p s ss t h x
    ms-or d n p s ss t (inj₂ h) x = ms-next d n p s ss t (maybe-T _ (nextC body p) h) x

    ms-next : ∀ d n p s ss t {σ σ′ e} → Σ Pos (λ p2 → nextC body p ≡ HP.Just p2 ⊗ matchB nn d n body bm tab p2 (s ∷ ss) t ≡ True)
            → Exec σ (s ∷ ss) σ′ e → C.Runs ⟪ p , σ ⟫ e fCut
    ms-next d n p s ss t (p2 ⸴ (e ⸴ h)) x = lift-next e (matchB-stop d n p2 (s ∷ ss) t h x)

    stmt-stop : ∀ d n p s ss t {σ σ′ e} → stmtAt nn d n body bm tab p s ss t ≡ True → Exec σ (s ∷ ss) σ′ e → C.Runs ⟪ p , σ ⟫ e fCut
    stmt-stop d n (At (CStmt s2 ∷ rest) k) s ss t h (xCons x1 xs) =
      step-stmt (eqStmt-sound s s2 (&&-l _ _ h)) x1 (matchB-stop d n (At rest k) ss t (&&-r _ _ h) xs)
    stmt-stop d n (Cnd (After s2 d2) u f) s ss t h (xCons x1 xs) =
      step-after (eqStmt-sound s s2 (&&-l _ _ h)) x1 (matchB-stop d n (Cnd d2 u f) ss t (&&-r _ _ h) xs)
    stmt-stop d n (At (CLoop (For i c u) b ∷ rest) k) s ss t h (xCons x1 xs) =
      step-forE (eqStmt-sound s i (&&-l _ _ h)) x1
        (matchB-stop d n (Cnd c (At b (Kloop (For i c u) b (Kseq rest k))) (At [] (Kseq rest k))) ss t (&&-r _ _ h) xs)
    stmt-stop d n (At [] (Kloop (For i c u) b k)) s ss t h (xCons x1 xs) =
      step-forR (eqStmt-sound s u (&&-l _ _ h)) x1 (matchB-stop d n (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) ss t (&&-r _ _ h) xs)
    stmt-stop d n (At (CRetCall s2 ∷ rest) k) s ss t h x =
      rc-stop s s2 ss (null-T ss (&&-l _ _ h)) (eqStmt-sound s s2 (&&-l _ _ (&&-r (null ss) _ h))) x

  mutual
    matchB-in : ∀ d n p ss t {σ e} → matchB nn d n body bm tab p ss t ≡ True → ExecCut σ ss e → C.Runs ⟪ p , σ ⟫ e fCut
    matchB-in d (More n) p (s ∷ ss) t h x = mi-or d n p s ss t (||-T h) x

    mi-or : ∀ d n p s ss t {σ e}
          → stmtAt nn d n body bm tab p s ss t ≡ True ⊎ maybe False (λ p2 → matchB nn d n body bm tab p2 (s ∷ ss) t) (nextC body p) ≡ True
          → ExecCut σ (s ∷ ss) e → C.Runs ⟪ p , σ ⟫ e fCut
    mi-or d n p s ss t (inj₁ h) x = stmt-in d n p s ss t h x
    mi-or d n p s ss t (inj₂ h) x = mi-next d n p s ss t (maybe-T _ (nextC body p) h) x

    mi-next : ∀ d n p s ss t {σ e} → Σ Pos (λ p2 → nextC body p ≡ HP.Just p2 ⊗ matchB nn d n body bm tab p2 (s ∷ ss) t ≡ True)
            → ExecCut σ (s ∷ ss) e → C.Runs ⟪ p , σ ⟫ e fCut
    mi-next d n p s ss t (p2 ⸴ (e ⸴ h)) x = lift-next e (matchB-in d n p2 (s ∷ ss) t h x)

    stmt-in : ∀ d n p s ss t {σ e} → stmtAt nn d n body bm tab p s ss t ≡ True → ExecCut σ (s ∷ ss) e → C.Runs ⟪ p , σ ⟫ e fCut
    stmt-in d n (At (CStmt s2 ∷ rest) k) s ss t h (cHere c1) = C.rStop (C.kStmt (cut-eq (eqStmt-sound s s2 (&&-l _ _ h)) c1))
    stmt-in d n (At (CStmt s2 ∷ rest) k) s ss t h (cThere x1 xs) =
      step-stmt (eqStmt-sound s s2 (&&-l _ _ h)) x1 (matchB-in d n (At rest k) ss t (&&-r _ _ h) xs)
    stmt-in d n (Cnd (After s2 d2) u f) s ss t h (cHere c1) = C.rStop (C.kAfter (cut-eq (eqStmt-sound s s2 (&&-l _ _ h)) c1))
    stmt-in d n (Cnd (After s2 d2) u f) s ss t h (cThere x1 xs) =
      step-after (eqStmt-sound s s2 (&&-l _ _ h)) x1 (matchB-in d n (Cnd d2 u f) ss t (&&-r _ _ h) xs)
    stmt-in d n (At (CLoop (For i c u) b ∷ rest) k) s ss t h (cHere c1) = C.rStop (C.kForE (cut-eq (eqStmt-sound s i (&&-l _ _ h)) c1))
    stmt-in d n (At (CLoop (For i c u) b ∷ rest) k) s ss t h (cThere x1 xs) =
      step-forE (eqStmt-sound s i (&&-l _ _ h)) x1
        (matchB-in d n (Cnd c (At b (Kloop (For i c u) b (Kseq rest k))) (At [] (Kseq rest k))) ss t (&&-r _ _ h) xs)
    stmt-in d n (At [] (Kloop (For i c u) b k)) s ss t h (cHere c1) = C.rStop (C.kForR (cut-eq (eqStmt-sound s u (&&-l _ _ h)) c1))
    stmt-in d n (At [] (Kloop (For i c u) b k)) s ss t h (cThere x1 xs) =
      step-forR (eqStmt-sound s u (&&-l _ _ h)) x1 (matchB-in d n (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) ss t (&&-r _ _ h) xs)
    stmt-in d n (At (CRetCall s2 ∷ rest) k) s ss t h x =
      rc-in s s2 ss (null-T ss (&&-l _ _ h)) (eqStmt-sound s s2 (&&-l _ _ (&&-r (null ss) _ h))) x

  blk-stop : ∀ d n p b b′ {σ σ′ e} → b′ ≡ b → matchB nn d n body bm tab p (bStmts b) (bTerm b) ≡ True → Exec σ (bStmts b′) σ′ e → C.Runs ⟪ p , σ ⟫ e fCut
  blk-stop d n p b .b refl h x = matchB-stop d n p (bStmts b) (bTerm b) h x

  blk-in : ∀ d n p b b′ {σ e} → b′ ≡ b → matchB nn d n body bm tab p (bStmts b) (bTerm b) ≡ True → ExecCut σ (bStmts b′) e → C.Runs ⟪ p , σ ⟫ e fCut
  blk-in d n p b .b refl h x = matchB-in d n p (bStmts b) (bTerm b) h x

  -- (switches: where a value is among the keys)
  in-++ˡ : ∀ (a : Integer) (xs ys : List Integer) → In a xs → In a (xs HP.++ ys)
  in-++ˡ a (x ∷ xs) ys in-here      = in-here
  in-++ˡ a (x ∷ xs) ys (in-there i) = in-there (in-++ˡ a xs ys i)

  in-++ʳ : ∀ (a : Integer) (xs ys : List Integer) → In a ys → In a (xs HP.++ ys)
  in-++ʳ a []       ys i = i
  in-++ʳ a (x ∷ xs) ys i = in-there (in-++ʳ a xs ys i)

  armFor-key : ∀ (arms : List (List Integer × Integer)) k {a} → armFor arms k ≡ HP.Just a → In k (keysOf arms)
  armFor-by : ∀ (ks : List Integer) (t : Integer) (arms : List (List Integer × Integer)) k {a} (b : Bool) → elem k ks ≡ b
            → (if b then HP.Just t else armFor arms k) ≡ HP.Just a → In k (keysOf ((ks , t) ∷ arms))
  armFor-by ks t arms k True  e _ = in-++ˡ k ks (keysOf arms) (elem-in k ks e)
  armFor-by ks t arms k False _ h = in-++ʳ k ks (keysOf arms) (armFor-key arms k h)
  armFor-key ((ks , t) ∷ arms) k h = armFor-by ks t arms k (elem k ks) refl h

  label-key : ∀ (v : Integer) (ls : List Label) → any (isLabel v) ls ≡ True → In v (labelKeys ls)
  label-by : ∀ (v w : Integer) (ls : List Label) (b : Bool) → (w == v) ≡ b → (b || any (isLabel v) ls) ≡ True → In v (labelKeys (Is w ∷ ls))
  label-by v w ls True  e _ = subst (λ x → In v (x ∷ labelKeys ls)) (sym (equality w v e)) in-here
  label-by v w ls False _ h = in-there (label-key v ls h)
  label-key v (Is w ∷ ls)    h = label-by v w ls (w == v) refl h
  label-key v (Default ∷ ls) h = label-key v ls h

  pick-key : ∀ (v : Integer) (arms : List (List Label × List CTree)) {x} → pickBy (any (isLabel v)) arms ≡ HP.Just x → In v (armKeys arms)
  pick-by : ∀ (v : Integer) (ls : List Label) (b : List CTree) (arms : List (List Label × List CTree)) {x} (c : Bool) → any (isLabel v) ls ≡ c
          → (if c then HP.Just (b , arms) else pickBy (any (isLabel v)) arms) ≡ HP.Just x → In v (armKeys ((ls , b) ∷ arms))
  pick-by v ls b arms True  e _ = in-++ˡ v (labelKeys ls) (armKeys arms) (label-key v ls e)
  pick-by v ls b arms False _ h = in-++ʳ v (labelKeys ls) (armKeys arms) (pick-key v arms h)
  pick-key v ((ls , b) ∷ arms) h = pick-by v ls b arms (any (isLabel v) ls) refl h

  maybe-at : ∀ {A : Set} (f : A → Bool) (m : HP.Maybe A) {a} → m ≡ HP.Just a → maybe False f m ≡ True → f a ≡ True
  maybe-at f (HP.Just _) refl h = h

  fmap-at : ∀ (m : HP.Maybe (List CTree × Cont)) {x : List CTree × Cont} {p′ : Pos} → m ≡ HP.Just x → fmap (λ p → At (fst p) (snd p)) m ≡ HP.Just p′ → p′ ≡ At (fst x) (snd x)
  fmap-at (HP.Just _) refl refl = refl

  fmap-no : ∀ (m : HP.Maybe (List CTree × Cont)) {p′ : Pos} {A : Set} → m ≡ HP.Nothing → fmap (λ p → At (fst p) (snd p)) m ≡ HP.Just p′ → A
  fmap-no HP.Nothing refl ()

  -- (a goto to a label of the body, and to none)
  goto-in : ∀ {a ss′ k′ σ e fin} → findLabel a body Kstop ≡ HP.Just (ss′ , k′)
          → C.Runs ⟪ At (CGoto a ∷ []) Kstop , σ ⟫ e fin → C.Runs ⟪ At ss′ k′ , σ ⟫ e fin
  goto-in _  C.rCut = C.rCut
  goto-in fl (C.rStop (C.eOut fl′)) = absurd-nj (trans (sym fl′) fl)
  goto-in {a} fl (C.rStep (C.sNext eq) r) = eq-runs (fmap-at (findLabel a body Kstop) fl eq) r

  goto-out : ∀ {a y ds ss k σ v e fin} → findLabel a body Kstop ≡ HP.Nothing → evalS σ y ≡ just v → caseFor ds (+ v) ≡ HP.Just a
           → C.Runs ⟪ At (CGoto a ∷ []) Kstop , σ ⟫ e fin → C.Runs ⟪ At (CSwitch y ds ∷ ss) k , σ ⟫ e fin
  goto-out _  _  _  C.rCut = C.rCut
  goto-out fl ev cf (C.rStop (C.eOut _)) = C.rStop (C.eOutSw ev cf fl)
  goto-out {a} fl _ _ (C.rStep (C.sNext eq) _) = fmap-no (findLabel a body Kstop) fl eq

  sw-goto : ∀ a y ds ss k {σ v e fin} (m : HP.Maybe (List CTree × Cont)) → findLabel a body Kstop ≡ m → evalS σ y ≡ just v → caseFor ds (+ v) ≡ HP.Just a
          → C.Runs ⟪ At (CGoto a ∷ []) Kstop , σ ⟫ e fin → C.Runs ⟪ At (CSwitch y ds ∷ ss) k , σ ⟫ e fin
  sw-goto a y ds ss k (HP.Just (ss′ , k′)) fl ev cf r = C.rStep (C.sSwitch ev cf fl) (goto-in fl r)
  sw-goto a y ds ss k HP.Nothing           fl ev cf r = goto-out fl ev cf r

  -- (a structured switch: the arm its value picks, or none)
  arm-step : ∀ y arms ss k {σ v e fin} (m : HP.Maybe (List CTree × List (List Label × List CTree))) → pickArm (+ v) arms ≡ m
           → evalS σ y ≡ just v → C.Runs ⟪ armPos ss k m , σ ⟫ e fin → C.Runs ⟪ At (CSwitchS y arms ∷ ss) k , σ ⟫ e fin
  arm-step y arms ss k (HP.Just (b , later)) pk ev r = C.rStep (C.sSwitchS ev pk) r
  arm-step y arms ss k HP.Nothing           pk ev r = C.rStep (C.sSwitchSN ev pk) r

  -- (a value no arm lists picks what default does)
  pick-dflt : ∀ v (arms : List (List Label × List CTree)) (m : HP.Maybe (List CTree × List (List Label × List CTree)))
            → pickBy (any (isLabel v)) arms ≡ m → (In v (armKeys arms) → ⊥) → pickArm v arms ≡ pickBy (any isDefault) arms
  pick-dflt v arms HP.Nothing   e _  = cong (λ m → firstJ m (pickBy (any isDefault) arms)) e
  pick-dflt v arms (HP.Just _) e no = ⊥-elim (no (pick-key v arms e))

  mutual
    -- A jump to g, from p.
    tgt-sound : ∀ d n g p {σ e fin} → tgtOk nn d n body bm tab g p ≡ True → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tgt-sound Done     (More n) g p h r = tgt-m0 n g p (lookupM g bm) refl h r
    tgt-sound (More d) (More n) g p h r = tgt-m1 d n g p (lookupM g bm) refl h r

    tgt-m0 : ∀ n g p (m : HP.Maybe Block) {σ e fin} → lookupM g bm ≡ m
           → (if isNothing m then reachP n body (isOut body g) p else maybe False (λ q → reachP n body (eqPos q) p) (lookupT g tab)) ≡ True
           → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tgt-m0 n g p HP.Nothing  lk h r = out-found g (reachP-sound n body (isOut body g) p h) lk r
    tgt-m0 n g p (HP.Just b) lk h r = tab-reach n g p b lk h r

    tgt-m1 : ∀ d n g p (m : HP.Maybe Block) {σ e fin} → lookupM g bm ≡ m
           → (if isNothing m then reachP n body (isOut body g) p
               else (maybe False (λ q → reachP n body (eqPos q) p) (lookupT g tab)
                     || maybe False (λ b → matchB nn d nn body bm tab p (bStmts b) (bTerm b)) m)) ≡ True
           → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tgt-m1 d n g p HP.Nothing  lk h r = out-found g (reachP-sound n body (isOut body g) p h) lk r
    tgt-m1 d n g p (HP.Just b) lk h r = tgt-or d n g p b lk (||-T h) r

    tgt-or : ∀ d n g p b {σ e fin} → lookupM g bm ≡ HP.Just b
           → maybe False (λ q → reachP n body (eqPos q) p) (lookupT g tab) ≡ True ⊎ matchB nn d nn body bm tab p (bStmts b) (bTerm b) ≡ True
           → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tgt-or d n g p b lk (inj₁ h) r = tab-reach n g p b lk h r
    tgt-or d n g p b lk (inj₂ h) r = block-sound d nn p b lk h r

    -- reaching the table's position of g
    tab-reach : ∀ n g p b {σ e fin} → lookupM g bm ≡ HP.Just b → maybe False (λ q → reachP n body (eqPos q) p) (lookupT g tab) ≡ True
              → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tab-reach n g p b lk h r = tab-q n g p (maybe-T _ (lookupT g tab) h) r

    tab-q : ∀ n g p {σ e fin} → Σ Pos (λ q → lookupT g tab ≡ HP.Just q ⊗ reachP n body (eqPos q) p ≡ True)
          → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tab-q n g p (q ⸴ (lt ⸴ h)) r = tab-found g q lt (reachP-sound n body (eqPos q) p h) r

    tab-found : ∀ g q {p σ e fin} → lookupT g tab ≡ HP.Just q → Found body (eqPos q) p → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    tab-found g q lt (q′ ⸴ (s ⸴ he)) r = lift-sil s (eq-runs (eqPos-sound q q′ he) (tab-run g q lt r))

    -- the table's entry for g, checked
    tab-run : ∀ g q {σ e fin} → lookupT g tab ≡ HP.Just q → G.Runs bs g σ e fin → C.Runs ⟪ q , σ ⟫ e fin
    tab-run g q lt r = tab-b g q (maybe-T _ (lookupM g bm) (all-in (pairOk nn body bm tab) tab (g , q) tabOk (lookupT-in g tab lt))) r

    tab-b : ∀ g q {σ e fin} → Σ Block (λ b → lookupM g bm ≡ HP.Just b ⊗ matchB nn inlineDepth nn body bm tab q (bStmts b) (bTerm b) ≡ True)
          → G.Runs bs g σ e fin → C.Runs ⟪ q , σ ⟫ e fin
    tab-b g q (b ⸴ (lb ⸴ h)) r = block-sound inlineDepth nn q b lb h r

    -- A block's code from p: a run of the blocks from it.
    block-sound : ∀ d n p b {g σ e fin} → lookupM g bm ≡ HP.Just b → matchB nn d n body bm tab p (bStmts b) (bTerm b) ≡ True
                → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    block-sound _ _ _ _ _  _ G.rCut = C.rCut
    block-sound d n p b lb h (G.rStop lk x) = blk-stop d n p b _ (same-blk lk lb) h x
    block-sound d n p b lb h (G.rStopIn lk x) = blk-in d n p b _ (same-blk lk lb) h x
    block-sound _ _ _ _ lb _ (G.rOut lk) = no-blk lk lb
    block-sound d n p b lb h (G.rBlock lk x go th) = blk-blk d n p b _ (same-blk lk lb) h x go th

    blk-blk : ∀ d n p b b′ {σ σ′ e1 nx e2 fin} → b′ ≡ b → matchB nn d n body bm tab p (bStmts b) (bTerm b) ≡ True
            → Exec σ (bStmts b′) σ′ e1 → G.Go σ′ (bTerm b′) nx → G.Then bs nx σ′ e2 fin → C.Runs ⟪ p , σ ⟫ (e1 ++ˡ e2) fin
    blk-blk d n p b .b refl h x go th = matchB-blk d n p (bStmts b) (bTerm b) h x go th

    -- The statements from p, then the end.
    matchB-blk : ∀ d n p ss t {σ σ′ e1 nx e2 fin} → matchB nn d n body bm tab p ss t ≡ True
               → Exec σ ss σ′ e1 → G.Go σ′ t nx → G.Then bs nx σ′ e2 fin → C.Runs ⟪ p , σ ⟫ (e1 ++ˡ e2) fin
    matchB-blk d (More n) p []       t h xNil go th = matchT-sound d n p t h go th
    matchB-blk d (More n) p (s ∷ ss) t h x    go th = mb-or d n p s ss t (||-T h) x go th

    mb-or : ∀ d n p s ss t {σ σ′ e1 nx e2 fin}
          → stmtAt nn d n body bm tab p s ss t ≡ True ⊎ maybe False (λ p2 → matchB nn d n body bm tab p2 (s ∷ ss) t) (nextC body p) ≡ True
          → Exec σ (s ∷ ss) σ′ e1 → G.Go σ′ t nx → G.Then bs nx σ′ e2 fin → C.Runs ⟪ p , σ ⟫ (e1 ++ˡ e2) fin
    mb-or d n p s ss t (inj₁ h) x go th = stmt-blk d n p s ss t h x go th
    mb-or d n p s ss t (inj₂ h) x go th = mb-next d n p s ss t (maybe-T _ (nextC body p) h) x go th

    mb-next : ∀ d n p s ss t {σ σ′ e1 nx e2 fin}
            → Σ Pos (λ p2 → nextC body p ≡ HP.Just p2 ⊗ matchB nn d n body bm tab p2 (s ∷ ss) t ≡ True)
            → Exec σ (s ∷ ss) σ′ e1 → G.Go σ′ t nx → G.Then bs nx σ′ e2 fin → C.Runs ⟪ p , σ ⟫ (e1 ++ˡ e2) fin
    mb-next d n p s ss t (p2 ⸴ (e ⸴ h)) x go th = lift-next e (matchB-blk d n p2 (s ∷ ss) t h x go th)

    -- The statement s made at p.
    stmt-blk : ∀ d n p s ss t {σ σ′ e1 nx e2 fin} → stmtAt nn d n body bm tab p s ss t ≡ True
             → Exec σ (s ∷ ss) σ′ e1 → G.Go σ′ t nx → G.Then bs nx σ′ e2 fin → C.Runs ⟪ p , σ ⟫ (e1 ++ˡ e2) fin
    stmt-blk d n (At (CStmt s2 ∷ rest) k) s ss t h (xCons {e = e0} {e′ = e1} x1 xs) go th =
      assoc-runs e0 e1 _ (step-stmt (eqStmt-sound s s2 (&&-l _ _ h)) x1 (matchB-blk d n (At rest k) ss t (&&-r _ _ h) xs go th))
    stmt-blk d n (Cnd (After s2 d2) u f) s ss t h (xCons {e = e0} {e′ = e1} x1 xs) go th =
      assoc-runs e0 e1 _ (step-after (eqStmt-sound s s2 (&&-l _ _ h)) x1 (matchB-blk d n (Cnd d2 u f) ss t (&&-r _ _ h) xs go th))
    stmt-blk d n (At (CLoop (For i c u) b ∷ rest) k) s ss t h (xCons {e = e0} {e′ = e1} x1 xs) go th =
      assoc-runs e0 e1 _ (step-forE (eqStmt-sound s i (&&-l _ _ h)) x1
        (matchB-blk d n (Cnd c (At b (Kloop (For i c u) b (Kseq rest k))) (At [] (Kseq rest k))) ss t (&&-r _ _ h) xs go th))
    stmt-blk d n (At [] (Kloop (For i c u) b k)) s ss t h (xCons {e = e0} {e′ = e1} x1 xs) go th =
      assoc-runs e0 e1 _ (step-forR (eqStmt-sound s u (&&-l _ _ h)) x1
        (matchB-blk d n (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) ss t (&&-r _ _ h) xs go th))
    stmt-blk d n (At (CRetCall s2 ∷ rest) k) s ss t h x go th =
      rc-nil n s s2 ss t (null-T ss (&&-l _ _ h)) (eqStmt-sound s s2 (&&-l _ _ (&&-r (null ss) _ h))) (&&-r _ _ (&&-r (null ss) _ h)) x go th

    -- What a block's end does, from p.
    matchT-sound : ∀ d n p t {σ nx e fin} → matchT nn d n body bm tab p t ≡ True → G.Go σ t nx → G.Then bs nx σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    matchT-sound d n p (TGoto g) h G.gGoto (G.tTo r) = tgt-sound d n g p h r
    matchT-sound d n p (TFall g) h G.gFall (G.tTo r) = tgt-sound d n g p h r
    matchT-sound d n p TEnd      h G.gEnd  G.tEnd    = end-found (reachP-sound n body isEnd p h)
    matchT-sound d n p (TRet xs) h G.gRet  G.tRet    = ret-found xs (reachP-sound n body (isRet xs) p h)
    matchT-sound d n p (TIf c g k) h (G.gIfT ev) (G.tTo r) = if-T d n p c g k (||-T h) ev r
    matchT-sound d n p (TIf c g k) h (G.gIfF ev) (G.tTo r) = if-F d n p c g k (||-T h) ev r
    matchT-sound d n p (TSwitch e cs) h (G.gSw ev cf) (G.tTo r) =
      sw-found d n e cs (reachP-sound n body (λ q → isSwitch nn d n body bm tab e cs q || isSwitchS nn d n body bm tab e cs q) p h) ev cf r

    -- a switch
    sw-found : ∀ d n e cs {p σ e′ fin v a} → Found body (λ q → isSwitch nn d n body bm tab e cs q || isSwitchS nn d n body bm tab e cs q) p
             → evalS σ e ≡ just v → caseFor cs (+ v) ≡ HP.Just a → G.Runs bs a σ e′ fin → C.Runs ⟪ p , σ ⟫ e′ fin
    sw-found d n e cs (q ⸴ (s ⸴ h)) ev cf r = lift-sil s (sw-or d n e cs q (||-T h) ev cf r)

    sw-or : ∀ d n e cs q {σ e′ fin v a} → isSwitch nn d n body bm tab e cs q ≡ True ⊎ isSwitchS nn d n body bm tab e cs q ≡ True
          → evalS σ e ≡ just v → caseFor cs (+ v) ≡ HP.Just a → G.Runs bs a σ e′ fin → C.Runs ⟪ q , σ ⟫ e′ fin
    sw-or d n e cs q (inj₁ h) ev cf r = sw-plain d n e cs q h ev cf r
    sw-or d n e cs q (inj₂ h) ev cf r = sw-struct d n e cs q h ev cf r

    -- to labels: each target as a goto to it
    sw-plain : ∀ d n e cs q {σ e′ fin v a} → isSwitch nn d n body bm tab e cs q ≡ True
             → evalS σ e ≡ just v → caseFor cs (+ v) ≡ HP.Just a → G.Runs bs a σ e′ fin → C.Runs ⟪ q , σ ⟫ e′ fin
    sw-plain d n e cs (At (CSwitch y ds ∷ ss) k) {σ} {v = v} {a} h ev cf r =
      sw-goto a y ds ss k (findLabel a body Kstop) refl
        (subst (λ x → evalS σ x ≡ just v) (eqE-sound e y (&&-l _ _ h)) ev)
        (subst (λ x → caseFor x (+ v) ≡ HP.Just a) (eqCases-sound cs ds (&&-l _ _ (&&-r (eqE e y) _ h))) cf)
        (tgt-sound d n a (At (CGoto a ∷ []) Kstop)
          (all-in _ (caseTargets cs) a (&&-r (eqCases cs ds) _ (&&-r (eqE e y) _ h)) (case-in cs (+ v) a cf)) r)

    -- structured: the arm the value picks
    sw-struct : ∀ d n e cs q {σ e′ fin v a} → isSwitchS nn d n body bm tab e cs q ≡ True
              → evalS σ e ≡ just v → caseFor cs (+ v) ≡ HP.Just a → G.Runs bs a σ e′ fin → C.Runs ⟪ q , σ ⟫ e′ fin
    sw-struct d n e (MkCases carms other) (At (CSwitchS y arms ∷ ss) k) {σ} {v = v} h ev cf r =
      sw-key d n (MkCases carms other) y arms ss k (subst (λ x → evalS σ x ≡ just v) (eqE-sound e y (&&-l _ _ h)) ev) cf (&&-r (eqE e y) _ h)
        (elem (+ v) (keysOf carms)) refl r

    sw-key : ∀ d n cs y arms ss k {σ e′ fin v a} → evalS σ y ≡ just v → caseFor cs (+ v) ≡ HP.Just a
           → (all (λ w → maybe False (λ a → tgtOk nn d n body bm tab a (armPos ss k (pickArm w arms))) (caseFor cs w)) (caseKeys cs)
              && maybe True (λ g → all (λ w → elem w (caseKeys cs)) (armKeys arms)
                                   && tgtOk nn d n body bm tab g (armPos ss k (pickBy (any isDefault) arms))) (caseOther cs)) ≡ True
           → (b : Bool) → elem (+ v) (caseKeys cs) ≡ b
           → G.Runs bs a σ e′ fin → C.Runs ⟪ At (CSwitchS y arms ∷ ss) k , σ ⟫ e′ fin
    sw-key d n cs y arms ss k {v = v} {a} ev cf h True ek r =
      arm-step y arms ss k (pickArm (+ v) arms) refl ev
        (tgt-sound d n a (armPos ss k (pickArm (+ v) arms))
          (maybe-at _ (caseFor cs (+ v)) cf (all-in _ (caseKeys cs) (+ v) (&&-l _ _ h) (elem-in (+ v) (caseKeys cs) ek))) r)
    sw-key d n (MkCases carms other) y arms ss k {v = v} ev cf h False ek r =
      sw-dflt d n carms other y arms ss k ev (armFor carms (+ v)) refl cf (&&-r _ _ h) ek r

    sw-dflt : ∀ d n carms other y arms ss k {σ e′ fin v a} → evalS σ y ≡ just v
            → (m : HP.Maybe Integer) → armFor carms (+ v) ≡ m → orElse m other ≡ HP.Just a
            → maybe True (λ g → all (λ w → elem w (keysOf carms)) (armKeys arms)
                                 && tgtOk nn d n body bm tab g (armPos ss k (pickBy (any isDefault) arms))) other ≡ True
            → elem (+ v) (keysOf carms) ≡ False
            → G.Runs bs a σ e′ fin → C.Runs ⟪ At (CSwitchS y arms ∷ ss) k , σ ⟫ e′ fin
    sw-dflt d n carms other y arms ss k {v = v} ev (HP.Just _) e _ _ ek _ =
      tf-no (trans (sym (in-elem (+ v) (keysOf carms) (armFor-key carms (+ v) e))) ek)
    sw-dflt d n carms (HP.Just a) y arms ss k {σ} {e′} {fin} {v} ev HP.Nothing _ refl h ek r =
      arm-step y arms ss k (pickArm (+ v) arms) refl ev
        (subst (λ m → C.Runs ⟪ armPos ss k m , σ ⟫ e′ fin)
          (sym (pick-dflt (+ v) arms (pickBy (any (isLabel (+ v))) arms) refl
                 (λ i → tf-no (trans (sym (all-in _ (armKeys arms) (+ v) (&&-l _ _ h) i)) ek))))
          (tgt-sound d n a (armPos ss k (pickBy (any isDefault) arms)) (&&-r (all (λ w → elem w (keysOf carms)) (armKeys arms)) _ h) r))

    -- a test: its condition not 0
    if-T : ∀ d n p c g k {σ e fin v}
         → reachP n body (isTest nn d n body bm tab c g k) p ≡ True ⊎ (tgtOk nn d n body bm tab g p && tgtOk nn d n body bm tab k p) ≡ True
         → evalS σ c ≡ just (1+ v) → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    if-T d n p c g k (inj₁ h) ev r = test-found-T d n c g k (reachP-sound n body (isTest nn d n body bm tab c g k) p h) ev r
    if-T d n p c g k (inj₂ h) ev r = tgt-sound d n g p (&&-l _ _ h) r

    if-F : ∀ d n p c g k {σ e fin}
         → reachP n body (isTest nn d n body bm tab c g k) p ≡ True ⊎ (tgtOk nn d n body bm tab g p && tgtOk nn d n body bm tab k p) ≡ True
         → evalS σ c ≡ just z → G.Runs bs k σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    if-F d n p c g k (inj₁ h) ev r = test-found-F d n c g k (reachP-sound n body (isTest nn d n body bm tab c g k) p h) ev r
    if-F d n p c g k (inj₂ h) ev r = tgt-sound d n k p (&&-r (tgtOk nn d n body bm tab g p) _ h) r

    test-found-T : ∀ d n c g k {p σ e fin v} → Found body (isTest nn d n body bm tab c g k) p → evalS σ c ≡ just (1+ v)
                 → G.Runs bs g σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    test-found-T d n c g k (q ⸴ (s ⸴ h)) ev r = lift-sil s (test-T d n c g k q h ev r)

    test-found-F : ∀ d n c g k {p σ e fin} → Found body (isTest nn d n body bm tab c g k) p → evalS σ c ≡ just z
                 → G.Runs bs k σ e fin → C.Runs ⟪ p , σ ⟫ e fin
    test-found-F d n c g k (q ⸴ (s ⸴ h)) ev r = lift-sil s (test-F d n c g k q h ev r)

    test-T : ∀ d n c g k q {σ e fin v} → isTest nn d n body bm tab c g k q ≡ True → evalS σ c ≡ just (1+ v)
           → G.Runs bs g σ e fin → C.Runs ⟪ q , σ ⟫ e fin
    test-T d n c g k (Cnd (Test x) t f) h ev r = test-T2 d n c g k x t f (||-T h) ev r

    test-T2 : ∀ d n c g k x t f {σ e fin v}
            → (eqE c x && (tgtOk nn d n body bm tab g t && tgtOk nn d n body bm tab k f)) ≡ True
              ⊎ (eqE (negT c) x && (tgtOk nn d n body bm tab k t && tgtOk nn d n body bm tab g f)) ≡ True
            → evalS σ c ≡ just (1+ v) → G.Runs bs g σ e fin → C.Runs ⟪ Cnd (Test x) t f , σ ⟫ e fin
    test-T2 d n c g k x t f (inj₁ h) ev r =
      C.rStep (C.sTestT (subst (λ y → evalS _ y ≡ _) (eqE-sound c x (&&-l _ _ h)) ev)) (tgt-sound d n g t (&&-l _ _ (&&-r (eqE c x) _ h)) r)
    test-T2 d n c g k x t f {σ = σ} (inj₂ h) ev r =
      C.rStep (C.sTestF (subst (λ y → evalS σ y ≡ just z) (eqE-sound (negT c) x (&&-l _ _ h)) (Neg1.negT-T (mach F σ) c ev)))
        (tgt-sound d n g f (&&-r (tgtOk nn d n body bm tab k t) _ (&&-r (eqE (negT c) x) _ h)) r)

    test-F : ∀ d n c g k q {σ e fin} → isTest nn d n body bm tab c g k q ≡ True → evalS σ c ≡ just z
           → G.Runs bs k σ e fin → C.Runs ⟪ q , σ ⟫ e fin
    test-F d n c g k (Cnd (Test x) t f) h ev r = test-F2 d n c g k x t f (||-T h) ev r

    test-F2 : ∀ d n c g k x t f {σ e fin}
            → (eqE c x && (tgtOk nn d n body bm tab g t && tgtOk nn d n body bm tab k f)) ≡ True
              ⊎ (eqE (negT c) x && (tgtOk nn d n body bm tab k t && tgtOk nn d n body bm tab g f)) ≡ True
            → evalS σ c ≡ just z → G.Runs bs k σ e fin → C.Runs ⟪ Cnd (Test x) t f , σ ⟫ e fin
    test-F2 d n c g k x t f (inj₁ h) ev r =
      C.rStep (C.sTestF (subst (λ y → evalS _ y ≡ _) (eqE-sound c x (&&-l _ _ h)) ev))
        (tgt-sound d n k f (&&-r (tgtOk nn d n body bm tab g t) _ (&&-r (eqE c x) _ h)) r)
    test-F2 d n c g k x t f {σ = σ} (inj₂ h) ev r = test-F3 d n k t r (subst (λ y → Σ ℕ (λ w → evalS σ y ≡ just (1+ w))) (eqE-sound (negT c) x (&&-l _ _ h)) (Neg1.negT-F (mach F σ) c ev))
        (&&-l _ _ (&&-r (eqE (negT c) x) _ h))

    test-F3 : ∀ d n k t {x f σ e fin} → G.Runs bs k σ e fin → Σ ℕ (λ w → evalS σ x ≡ just (1+ w))
            → tgtOk nn d n body bm tab k t ≡ True → C.Runs ⟪ Cnd (Test x) t f , σ ⟫ e fin
    test-F3 d n k t r (_ ⸴ ev) h = C.rStep (C.sTestT ev) (tgt-sound d n k t h r)

-- ---------------------------------------------------------------------------
-- The check, sound: where it passes, each run of the blocks from the entry
-- a0 (its events, its end) is a run of the structured C from its start.
module Top (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  (body : List CTree) (bs : List Block) (tab : Tab) (nn : Fuel) (a0 : Integer) where
  open Run cfg F RF Wd
  module C = CSemCore cfg F RF Wd body
  module G = Graph cfg F RF Wd

  struct-sound : checkStruct nn body bs a0 tab ≡ True → ∀ {σ e fin} → G.Runs bs a0 σ e fin → C.RunsF σ e fin
  struct-sound h r =
    Sound.tab-q cfg F RF Wd body bs tab nn (&&-r _ _ h) nn a0 (At body Kstop)
      (maybe-T _ (lookupT a0 tab) (&&-l _ _ h)) r
