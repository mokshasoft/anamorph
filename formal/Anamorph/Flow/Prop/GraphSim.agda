-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Every block propagated: where propagateChecked's
-- checks hold, a run of the function from its entry and a run of what
-- propagation gives make the same calls and end alike. Each block starts
-- from what its seed says, which holds: the modes' part by the modes'
-- check, from the block before as it would have been propagated from its
-- modes; the part the blocks before agree on, by the end of the one that
-- ran.
module Anamorph.Flow.Prop.GraphSim where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse; length)
open import Haskell.Prim using (magic)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar; iLawfulEqInteger)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst; subst₂)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Stmt
open import Data.Integer.Base using (+_)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Equal.Views using (eqE-v)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
import Anamorph.IR.Simplify.Value.Base as VB
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (predMap)
open import Anamorph.Flow.Target using (byAddr; lcMachine; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
import Anamorph.Flow.Live.Parts as LP
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.EqE using (eqE-ty; eqE-tyr)
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Assign using (Links)
open import Anamorph.Flow.Prop.Stmts using (in-filterP; in-cm-intro; in-concatMap; in-nubName; hjust-inj; module Stmts)
open import Anamorph.Flow.Prop.Flags using (module Flags)
import Anamorph.Flow.Prop.Flags as FL
open import Anamorph.Flow.Prop.Block using (all-in; all-∈R)
open import Anamorph.Flow.Prop.BlockSim
open import Anamorph.Flow.Prop.Seeds
open import Anamorph.Flow.Live.Dse using (nth-in)
open import Anamorph.Prim using (ltI)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps using (Has; lookup-has; in-filter; in-union)
import Anamorph.Prim.Names.NameMaps as NM
open import Haskell.Data.Maybe using (fromMaybe)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; keyed; lookup-keyed; lookup-in; fmapM; findWithDefault-just; member-just)

-- The two lists' In: one.
m→n : ∀ {A : Set} {x : A} {xs : List A} → In x xs → NM.In x xs
m→n in-here      = NM.in-here
m→n (in-there t) = NM.in-there (m→n t)

n→m : ∀ {A : Set} {x : A} {xs : List A} → NM.In x xs → In x xs
n→m NM.in-here      = in-here
n→m (NM.in-there t) = in-there (n→m t)

-- ---------------------------------------------------------------------------
pp-inv′ : ∀ {A : Set} {y : A} {xs ys : List A} → NM.In y xs ⊎ NM.In y ys → In y xs ⊎ In y ys
pp-inv′ (inj₁ t) = inj₁ (n→m t)
pp-inv′ (inj₂ t) = inj₂ (n→m t)

-- Where a jump goes: one of the block's successors.

go-succ : ∀ {cfg cp} {F : Floats cp} {RF Wd σ} (t : Term) {a} → Graph.Go cfg F RF Wd σ t (goTo a) → In a (succsOf t)
go-succ (TFall n)      (Graph.gFall)       = in-here
go-succ (TGoto g)      (Graph.gGoto)       = in-here
go-succ (TIf c g n)    (Graph.gIfT h)      = in-here
go-succ (TIf c g n)    (Graph.gIfF h)      = in-there in-here
go-succ (TSwitch e cs) (Graph.gSw {v = v} {a = a} h i) = case-in cs (+ v) a i

-- ---------------------------------------------------------------------------
-- A block found at its address is one of them, at that address.

found-in : ∀ (bs : List Block) (a : Integer) (b : Block) → lookupM a (byAddr bs) ≡ HM.Just b → In b bs
found-in bs a b h = lookup-in bStart a bs b h

found-at : ∀ (bs : List Block) (a : Integer) (b : Block) → lookupM a (byAddr bs) ≡ HM.Just b → bStart b ≡ a
found-at bs a b h = lookup-key bStart bs a b h

pred-nub : ∀ (p : Integer) (L : List Integer) → elem p [] ≡ True ⊎ In p (nubI [] L) → In p (nubI [] L)
pred-nub p L (inj₁ ())
pred-nub p L (inj₂ t) = t

pred-in′ : ∀ (s p : Integer) (m : AddrMap (List Integer)) → PredAt m s p → In p (nubI [] (findWithDefaultM [] s m))
pred-in′ s p m (L , lk , ix) = subst (λ z → In p (nubI [] z)) (sym (findWithDefault-just [] s m L lk)) (pred-nub p L (nubI-cover [] L p ix))

-- A block's predecessor: in its predecessors' list.
pred-in : ∀ (bs : List Block) (b : Block) (s : Integer) → In b bs → In s (succsOf (bTerm b))
        → In (bStart b) (nubI [] (findWithDefaultM [] s (predMap bs)))
pred-in bs b s ib is = pred-in′ s (bStart b) (predMap bs)
  (PM (HP.concatMap (λ b′ → HP.map (λ s′ → HT._,_ s′ (bStart b′ ∷ [])) (succsOf (bTerm b′))) bs) [] s (bStart b)
      (inj₁ (bStart b ∷ [] , n→m (in-cm-intro (λ b′ → HP.map (λ s′ → HT._,_ s′ (bStart b′ ∷ [])) (succsOf (bTerm b′))) b bs (m→n ib)
                                (m→n (in-map′ (λ s′ → HT._,_ s′ (bStart b ∷ [])) s (succsOf (bTerm b)) is))) , in-here)))

-- Lists, with Maps' In.
cm-in : ∀ {A B : Set} {y : B} (f : A → List B) (x : A) (xs : List A) → In x xs → In y (f x) → In y (HP.concatMap f xs)
cm-in f x xs i t = n→m (in-cm-intro f x xs (m→n i) (m→n t))

cm-out′ : ∀ {A B : Set} {y : B} {f : A → List B} {xs : List A} → Σ A (λ x → NM.In x xs × NM.In y (f x)) → Σ A (λ x → In x xs × In y (f x))
cm-out′ (x , i , t) = x , n→m i , n→m t

cm-out : ∀ {A B : Set} {y : B} (f : A → List B) (xs : List A) → In y (HP.concatMap f xs) → Σ A (λ x → In x xs × In y (f x))
cm-out f xs t = cm-out′ (in-concatMap f xs (m→n t))

pp-inv : ∀ {A : Set} {y : A} (xs ys : List A) → In y (xs ++ ys) → In y xs ⊎ In y ys
pp-inv xs ys t = pp-inv′ (FL.in-++-inv xs ys (m→n t))

in3′ : ∀ {A : Set} {y : A} {xs : List A} (ys zs : List A) → In y xs ⊎ In y (ys ++ zs) → In y xs ⊎ (In y ys ⊎ In y zs)
in3′ ys zs (inj₁ t) = inj₁ t
in3′ ys zs (inj₂ t) = inj₂ (pp-inv ys zs t)

in-++-inv3 : ∀ {A : Set} {y : A} (xs ys zs : List A) → In y (xs ++ ys ++ zs) → In y xs ⊎ (In y ys ⊎ In y zs)
in-++-inv3 xs ys zs t = in3′ ys zs (pp-inv xs (ys ++ zs) t)

module GraphSim (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
                (FK : Copy.FreshOK cfg pc F RF Wd′) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
                (SP : ∀ {asg env σ₁ σ₂} → Rels.Keeps cfg pc F RF asg env σ₁ σ₂ → Rels.Keeps cfg pc F RF asg (withSplits pc env) σ₁ σ₂)
                (LK : Links cfg pc) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  module O = Run cfg F RF Wd′
  open Graph cfg F RF Wd
  open Flags cfg pc F RF Wd′ using (StmtOK; OutOK)
  open Stmts cfg pc F RF Wd Wd′ FK FO pm SP LK using (CallOK; StmtIn)
  open BlockSim cfg pc F RF Wd Wd′ FK FO pm SP LK

  -- -------------------------------------------------------------------------
  -- A binding, for one eqBind says is the same

  bind-v : ∀ {σ₁ σ₂} (u v : Bind) → eqE (bVal u) (bVal v) ≡ True → ev (hyb σ₁ σ₂) (bVal u) ≡ ev (hyb σ₁ σ₂) (bVal v)
  bind-v {σ₁} {σ₂} u v p = proj₁ (VB.eqE-ok′ (mach F (hyb σ₁ σ₂)) (VB.tree (mach F (hyb σ₁ σ₂)) (bVal u)) (eqE-v (bVal u) (bVal v)) p)

  reg-ev : ∀ (σ : St) (r q : Reg) → regName r ≡ regName q → regW r ≡ regW q → ev σ (RegE r) ≡ ev σ (RegE q)
  reg-ev σ r q n w = cong₂ (λ x y → just (mod2 (bits x) (regs σ y))) w n

  bind-eq′ : ∀ {k σ₁ σ₂} (u v : Bind) → regName (bReg u) ≡ regName (bReg v) → regW (bReg u) ≡ regW (bReg v)
           → eqE (bVal u) (bVal v) ≡ True → BindOK k v σ₁ σ₂ → BindOK k u σ₁ σ₂
  bind-eq′ {k} {σ₁} {σ₂} u v n w e B =
    bind-ok (trans n (b-key B)) (b-nf B) (b-nr B) (eqE-ty (bVal u) (bVal v) e (subst (λ x → bVal v ∶ x) (sym w) (b-ty B)))
            (λ q kf pq → trans w (b-w B q kf pq))
            (trans (bind-v {σ₁} {σ₂} u v e) (trans (b-val B) (reg-ev σ₁ (bReg v) (bReg u) (sym n) (sym w))))
            (fits-same (bReg u) (bReg v) n w (b-fit B))

  bn : ∀ (u v : Bind) → eqBind u v ≡ True → (regName (bReg u) == regName (bReg v)) ≡ True
  bn u v p = HT.fst (&&-T {regName (bReg u) == regName (bReg v)} p)

  bw : ∀ (u v : Bind) → eqBind u v ≡ True → eqW (regW (bReg u)) (regW (bReg v)) ≡ True
  bw u v p = HT.fst (&&-T {eqW (regW (bReg u)) (regW (bReg v))} (HT.snd (&&-T {regName (bReg u) == regName (bReg v)} p)))

  be : ∀ (u v : Bind) → eqBind u v ≡ True → eqE (bVal u) (bVal v) ≡ True
  be u v p = HT.snd (&&-T {eqW (regW (bReg u)) (regW (bReg v))} (HT.snd (&&-T {regName (bReg u) == regName (bReg v)} p)))

  bind-eq : ∀ {k σ₁ σ₂} (u v : Bind) → eqBind u v ≡ True → BindOK k v σ₁ σ₂ → BindOK k u σ₁ σ₂
  bind-eq u v p B =
    bind-eq′ u v (eqS _ _ (bn u v p)) (eqW-sound _ _ (bw u v p)) (be u v p) B

  bind-eqr′ : ∀ {k σ₁ σ₂} (u v : Bind) → regName (bReg u) ≡ regName (bReg v) → regW (bReg u) ≡ regW (bReg v)
            → eqE (bVal u) (bVal v) ≡ True → BindOK k u σ₁ σ₂ → BindOK k v σ₁ σ₂
  bind-eqr′ {k} {σ₁} {σ₂} u v n w e B =
    bind-ok (trans (sym n) (b-key B)) (b-nf B) (b-nr B) (subst (λ x → bVal v ∶ x) w (eqE-tyr (bVal u) (bVal v) e (b-ty B)))
            (λ q kf pq → trans (sym w) (b-w B q kf pq))
            (trans (sym (bind-v {σ₁} {σ₂} u v e)) (trans (b-val B) (reg-ev σ₁ (bReg u) (bReg v) n w)))
            (fits-same (bReg v) (bReg u) (sym n) (sym w) (b-fit B))

  -- (the other way)
  bind-eqr : ∀ {k σ₁ σ₂} (u v : Bind) → eqBind u v ≡ True → BindOK k u σ₁ σ₂ → BindOK k v σ₁ σ₂
  bind-eqr u v p B =
    bind-eqr′ u v (eqS _ _ (bn u v p)) (eqW-sound _ _ (bw u v p)) (be u v p) B

  -- A constant's binding: whatever the second state.
  const-ev : ∀ (σ σ′ : St) (e : Expr) → isConstE e ≡ True → ev σ e ≡ ev σ′ e
  const-ev σ σ′ (Const w c) h = refl

  const-bind : ∀ {k σ₁ σ₂ σ₂′} (b : Bind) → isConstB b ≡ True → BindOK k b σ₁ σ₂ → BindOK k b σ₁ σ₂′
  const-bind {k} {σ₁} {σ₂} {σ₂′} b c B =
    bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B) (b-w B) (trans (const-ev (hyb σ₁ σ₂′) (hyb σ₁ σ₂) (bVal b) c) (b-val B)) (b-fit B)

  -- -------------------------------------------------------------------------
  -- The relation, for other bindings that hold

  keeps-mk : ∀ {asg env env′ σ₁ σ₂} → Keeps asg env σ₁ σ₂ → InvF σ₁ σ₂ → (∀ k b → Has k b env′ → BindOK k b σ₁ σ₂) → Keeps asg env′ σ₁ σ₂
  keeps-mk K I B = keeps (r-mem K) (r-ok₁ K) (r-ok₂ K) (r-real K) (r-unas K) B (λ k q kf pq n → inj₁ (I k q kf pq))

  -- -------------------------------------------------------------------------
  -- What the checks say of a block

  clean-e : ∀ (asg : List String) (e : Expr) → cleanE asg e ≡ True → Clean asg e
  clean-e asg e h r i = not-T (all-∈R (λ r′ → notElem (regName r′) asg) (regsOf e) r h i)

  clean-s′ : ∀ (asg : List String) (s : Stmt) → isRetCopy s ≡ True ⊎ (all (cleanE asg) (stmtExprs s) && all (λ r → not (pcVirtual pc (regName r))) (setRegs s)) ≡ True
           → StmtOK asg s ⊎ isRetCopy s ≡ True
  clean-s′ asg s (inj₁ t) = inj₂ t
  clean-s′ asg s (inj₂ h) =
    inj₁ ((λ e i → clean-e asg e (all-in (cleanE asg) (stmtExprs s) e (HT.fst (&&-T h)) i))
         , (λ r i → not-T (all-∈R (λ r′ → not (pcVirtual pc (regName r′))) (setRegs s) r (HT.snd (&&-T {all (cleanE asg) (stmtExprs s)} h)) i)))

  clean-s : ∀ (asg : List String) (s : Stmt) → cleanStmt pc asg s ≡ True → StmtOK asg s ⊎ isRetCopy s ≡ True
  clean-s asg s h = clean-s′ asg s (||-T {isRetCopy s} h)

  clean-out : ∀ (asg : List String) (b : Block) → cleanOut pc asg b ≡ True → OutOK asg (bStmts b)
  clean-out asg b h s i = clean-s asg s (all-in (cleanStmt pc asg) (bStmts b) s (HT.fst (&&-T h)) i)

  clean-term : ∀ (asg : List String) (b : Block) → cleanOut pc asg b ≡ True → ∀ x → NM.In x (termExprs (bTerm b)) → Clean asg x
  clean-term asg b h x i = clean-e asg x (all-in (cleanE asg) (termExprs (bTerm b)) x (HT.snd (&&-T {all (cleanStmt pc asg) (bStmts b)} h)) i)

  -- widthsOK: a flag a block reads, at the register model's width.
  one-w′ : ∀ (r : Reg) (m : HM.Maybe Reg) → pcRegAt pc (regName r) ≡ m → (not True || maybe False (λ r2 → eqW (regW r) (regW r2)) m) ≡ True
         → Σ Reg (λ q → pcRegAt pc (regName r) ≡ HM.Just q × regW r ≡ regW q)
  one-w′ r HM.Nothing  e ()
  one-w′ r (HM.Just q) e h = q , e , eqW-sound (regW r) (regW q) h

  one-w : ∀ (r : Reg) → keptFlag pc (regName r) ≡ True → oneWidth pc r ≡ True
        → Σ Reg (λ q → pcRegAt pc (regName r) ≡ HM.Just q × regW r ≡ regW q)
  one-w r kf h = one-w′ r (pcRegAt pc (regName r)) refl (subst (λ x → (not x || maybe False (λ r2 → eqW (regW r) (regW r2)) (pcRegAt pc (regName r))) ≡ True) kf h)

  flag-a′ : ∀ (b : Block) (r : Reg) (s : Stmt) → In s (bStmts b) → Σ Expr (λ e → In e (stmtExprs s) × In r (regsOf e)) → In r (blockRegs b)
  flag-a′ b r s is (e , ie , t) =
    in-++l _ _ (cm-in regsOf e (blockExprs b) (in-++l _ _ (cm-in stmtExprs s (bStmts b) is ie)) t)

  flag-a : ∀ (b : Block) (r : Reg) → Σ Stmt (λ s → In s (bStmts b) × In r (HP.concatMap regsOf (stmtExprs s))) → In r (blockRegs b)
  flag-a b r (s , is , t) = flag-a′ b r s is (cm-out regsOf (stmtExprs s) t)

  flag-b : ∀ (b : Block) (r : Reg) → Σ Expr (λ e → In e (termExprs (bTerm b)) × In r (regsOf e)) → In r (blockRegs b)
  flag-b b r (e , ie , t) = in-++l _ _ (cm-in regsOf e (blockExprs b) (in-++r (HP.concatMap stmtExprs (bStmts b)) _ ie) t)

  flag-reg′ : ∀ (b : Block) (r : Reg)
            → In r (HP.concatMap (λ s → HP.concatMap regsOf (stmtExprs s)) (bStmts b)) ⊎ (In r (HP.concatMap regsOf (termExprs (bTerm b))) ⊎ In r (HP.concatMap setRegs (bStmts b)))
            → In r (blockRegs b)
  flag-reg′ b r (inj₁ t)        = flag-a b r (cm-out (λ s → HP.concatMap regsOf (stmtExprs s)) (bStmts b) t)
  flag-reg′ b r (inj₂ (inj₁ t)) = flag-b b r (cm-out regsOf (termExprs (bTerm b)) t)
  flag-reg′ b r (inj₂ (inj₂ t)) = in-++r (HP.concatMap regsOf (blockExprs b)) _ t

  flag-reg : ∀ (b : Block) (r : Reg) → NM.In r (blockFlags pc b) → In r (blockRegs b)
  flag-reg b r t = flag-reg′ b r (in-++-inv3 (HP.concatMap (λ s → HP.concatMap regsOf (stmtExprs s)) (bStmts b))
                     (HP.concatMap regsOf (termExprs (bTerm b))) (HP.concatMap setRegs (bStmts b))
                     (LP.in-filter (λ r′ → keptFlag pc (regName r′)) r _ (n→m (in-nubName [] _ t))))

  widths-flags : ∀ (bs : List Block) (b : Block) → widthsOK pc bs ≡ True → In b bs → FlagsW b
  widths-flags bs b h ib r t =
    one-w r (flag-kept b r t) (all-in (oneWidth pc) (blockRegs b) r (all-in (λ b′ → all (oneWidth pc) (blockRegs b′)) bs b h (m→n ib)) (m→n (flag-reg b r t)))

  -- -------------------------------------------------------------------------
  -- What a subEnv check gives

  eqmb-ok : ∀ {σ₁ σ₂} (k : String) (u : Bind) (y : Env) (m : HM.Maybe Bind) → lookupNM k y ≡ m → eqMB m u ≡ True
          → (∀ k′ b → Has k′ b y → BindOK k′ b σ₁ σ₂) → BindOK k u σ₁ σ₂
  eqmb-ok k u y HM.Nothing  e () B
  eqmb-ok k u y (HM.Just c) e p B = bind-eqr c u p (B k c (lookup-has k y c e))

  sub-ok : ∀ {σ₁ σ₂} (x y : Env) → subEnv x y ≡ True → (∀ k b → Has k b y → BindOK k b σ₁ σ₂) → ∀ k u → Has k u x → BindOK k u σ₁ σ₂
  sub-ok x y h B k u t =
    eqmb-ok k u y (lookupNM k y) refl (all-in (λ kv → eqMB (lookupNM (HT.fst kv) y) (HT.snd kv)) x (HT._,_ k u) h t) B

  -- What the blocks before agree on: what the one that ran ends with.
  mutual
    agree-all′ : ∀ {σ₁ σ₂} (e x : Env) (xs : List Env) (v : Env) → In v (e ∷ x ∷ xs) → (∀ k b → Has k b v → BindOK k b σ₁ σ₂)
               → ∀ k u → AgreeAt e (agreeAll x xs) k u → BindOK k u σ₁ σ₂
    agree-all′ e x xs .e in-here      B k u (i , w , lk , q) = B k u (m→n i)
    agree-all′ e x xs v  (in-there t) B k u (i , w , lk , q) = bind-eq u w q (agree-all x xs v t B k w (lookup-has k (agreeAll x xs) w lk))

    agree-all : ∀ {σ₁ σ₂} (e : Env) (es : List Env) (v : Env) → In v (e ∷ es) → (∀ k b → Has k b v → BindOK k b σ₁ σ₂)
              → ∀ k u → Has k u (agreeAll e es) → BindOK k u σ₁ σ₂
    agree-all e []       .e in-here      B k u h = B k u h
    agree-all e []       v  (in-there ()) B k u h
    agree-all e (x ∷ xs) v  t            B k u h = agree-all′ e x xs v t B k u (agree-in e (agreeAll x xs) k u (n→m h))

  fmapM-just : ∀ {A B : Set} (f : A → B) (m : HM.Maybe A) {y : B} → fmapM f m ≡ HM.Just y → Σ A (λ x → m ≡ HM.Just x × f x ≡ y)
  fmapM-just f HM.Nothing  ()
  fmapM-just f (HM.Just x) refl = x , refl , refl

  fmapM-none : ∀ {A B C : Set} (f : A → B) (g : A → C) (m : HM.Maybe A) → fmapM f m ≡ HM.Nothing → fmapM g m ≡ HM.Nothing
  fmapM-none f g HM.Nothing  h = refl
  fmapM-none f g (HM.Just x) ()

  no-has : ∀ {A : Set} (k : String) (b : A) → Has k b emptyNM → HP.⊥
  no-has k b ()

  fwd-none : ∀ {A : Set} (d : A) (a : Integer) (m : AddrMap A) → lookupM a m ≡ HM.Nothing → findWithDefaultM d a m ≡ d
  fwd-none d a m h = cong (fromMaybe d) h

  if-no : ∀ {A : Set} {P : A → Set} (c : Bool) (x y : A) → c ≡ False → P (if c then x else y) → P y
  if-no False x y e h = h

  and-F : ∀ (a b : Bool) → a ≡ True → (not a && b) ≡ False
  and-F True b e = refl

  go-ret : ∀ {σ t xs} → Go σ t (goRet xs) → t ≡ TRet xs
  go-ret gRet = refl

  -- -------------------------------------------------------------------------
  -- One function

  module Fn (CO : CallOK) (entry : Integer) (seeds : AddrMap Env) (bs : List Block) where
    open SeedsOf pc entry seeds (predMap bs)

    asg : List String
    asg = assigned pc bs

    ALL : List SB
    ALL = seedsGo emptyM bs

    bs′ : List Block
    bs′ = HP.map outOf ALL

    KS : SB → Integer
    KS sb = bStart (HT.snd sb)

    LA : Integer → HM.Maybe SB
    LA a = lookupM a (keyed KS id ALL)

    insAt : Integer → Env
    insAt a = findWithDefaultM emptyNM a seeds

    -- By address, in both.
    map-keyed : ∀ (g : SB → Block) (xs : List SB) → (∀ x → bStart (g x) ≡ KS x)
              → HP.map (λ b → HT._,_ (bStart b) b) (HP.map g xs) ≡ HP.map (λ x → HT._,_ (KS x) (g x)) xs
    map-keyed g []       E = refl
    map-keyed g (x ∷ xs) E = cong₂ _∷_ (cong (λ z → HT._,_ z (g x)) (E x)) (map-keyed g xs E)

    look-in : ∀ a → lookupM a (byAddr bs) ≡ fmapM HT.snd (LA a)
    look-in a =
      trans (cong (λ z → lookupM a (byAddr z)) (sym (snd-seeds emptyM bs)))
            (trans (cong (λ z → lookupM a (fromListM z)) (map-keyed HT.snd ALL (λ x → refl))) (lookup-keyed KS HT.snd a ALL))

    look-out : ∀ a → lookupM a (byAddr bs′) ≡ fmapM outOf (LA a)
    look-out a = trans (cong (λ z → lookupM a (fromListM z)) (map-keyed outOf ALL (λ x → refl))) (lookup-keyed KS outOf a ALL)

    found : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → Σ SB (λ sb → LA a ≡ HM.Just sb × HT.snd sb ≡ b)
    found a b h = fmapM-just HT.snd (LA a) (trans (sym (look-in a)) h)

    not-found : ∀ a → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr bs′) ≡ HM.Nothing
    not-found a h = trans (look-out a) (fmapM-none HT.snd outOf (LA a) (trans (sym (look-in a)) h))

    out-found : ∀ a sb → LA a ≡ HM.Just sb → lookupM a (byAddr bs′) ≡ HM.Just (outOf sb)
    out-found a sb h = trans (look-out a) (cong (fmapM outOf) h)

    sb-in : ∀ a sb → LA a ≡ HM.Just sb → In sb ALL
    sb-in a sb h = lookup-in KS a ALL sb h

    sb-at : ∀ a sb → LA a ≡ HM.Just sb → KS sb ≡ a
    sb-at a sb h = lookup-key KS ALL a sb h

    in-bs : ∀ sb → In sb ALL → In (HT.snd sb) bs
    in-bs sb i = subst (In (HT.snd sb)) (snd-seeds emptyM bs) (in-map′ HT.snd sb ALL i)

    -- -----------------------------------------------------------------------
    -- What is asked

    record Checks : Set where
      constructor checks
      field
        ch-widths : widthsOK pc bs ≡ True
        ch-modes  : modesOK pc asg entry bs seeds ≡ True
        ch-clean  : all (cleanOut pc asg) (propagateAll pc entry seeds bs) ≡ True
        ch-nodup  : NoDupK bStart bs
        ch-stmts  : ∀ b → In b bs → ∀ s → NM.In s (bStmts b) → StmtIn asg s
        ch-term   : ∀ b → In b bs → TermIn (bTerm b)
    open Checks public

    -- What the modes along a run need (the modes' pass asks no more).
    record MChecks : Set where
      constructor mchecks
      field
        mc-widths : widthsOK pc bs ≡ True
        mc-modes  : modesOK pc asg entry bs seeds ≡ True
        mc-stmts  : ∀ b → In b bs → ∀ s → NM.In s (bStmts b) → StmtIn asg s
        mc-term   : ∀ b → In b bs → TermIn (bTerm b)
    open MChecks public

    mch : Checks → MChecks
    mch C = mchecks (ch-widths C) (ch-modes C) (ch-stmts C) (ch-term C)

    Modes : Integer → St → St → Set
    Modes a σ₁ σ₂ = ∀ k b → Has k b (insAt a) → BindOK k b σ₁ σ₂

    record Ent (a : Integer) (σ₁ σ₂ : St) : Set where
      constructor ent
      field
        e-base  : Keeps asg emptyNM σ₁ σ₂
        e-invf  : InvF σ₁ σ₂
        e-modes : ∀ x → lookupM a (byAddr bs) ≡ HM.Just x → Modes a σ₁ σ₂
        e-seed  : ∀ sb → LA a ≡ HM.Just sb → Keeps asg (HT.fst sb) σ₁ σ₂
    open Ent public

    -- The modes along a run alone: what the modes' pass needs.
    record MEnt (a : Integer) (σ₁ σ₂ : St) : Set where
      constructor ment
      field
        m-base  : Keeps asg emptyNM σ₁ σ₂
        m-invf  : InvF σ₁ σ₂
        m-modes : ∀ x → lookupM a (byAddr bs) ≡ HM.Just x → Modes a σ₁ σ₂
    open MEnt public

    ment-of : ∀ {a σ₁ σ₂} → Ent a σ₁ σ₂ → MEnt a σ₁ σ₂
    ment-of E = ment (e-base E) (e-invf E) (e-modes E)

    uniq : Checks → UniqK KS ALL
    uniq C = nodup-uniq KS ALL (nodup-snd ALL (subst (NoDupK bStart) (sym (snd-seeds emptyM bs)) (ch-nodup C)))

    -- -----------------------------------------------------------------------
    -- The modes on entry

    entry-m : ∀ {σ₁ σ₂} → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂) → (m : HM.Maybe Env) → lookupM entry seeds ≡ m
            → maybe True (λ e → subEnv e (modesAtCalls pc)) m ≡ True → Modes entry σ₁ σ₂
    entry-m MA HM.Nothing  q h k b t = magic (no-has k b (subst (Has k b) (fwd-none emptyNM entry seeds q) t))
    entry-m MA (HM.Just x) q h k b t = sub-ok x (modesAtCalls pc) h MA k b (subst (Has k b) (findWithDefault-just emptyNM entry seeds x q) t)

    entry-modes : ∀ {σ₁ σ₂} → MChecks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂) → Modes entry σ₁ σ₂
    entry-modes C MA = entry-m MA (lookupM entry seeds) refl (HT.fst (&&-T (mc-modes C)))

    entry-seed : ∀ (ends : AddrMap Env) (ps : List Integer) k u → Has k u (seedOf entry seeds ends entry ps) → Has k u (insAt entry)
    entry-seed ends []       k u h = h
    entry-seed ends (q ∷ qs) k u h =
      if-no {P = Has k u} _ _ (insAt entry) (and-F (entry == entry) _ (eqReflexivity entry)) h

    -- -----------------------------------------------------------------------
    -- A block, from its modes alone

    mode-block : MChecks → ∀ b → In b bs → lookupM (bStart b) (byAddr bs) ≡ HM.Just b → modeBlockOK pc asg bs seeds b (insAt (bStart b)) ≡ True
    mode-block C b ib lk =
      subst (λ m → modeAtOK pc asg bs seeds m ≡ True) lk
        (all-in (λ b′ → modeAtOK pc asg bs seeds (lookupM (bStart b′) (byAddr bs))) bs b
                (HT.snd (&&-T {maybe True (λ e → subEnv e (modesAtCalls pc)) (lookupM entry seeds)} (mc-modes C))) (m→n ib))

    mb-succ : ∀ (b : Block) → modeBlockOK pc asg bs seeds b (insAt (bStart b)) ≡ True
            → all (succOK bs seeds (modeOut pc seeds (bStart b) b)) (succsOf (bTerm b)) ≡ True
    mb-succ b h = HT.fst (&&-T h)

    mb-clean : ∀ (b : Block) → modeBlockOK pc asg bs seeds b (insAt (bStart b)) ≡ True
             → cleanOut pc asg (fst (propagateBlock pc (insAt (bStart b)) b)) ≡ True
    mb-clean b h = HT.snd (&&-T {all (succOK bs seeds (modeOut pc seeds (bStart b) b)) (succsOf (bTerm b))} h)

    hyp : MChecks → ∀ {σ₁ σ₁′ σ₂ e nx} (b : Block) → In b bs → lookupM (bStart b) (byAddr bs) ≡ HM.Just b → MEnt (bStart b) σ₁ σ₂
        → Exec σ₁ (bStmts b) σ₁′ e → Go σ₁′ (bTerm b) nx
        → BlockOut asg b (foldl (step pc) (HT._,_ [] (entryEnv (insAt (bStart b)) b)) (bStmts b)) σ₁′ σ₂ e nx
    hyp C b ib lk E x g =
      block-sim CO {asg} (insAt (bStart b)) b (keeps-mk (m-base E) (m-invf E) (m-modes E b lk)) (m-invf E) (widths-flags bs b (mc-widths C) ib)
        (mc-stmts C b ib) (mc-term C b ib)
        (clean-out asg (fst (propagateBlock pc (insAt (bStart b)) b)) (mb-clean b (mode-block C b ib lk)))
        (clean-term asg (fst (propagateBlock pc (insAt (bStart b)) b)) (mb-clean b (mode-block C b ib lk))) x g

    -- What the block would end with from its modes alone: of the modes, the constants.
    out-ok : ∀ {σ₁′ σ₂h σ₂′} (b : Block) → Keeps asg (snd (propagateBlock pc (insAt (bStart b)) b)) σ₁′ σ₂h
           → ∀ k c → Has k c (modeOut pc seeds (bStart b) b) → BindOK k c σ₁′ σ₂′
    out-ok b K k c t =
      const-bind c (HT.snd (&&-T {elem k (pcModes pc)}
                     (in-filterP (λ kv → elem (HT.fst kv) (pcModes pc) && isConstB (HT.snd kv)) (snd (propagateBlock pc (insAt (bStart b)) b)) t)))
        (r-bind K k c (in-filter (λ kv → elem (HT.fst kv) (pcModes pc) && isConstB (HT.snd kv)) (HT._,_ k c) (snd (propagateBlock pc (insAt (bStart b)) b)) t))

    succ-m : ∀ {σ₁′ σ₂′} (s : Integer) (out : Env) → (∀ k c → Has k c out → BindOK k c σ₁′ σ₂′)
           → (m : HM.Maybe Env) → lookupM s seeds ≡ m → maybe True (λ es → subEnv es out) m ≡ True → Modes s σ₁′ σ₂′
    succ-m s out O HM.Nothing  q h k b t = magic (no-has k b (subst (Has k b) (fwd-none emptyNM s seeds q) t))
    succ-m s out O (HM.Just x) q h k b t = sub-ok x out h O k b (subst (Has k b) (findWithDefault-just emptyNM s seeds x q) t)

    succ-at : ∀ (s : Integer) (out : Env) (y : Block) → lookupM s (byAddr bs) ≡ HM.Just y → succOK bs seeds out s ≡ True
            → maybe True (λ es → subEnv es out) (lookupM s seeds) ≡ True
    succ-at s out y ly h = subst (λ z → (not z || maybe True (λ es → subEnv es out) (lookupM s seeds)) ≡ True) (member-just s (byAddr bs) y ly) h

    -- The modes of a block after: the modes' check.
    succ-modes : MChecks → ∀ {σ₁ σ₁′ σ₂ e s} (b : Block) → In b bs → lookupM (bStart b) (byAddr bs) ≡ HM.Just b → MEnt (bStart b) σ₁ σ₂
               → Exec σ₁ (bStmts b) σ₁′ e → Go σ₁′ (bTerm b) (goTo s) → ∀ σ₂′ y → lookupM s (byAddr bs) ≡ HM.Just y → Modes s σ₁′ σ₂′
    succ-modes C {s = s} b ib lk E x g σ₂′ y ly =
      succ-m s (modeOut pc seeds (bStart b) b) (out-ok b (o-keeps (hyp C b ib lk E x g))) (lookupM s seeds) refl
        (succ-at s (modeOut pc seeds (bStart b) b) y ly
           (all-in (succOK bs seeds (modeOut pc seeds (bStart b) b)) (succsOf (bTerm b)) s (mb-succ b (mode-block C b ib lk)) (m→n (go-succ (bTerm b) g))))

    -- The block after: the modes along a run, from the modes' check alone.
    mnext : MChecks → ∀ {σ₁ σ₁′ σ₂ e s} (b : Block) → In b bs → lookupM (bStart b) (byAddr bs) ≡ HM.Just b → MEnt (bStart b) σ₁ σ₂
          → Exec σ₁ (bStmts b) σ₁′ e → Go σ₁′ (bTerm b) (goTo s) → Σ St (λ σ₂′ → MEnt s σ₁′ σ₂′)
    mnext C b ib lk E x g =
      o-st (hyp C b ib lk E x g) ,
        ment (keeps-mk (o-keeps (hyp C b ib lk E x g)) (o-invf (hyp C b ib lk E x g)) (λ k b ()))
             (o-invf (hyp C b ib lk E x g))
             (λ y ly → succ-modes C b ib lk E x g (o-st (hyp C b ib lk E x g)) y ly)

    -- -----------------------------------------------------------------------
    -- The seed of a block after

    module SeedM {σ₁ σ₂ : St} (C : Checks) (ends : AddrMap Env) (EO : EndsOK ALL ends) (s p : Integer) (sbp : SB)
                 (ip : In sbp ALL) (kp : KS sbp ≡ p) (B : ∀ k b → Has k b (endOf sbp) → BindOK k b σ₁ σ₂) (M : Modes s σ₁ σ₂) where

      end-is : ∀ v → Σ SB (λ sb′ → In sb′ ALL × (KS sb′ ≡ p × v ≡ endOf sb′)) → v ≡ endOf sbp
      end-is v (sb′ , i′ , k′ , q) = trans q (cong endOf (uniq C sb′ sbp i′ ip (trans k′ (sym kp))))

      end-in′ : ∀ (es : List Env) → Σ Env (λ v → lookupM p ends ≡ HM.Just v × In v es) → In (endOf sbp) es
      end-in′ es (v , lk , i) = subst (λ z → In z es) (end-is v (EO p v lk)) i

      end-in : ∀ (qs : List Integer) (es : List Env) → allJust (HP.map (λ q → lookupM q ends) qs) ≡ HM.Just es → In p qs → In (endOf sbp) es
      end-in qs es h t = end-in′ es (allJust-in (λ q → lookupM q ends) qs es p h t)

      agree-u : ∀ k u (e : Env) (es : List Env) → In (endOf sbp) (e ∷ es) → NM.In (HT._,_ k u) (insAt s) ⊎ NM.In (HT._,_ k u) (agreeAll e es)
              → BindOK k u σ₁ σ₂
      agree-u k u e es i (inj₁ h) = M k u h
      agree-u k u e es i (inj₂ h) = agree-all e es (endOf sbp) i B k u h

      agree-m : ∀ k u (qs : List Integer) → In p qs → (mj : HM.Maybe (List Env)) → allJust (HP.map (λ q → lookupM q ends) qs) ≡ mj
              → Has k u (agreeOf (insAt s) mj) → BindOK k u σ₁ σ₂
      agree-m k u qs t HM.Nothing         q h = M k u h
      agree-m k u qs t (HM.Just [])       q h = M k u h
      agree-m k u qs t (HM.Just (e ∷ es)) q h = agree-u k u e es (end-in qs (e ∷ es) q t) (in-union (HT._,_ k u) (insAt s) (agreeAll e es) h)

      seed-c : ∀ k u (qs : List Integer) → In p qs → (c : Bool)
             → Has k u (if c then agreeOf (insAt s) (allJust (HP.map (λ q → lookupM q ends) qs)) else insAt s) → BindOK k u σ₁ σ₂
      seed-c k u qs t True  h = agree-m k u qs t (allJust (HP.map (λ q → lookupM q ends) qs)) refl h
      seed-c k u qs t False h = M k u h

      seed-ok : ∀ k u (ps : List Integer) → In p ps → Has k u (seedOf entry seeds ends s ps) → BindOK k u σ₁ σ₂
      seed-ok k u (q ∷ qs) t h = seed-c k u (q ∷ qs) t (not (s == entry) && all (λ q′ → ltI q′ s) (q ∷ qs)) h

    -- -----------------------------------------------------------------------
    -- The relation on entry to each block

    ent0-seed : ∀ {σ₁ σ₂} → Checks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂) → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂
              → ∀ sb → LA entry ≡ HM.Just sb → SeedFrom ALL sb → Keeps asg (HT.fst sb) σ₁ σ₂
    ent0-seed C MA K I sb La (ends , EO , q) =
      keeps-mk K I (λ k u h → entry-modes (mch C) MA k u
        (entry-seed ends (predsOf entry) k u (subst (λ a → Has k u (seedAt ends a)) (sb-at entry sb La) (subst (Has k u) q h))))

    ent0 : ∀ {σ₁ σ₂} → Checks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂) → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → Ent entry σ₁ σ₂
    ent0 C MA K I = ent K I (λ x lk → entry-modes (mch C) MA) (λ sb La → ent0-seed C MA K I sb La (seed-from bs sb (sb-in entry sb La)))

    ment0 : ∀ {σ₁ σ₂} → MChecks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂) → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → MEnt entry σ₁ σ₂
    ment0 C MA K I = ment K I (λ x lk → entry-modes C MA)

    -- After a block: from its end, and the modes.
    ent-seed : ∀ {σ₁ σ₂} → Checks → ∀ (s : Integer) (sbp : SB) → In sbp ALL → In (KS sbp) (predsOf s)
             → (∀ k b → Has k b (endOf sbp) → BindOK k b σ₁ σ₂) → Modes s σ₁ σ₂ → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂
             → ∀ sb → LA s ≡ HM.Just sb → SeedFrom ALL sb → Keeps asg (HT.fst sb) σ₁ σ₂
    ent-seed C s sbp ip pr B M K I sb Ls (ends , EO , q) =
      keeps-mk K I (λ k u h → SeedM.seed-ok C ends EO s (KS sbp) sbp ip refl B M k u (predsOf s) pr
        (subst (λ a → Has k u (seedAt ends a)) (sb-at s sb Ls) (subst (Has k u) q h)))

    look-sb : ∀ a sb → LA a ≡ HM.Just sb → lookupM (KS sb) (byAddr bs) ≡ HM.Just (HT.snd sb)
    look-sb a sb La = trans (look-in (KS sb)) (cong (fmapM HT.snd) (subst (λ z → LA z ≡ HM.Just sb) (sym (sb-at a sb La)) La))

    -- The relation on entry to the block after.
    ent-next : Checks → ∀ {a σ₁ σ₁′ σ₂ σ₂′ e s} (sb : SB) → LA a ≡ HM.Just sb → Ent a σ₁ σ₂
             → Exec σ₁ (bStmts (HT.snd sb)) σ₁′ e → Go σ₁′ (bTerm (HT.snd sb)) (goTo s)
             → Keeps asg (endOf sb) σ₁′ σ₂′ → InvF σ₁′ σ₂′ → Ent s σ₁′ σ₂′
    ent-next C {a} {σ₂′ = σ₂′} {s = s} sb La E x g K′ I′ =
      ent (keeps-mk K′ I′ (λ k b ())) I′
          (λ y ly → succ-modes (mch C) (HT.snd sb) (in-bs sb (sb-in a sb La)) (look-sb a sb La) (ment-of (subst (λ z → Ent z _ _) (sym (sb-at a sb La)) E)) x g σ₂′ y ly)
          (λ sbs Ls → ent-seed C s sb (sb-in a sb La) (pred-in bs (HT.snd sb) s (in-bs sb (sb-in a sb La)) (go-succ (bTerm (HT.snd sb)) g))
                        (r-bind K′)
                        (succ-modes (mch C) (HT.snd sb) (in-bs sb (sb-in a sb La)) (look-sb a sb La) (ment-of (subst (λ z → Ent z _ _) (sym (sb-at a sb La)) E)) x g σ₂′
                           (HT.snd sbs) (trans (look-in s) (cong (fmapM HT.snd) Ls)))
                        (keeps-mk K′ I′ (λ k b ())) I′ sbs Ls (seed-from bs sbs (sb-in s sbs Ls)))

    -- -----------------------------------------------------------------------
    -- How the runs end, alike

    RetArgs : List Arg → St → List Arg → St → Set
    RetArgs xs σ₁ ys σ₂ =
      Σ (Expr → Expr) (λ g → (ys ≡ HP.map (λ a → MkArg (argReg a) (g (argVal a))) xs)
                             × (∀ a → NM.In a xs → ∀ {v} → evalS σ₁ (argVal a) ≡ just v → evalS σ₂ (g (argVal a)) ≡ just v))

    data PMatch : Final → Final → Set where
      pRet : ∀ {xs ys σ₁ σ₂} → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → RetArgs xs σ₁ ys σ₂ → PMatch (fRet xs σ₁) (fRet ys σ₂)
      pEnd : ∀ {σ₁ σ₂} → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → PMatch (fEnd σ₁) (fEnd σ₂)
      pOut : ∀ {a σ₁ σ₂} → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → PMatch (fOut a σ₁) (fOut a σ₂)
      pCut : PMatch fCut fCut

    all-out : propagateAll pc entry seeds bs ≡ bs′
    all-out = go-seeds emptyM bs

    clean-sb : Checks → ∀ a sb → LA a ≡ HM.Just sb → cleanOut pc asg (outOf sb) ≡ True
    clean-sb C a sb La = all-in (cleanOut pc asg) bs′ (outOf sb) (subst (λ (z : List Block) → all (cleanOut pc asg) z ≡ True) all-out (ch-clean C)) (m→n (in-map′ outOf sb ALL (sb-in a sb La)))

    -- A value returned: the same.
    ret-in : ∀ (g : Expr → Expr) (xs : List Arg) (a : Arg) → NM.In a xs → NM.In (g (argVal a)) (HP.map argVal (HP.map (λ a′ → MkArg (argReg a′) (g (argVal a′))) xs))
    ret-in g xs a i = m→n (in-map′ argVal (MkArg (argReg a) (g (argVal a))) _ (in-map′ (λ a′ → MkArg (argReg a′) (g (argVal a′))) a xs (n→m i)))

    arg-in : ∀ (xs : List Arg) (a : Arg) → NM.In a xs → NM.In (argVal a) (HP.map argVal xs)
    arg-in xs a i = m→n (in-map′ argVal a xs (n→m i))

    ret-vals : Checks → ∀ {a σ₁′ σ₂′ xs} (sb : SB) → LA a ≡ HM.Just sb → bTerm (HT.snd sb) ≡ TRet xs → (K′ : Keeps asg (endOf sb) σ₁′ σ₂′)
             → ∀ x → NM.In x xs → ∀ {v} → evalS σ₁′ (argVal x) ≡ just v → evalS σ₂′ (GoM.sf K′ (argVal x)) ≡ just v
    ret-vals C {a} {xs = xs} sb La tr K′ x i h =
      GoM.tval K′ (argVal x)
        (ch-term C (HT.snd sb) (in-bs sb (sb-in a sb La)) (argVal x) (subst (λ t → NM.In (argVal x) (termExprs t)) (sym tr) (arg-in xs x i)))
        (clean-term asg (outOf sb) (clean-sb C a sb La) (GoM.sf K′ (argVal x))
           (subst (λ t → NM.In (GoM.sf K′ (argVal x)) (termExprs (mapTerm (GoM.sf K′) t))) (sym tr) (ret-in (GoM.sf K′) xs x i)))
        h

    -- -----------------------------------------------------------------------
    -- A run, and the run of what propagation gives

    gto : ∀ {a σ₂ e fin} → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ e fin₂ × PMatch fin fin₂) → Σ Final (λ fin₂ → OG.Then bs′ (goTo a) σ₂ e fin₂ × PMatch fin fin₂)
    gto (fin₂ , r , p) = fin₂ , tTo r , p

    gfin : ∀ (a : Integer) (sb : SB) → LA a ≡ HM.Just sb → ∀ {σ₂ σ₂′ e e′ nx′ fin}
         → O.Exec σ₂ (bStmts (outOf sb)) σ₂′ e → OG.Go σ₂′ (bTerm (outOf sb)) nx′
         → Σ Final (λ fin₂ → OG.Then bs′ nx′ σ₂′ e′ fin₂ × PMatch fin fin₂)
         → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ (e ++ˡ e′) fin₂ × PMatch fin fin₂)
    gfin a sb La ran go (fin₂ , th , p) = fin₂ , rBlock (out-found a sb La) ran go th , p

    mutual
      gsim : Checks → ∀ {a σ₁ σ₂ e fin} → Runs bs a σ₁ e fin → Ent a σ₁ σ₂ → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ e fin₂ × PMatch fin fin₂)
      gsim C rCut E = fCut , rCut , pCut
      gsim C {a} {σ₁} {σ₂} (rOut nf) E = fOut a σ₂ , rOut (not-found a nf) , pOut (e-base E) (e-invf E)
      gsim C {a} (rBlock {b = b} lk x g th) E = gblock C a b x g th E (found a b lk)
      gsim C {a} (rStop {b = b} lk x) E = gstop C a b x E (found a b lk)
      gsim C {a} (rStopIn {b = b} lk x) E = gstopIn C a b x E (found a b lk)

      -- Cut inside a call of the statements.
      gstopIn : Checks → ∀ (a : Integer) (b : Block) {σ₁ σ₂ e} → ExecCut σ₁ (bStmts b) e
              → Ent a σ₁ σ₂ → Σ SB (λ sb → LA a ≡ HM.Just sb × HT.snd sb ≡ b)
              → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ e fin₂ × PMatch fCut fin₂)
      gstopIn C a .(HT.snd sb) x E (sb , La , refl) =
        fCut , rStopIn (out-found a sb La)
                 (block-cut CO {asg} (HT.fst sb) (HT.snd sb) (e-seed E sb La) (e-invf E)
                    (widths-flags bs (HT.snd sb) (ch-widths C) (in-bs sb (sb-in a sb La)))
                    (ch-stmts C (HT.snd sb) (in-bs sb (sb-in a sb La)))
                    (clean-out asg (outOf sb) (clean-sb C a sb La)) x) , pCut

      gstop : Checks → ∀ (a : Integer) (b : Block) {σ₁ σ₁′ σ₂ e} → Exec σ₁ (bStmts b) σ₁′ e
            → Ent a σ₁ σ₂ → Σ SB (λ sb → LA a ≡ HM.Just sb × HT.snd sb ≡ b)
            → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ e fin₂ × PMatch fCut fin₂)
      gstop C a .(HT.snd sb) x E (sb , La , refl) =
        gstop′ a sb La
          (block-stop CO {asg} (HT.fst sb) (HT.snd sb) (e-seed E sb La) (e-invf E)
             (widths-flags bs (HT.snd sb) (ch-widths C) (in-bs sb (sb-in a sb La)))
             (ch-stmts C (HT.snd sb) (in-bs sb (sb-in a sb La)))
             (clean-out asg (outOf sb) (clean-sb C a sb La)) x)

      gstop′ : ∀ (a : Integer) (sb : SB) → LA a ≡ HM.Just sb → ∀ {σ₂ e}
             → Σ St (λ st′ → O.Exec σ₂ (bStmts (outOf sb)) st′ e)
             → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ e fin₂ × PMatch fCut fin₂)
      gstop′ a sb La (st′ , ran) = fCut , rStop (out-found a sb La) ran , pCut

      gblock : Checks → ∀ (a : Integer) (b : Block) {σ₁ σ₁′ σ₂ e e′ nx fin} → Exec σ₁ (bStmts b) σ₁′ e → Go σ₁′ (bTerm b) nx → Then bs nx σ₁′ e′ fin
             → Ent a σ₁ σ₂ → Σ SB (λ sb → LA a ≡ HM.Just sb × HT.snd sb ≡ b)
             → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ (e ++ˡ e′) fin₂ × PMatch fin fin₂)
      gblock C a .(HT.snd sb) x g th E (sb , La , refl) =
        gblock′ C a sb La x g th E
          (block-sim CO {asg} (HT.fst sb) (HT.snd sb) (e-seed E sb La) (e-invf E)
             (widths-flags bs (HT.snd sb) (ch-widths C) (in-bs sb (sb-in a sb La)))
             (ch-stmts C (HT.snd sb) (in-bs sb (sb-in a sb La))) (ch-term C (HT.snd sb) (in-bs sb (sb-in a sb La)))
             (clean-out asg (outOf sb) (clean-sb C a sb La)) (clean-term asg (outOf sb) (clean-sb C a sb La)) x g)

      gblock′ : Checks → ∀ (a : Integer) (sb : SB) → LA a ≡ HM.Just sb → ∀ {σ₁ σ₁′ σ₂ e e′ nx fin}
              → Exec σ₁ (bStmts (HT.snd sb)) σ₁′ e → Go σ₁′ (bTerm (HT.snd sb)) nx → Then bs nx σ₁′ e′ fin → Ent a σ₁ σ₂
              → BlockOut asg (HT.snd sb) (foldl (step pc) (HT._,_ [] (entryEnv (HT.fst sb) (HT.snd sb))) (bStmts (HT.snd sb))) σ₁′ σ₂ e nx
              → Σ Final (λ fin₂ → OG.Runs bs′ a σ₂ (e ++ˡ e′) fin₂ × PMatch fin fin₂)
      gblock′ C a sb La x g th E (block-out σ₂′ ran nx′ go rel K′ I′) =
        gfin a sb La ran go (gthen C a sb La x g E σ₂′ K′ I′ rel th)

      gthen : Checks → ∀ (a : Integer) (sb : SB) → LA a ≡ HM.Just sb → ∀ {σ₁ σ₁′ σ₂ e e′ nx nx′ fin}
            → Exec σ₁ (bStmts (HT.snd sb)) σ₁′ e → Go σ₁′ (bTerm (HT.snd sb)) nx → Ent a σ₁ σ₂
            → (σ₂′ : St) → (K′ : Keeps asg (endOf sb) σ₁′ σ₂′) → InvF σ₁′ σ₂′
            → NextR (GoM.sf K′) nx nx′ → Then bs nx σ₁′ e′ fin
            → Σ Final (λ fin₂ → OG.Then bs′ nx′ σ₂′ e′ fin₂ × PMatch fin fin₂)
      gthen C a sb La x g E σ₂′ K′ I′ nTo (tTo r) = gto (gsim C r (ent-next C sb La E x g K′ I′))
      gthen C a sb La x g E σ₂′ K′ I′ nEnd tEnd = fEnd σ₂′ , tEnd , pEnd (keeps-mk K′ I′ (λ k b ())) I′
      gthen C a sb La x g E σ₂′ K′ I′ (nRet {xs}) tRet =
        fRet _ σ₂′ , tRet , pRet (keeps-mk K′ I′ (λ k b ())) I′ (GoM.sf K′ , refl , ret-vals C sb La (go-ret g) K′)

    -- -----------------------------------------------------------------------
    -- The theorem: from the entry, the same calls, and ends alike.

    propagate-all-sim : ∀ {σ₁ σ₂ e fin} → Checks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂)
                      → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → Runs bs entry σ₁ e fin
                      → Σ Final (λ fin₂ → OG.Runs (propagateAll pc entry seeds bs) entry σ₂ e fin₂ × PMatch fin fin₂)
    propagate-all-sim {σ₂ = σ₂} {e} {fin} C MA K I r =
      subst (λ z → Σ Final (λ f → OG.Runs z entry σ₂ e f × PMatch fin f)) (sym all-out) (gsim C r (ent0 C MA K I))

    checked-true : Checks → (widthsOK pc bs && modesOK pc asg entry bs seeds && all (cleanOut pc asg) (propagateAll pc entry seeds bs)) ≡ True
    checked-true C = &&-I (ch-widths C) (&&-I (ch-modes C) (ch-clean C))

    propagate-checked-sim : ∀ {σ₁ σ₂ e fin} → Checks → (∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁ σ₂)
                          → Keeps asg emptyNM σ₁ σ₂ → InvF σ₁ σ₂ → Runs bs entry σ₁ e fin
                          → Σ Final (λ fin₂ → OG.Runs (propagateChecked pc entry seeds bs) entry σ₂ e fin₂ × PMatch fin fin₂)
    propagate-checked-sim {σ₂ = σ₂} {e} {fin} C MA K I r =
      subst (λ z → Σ Final (λ f → OG.Runs z entry σ₂ e f × PMatch fin f)) (sym (if-T (checked-true C))) (propagate-all-sim C MA K I r)
