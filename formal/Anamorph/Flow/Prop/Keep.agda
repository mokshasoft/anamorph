-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- What the copies before a statement leave bound:
-- keepBut copies each flag whose binding the statement would drop, so a
-- flag bound after them is bound to a name propagation makes, or to what
-- the statement keeps. (So a flag the statement unbinds was copied, and is
-- in its variable.)
module Anamorph.Flow.Prop.Keep where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.Flow.Live using (countF)
open import Anamorph.Flow.Target using (lcMachine; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Flags
open import Anamorph.Flow.Prop.EqE
open import Anamorph.Flow.Prop.Emit using (Suf; copyFlag-suf; foldl-suf)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Prim.Names.NameMaps

-- A key of a list of pairs, or not.
not-in-cons : ∀ {k k′ : String} {ks : List String} → (k ≡ k′ → HP.⊥) → (In k ks → HP.⊥) → In k (k′ ∷ ks) → HP.⊥
not-in-cons ne nk in-here      = ne refl
not-in-cons ne nk (in-there t) = nk t

-- The rest of a conjunction whose first two hold.
rest-F : ∀ {x y r : Bool} → x ≡ True → y ≡ True → (x && (y && r)) ≡ False → r ≡ False
rest-F refl refl h = h

-- Both.
and-T : ∀ {x y : Bool} → x ≡ True → y ≡ True → (x && y) ≡ True
and-T refl refl = refl

-- Neither of two negations.
nand-cases : ∀ (x y : Bool) → (not x && not y) ≡ False → x ≡ True ⊎ y ≡ True
nand-cases True  y h = inj₁ refl
nand-cases False y h = inj₂ (not-F h)

module Keep (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
            (FK : Copy.FreshOK cfg pc F RF Wd) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  open Copy cfg pc F RF Wd
  open Flags cfg pc F RF Wd
  open Copies FK FO pm

  -- A flag bound to its copy: to a name propagation makes.
  copy-fresh′ : ∀ (k : String) (b : Bind) → Σ Reg (λ v → regNamed (bVal b) ≡ HM.Just v × regName v ≡ flagVar k) → FreshRef b
  copy-fresh′ k b (v , eq , nm) = v , named-reg (bVal b) v eq , (k , inj₁ nm)

  copy-fresh : ∀ (k : String) (b : Bind) → isFlagCopy k b ≡ True → FreshRef b
  copy-fresh k b t = copy-fresh′ k b (copy-shape′ k (regNamed (bVal b)) t)

  -- A binding holds: it has a value.
  nothing-just″ : ∀ {A : Set} {x : A} → nothing ≡ just x → HP.⊥
  nothing-just″ ()

  bind-known : ∀ {k b σ₁ σ₂} → BindOK k b σ₁ σ₂ → alwaysUnk (bVal b) ≡ True → HP.⊥
  bind-known {k} {b} {σ₁} {σ₂} B t = nothing-just″ (trans (sym (Unk.unk-none (mach F (hyb σ₁ σ₂)) (bVal b) t)) (b-val B))

  -- -------------------------------------------------------------------------
  -- A flag copied: bound to its copy after

  cf-done : ∀ (b : Bind) (s0 : State) (k : String) → regName (bReg b) ≡ k
          → lookupNM k (snd (copyDone pc (flagReg (bReg b)) b s0)) ≡ HM.Just (MkBind (bReg b) (RegE (flagReg (bReg b))))
  cf-done b s0 k bk =
    trans (lookup-insert k (regName (bReg b)) (MkBind (bReg b) (RegE (flagReg (bReg b))))
                         (filterNM (λ w → not (bindMentions (regName (flagReg (bReg b))) w)) (snd s0)))
          (if-T (subst (λ z → (k == z) ≡ True) (sym bk) (eqS-refl k)))

  cf-found : ∀ (f : Fuel) (busy : List String) (sa : State) (k : String) (b : Bind) → regName (bReg b) ≡ k
           → (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ True
           → lookupNM k (snd (copyFound pc f busy sa k (HM.Just b))) ≡ HM.Just (MkBind (bReg b) (RegE (flagReg (bReg b))))
  cf-found f busy sa k b bk c =
    trans (cong (λ z → lookupNM k (snd z)) (if-T c)) (cf-done b (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa))) k bk)

  copyFlag-cf : ∀ (sa : State) (k : String) (b : Bind) → regName (bReg b) ≡ k → lookupNM k (snd sa) ≡ HM.Just b
              → (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ True
              → lookupNM k (snd (copyFlag pc sa k)) ≡ HM.Just (MkBind (bReg b) (RegE (flagReg (bReg b))))
  copyFlag-cf sa k b bk eq c =
    subst (λ m → lookupNM k (snd (copyFound pc (countF (keysNM (snd sa))) [] sa k m)) ≡ HM.Just (MkBind (bReg b) (RegE (flagReg (bReg b)))))
          (sym eq) (cf-found (countF (keysNM (snd sa))) [] sa k b bk c)

  -- -------------------------------------------------------------------------
  -- A fold of copies

  -- What it leaves bound: a name propagation makes, or what was, of a flag
  -- not in the list.
  KJ : State → State → List String → Set
  KJ sa sb ks = ∀ k b → keptFlag pc k ≡ True → lookupNM k (snd sb) ≡ HM.Just b
              → FreshRef b ⊎ (lookupNM k (snd sa) ≡ HM.Just b × (In k ks → HP.⊥))

  -- The flag copied first, bound after as before: it was its copy.
  kj-same″ : ∀ {σ₁ σ₂} (k : String) (b : Bind) → BindOK k b σ₁ σ₂ → isFlagCopy k b ≡ True ⊎ alwaysUnk (bVal b) ≡ True → FreshRef b
  kj-same″ k b B (inj₁ t) = copy-fresh k b t
  kj-same″ k b B (inj₂ u) = magic (bind-known B u)

  kj-same′ : ∀ {asg σ₁ σ₂} (sa : State) (k : String) (b : Bind) → Keeps asg (snd sa) σ₁ σ₂
           → lookupNM k (snd sa) ≡ HM.Just b → lookupNM k (snd (copyFlag pc sa k)) ≡ HM.Just b
           → (c : Bool) → (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ c → FreshRef b
  kj-same′ sa k b K h0 h1 True c =
    subst FreshRef (just-inj (trans (sym (copyFlag-cf sa k b (b-key (r-look K k b h0)) h0 c)) h1))
          (flagReg (bReg b) , refl , (regName (bReg b) , inj₁ refl))
  kj-same′ sa k b K h0 h1 False c = kj-same″ k b (r-look K k b h0) (nand-cases (isFlagCopy k b) (alwaysUnk (bVal b)) c)

  kj-k : ∀ {asg σ₁ σ₂} (sa : State) (k′ : String) (ks : List String) (k : String) (b : Bind) → Keeps asg (snd sa) σ₁ σ₂
       → lookupNM k (snd sa) ≡ HM.Just b → lookupNM k (snd (copyFlag pc sa k′)) ≡ HM.Just b → (In k ks → HP.⊥)
       → (c : Bool) → (k == k′) ≡ c → FreshRef b ⊎ (lookupNM k (snd sa) ≡ HM.Just b × (In k (k′ ∷ ks) → HP.⊥))
  kj-k sa k′ ks k b K h0 h1 nk True  c =
    inj₁ (kj-same′ sa k′ b K (subst (λ z → lookupNM z (snd sa) ≡ HM.Just b) (eqS k k′ c) h0)
                             (subst (λ z → lookupNM z (snd (copyFlag pc sa k′)) ≡ HM.Just b) (eqS k k′ c) h1)
                             (not (isFlagCopy k′ b) && not (alwaysUnk (bVal b))) refl)
  kj-k sa k′ ks k b K h0 h1 nk False c = inj₂ (h0 , not-in-cons (ne-F k k′ c) nk)

  kj-look : ∀ {asg σ₁ σ₂} (sa : State) (k′ : String) (ks : List String) (k : String) (b : Bind) → Keeps asg (snd sa) σ₁ σ₂
          → lookupNM k (snd (copyFlag pc sa k′)) ≡ HM.Just b → (In k ks → HP.⊥)
          → lookupNM k (snd sa) ≡ HM.Just b ⊎ FreshRef b → FreshRef b ⊎ (lookupNM k (snd sa) ≡ HM.Just b × (In k (k′ ∷ ks) → HP.⊥))
  kj-look sa k′ ks k b K h1 nk (inj₁ h0) = kj-k sa k′ ks k b K h0 h1 nk (k == k′) refl
  kj-look sa k′ ks k b K h1 nk (inj₂ r)  = inj₁ r

  kj-c : ∀ {asg σ₁ σ₂} (sa : State) (k′ : String) (ks : List String) → Keeps asg (snd sa) σ₁ σ₂
       → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k′)) → ∀ k b → keptFlag pc k ≡ True
       → FreshRef b ⊎ (lookupNM k (snd (copyFlag pc sa k′)) ≡ HM.Just b × (In k ks → HP.⊥))
       → FreshRef b ⊎ (lookupNM k (snd sa) ≡ HM.Just b × (In k (k′ ∷ ks) → HP.⊥))
  kj-c sa k′ ks K g k b kf (inj₁ r)         = inj₁ r
  kj-c sa k′ ks K g k b kf (inj₂ (h1 , nk)) = kj-look sa k′ ks k b K h1 nk (g-look g k b (kept-virtual k kf) h1)

  mutual
    copies-kj : ∀ (sa : State) (ks : List String) {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → OutOK asg (fst (foldl (copyFlag pc) sa ks))
              → Σ (Grew asg σ₁ σ₂ sa (foldl (copyFlag pc) sa ks)) (λ _ → KJ sa (foldl (copyFlag pc) sa ks) ks)
    copies-kj sa []        K O = step-refl sa K O , (λ k b kf h → inj₂ (h , λ ()))
    copies-kj sa (k′ ∷ ks) {asg} K O =
      copies-a sa k′ ks K O (copyFlag-step sa k′ K (out-suf {asg} (foldl-suf (copyFlag pc) (copyFlag-suf pc) (copyFlag pc sa k′) ks) O))

    copies-a : ∀ (sa : State) (k′ : String) (ks : List String) {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂
             → OutOK asg (fst (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k′))
             → Σ (Grew asg σ₁ σ₂ sa (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) (λ _ → KJ sa (foldl (copyFlag pc) (copyFlag pc sa k′) ks) (k′ ∷ ks))
    copies-a sa k′ ks K O g = copies-b sa k′ ks K g (copies-kj (copyFlag pc sa k′) ks (kept g) O)

    copies-b : ∀ (sa : State) (k′ : String) (ks : List String) {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k′))
             → Σ (Grew asg σ₁ (after g) (copyFlag pc sa k′) (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) (λ _ → KJ (copyFlag pc sa k′) (foldl (copyFlag pc) (copyFlag pc sa k′) ks) ks)
             → Σ (Grew asg σ₁ σ₂ sa (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) (λ _ → KJ sa (foldl (copyFlag pc) (copyFlag pc sa k′) ks) (k′ ∷ ks))
    copies-b sa k′ ks K g (g₂ , J) = step-trans′ g g₂ , (λ k b kf h → kj-c sa k′ ks K g k b kf (J k b kf h))

  -- -------------------------------------------------------------------------
  -- keepBut: a flag bound after its copies, but the one set, is bound to a
  -- name propagation makes, or to what the filter (aft, of env0) keeps.

  -- What keepBut copies.
  kq : String → Env → String HT.× Bind → Bool
  kq rn aft kv = not (HT.fst kv == rn) && keptFlag pc (HT.fst kv) && not (isFlagCopy (HT.fst kv) (HT.snd kv))
                 && not (eqMB (lookupNM (HT.fst kv) aft) (HT.snd kv))

  bool-ne′ : ∀ (k j : String) → (k ≡ j → HP.⊥) → (k == j) ≡ True ⊎ (k == j) ≡ False → (k == j) ≡ False
  bool-ne′ k j ne (inj₁ t) = magic (ne (eqS k j t))
  bool-ne′ k j ne (inj₂ f) = f

  bool-ne : ∀ (k j : String) → (k ≡ j → HP.⊥) → (k == j) ≡ False
  bool-ne k j ne = bool-ne′ k j ne (bool (k == j))

  kept-by : ∀ (env0 : Env) (p : String HT.× Bind → Bool)
          → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
          → ∀ k b → Σ Bind (λ b′ → lookupNM k (filter p env0) ≡ HM.Just b′ × Alike (bVal b′) (bVal b)) → p (HT._,_ k b) ≡ True
  kept-by env0 p resp k b (b′ , h , al) = resp k b b′ al (in-filter-pass p (HT._,_ k b′) env0 (lookup-in k (filter p env0) b′ h))

  kept-or′ : ∀ (rn : String) (env0 : Env) (p : String HT.× Bind → Bool)
           → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
           → ∀ k b → isFlagCopy k b ≡ True ⊎ eqMB (lookupNM k (filter p env0)) b ≡ True → FreshRef b ⊎ p (HT._,_ k b) ≡ True
  kept-or′ rn env0 p resp k b (inj₁ t) = inj₁ (copy-fresh k b t)
  kept-or′ rn env0 p resp k b (inj₂ t) = inj₂ (kept-by env0 p resp k b (eqMB-alike (lookupNM k (filter p env0)) b t))

  -- A pair it does not copy, of a flag not the one set: a copy, or kept by the filter.
  kept-or : ∀ (rn : String) (env0 : Env) (p : String HT.× Bind → Bool)
          → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
          → ∀ k b → keptFlag pc k ≡ True → (k ≡ rn → HP.⊥) → kq rn (filter p env0) (HT._,_ k b) ≡ False
          → FreshRef b ⊎ p (HT._,_ k b) ≡ True
  kept-or rn env0 p resp k b kf ne f =
    kept-or′ rn env0 p resp k b
      (nand-cases (isFlagCopy k b) (eqMB (lookupNM k (filter p env0)) b)
         (rest-F (not-I (bool-ne k rn ne)) kf f))

  -- The pair copied: its flag is in the list.
  kq-in : ∀ (rn : String) (aft env0 : Env) (k : String) (b : Bind) → lookupNM k env0 ≡ HM.Just b → kq rn aft (HT._,_ k b) ≡ True
        → In k (HP.map HT.fst (filter (kq rn aft) (toListNM env0)))
  kq-in rn aft env0 k b h t = in-map HT.fst (HT._,_ k b) _ (in-filter-intro (kq rn aft) (HT._,_ k b) env0 (lookup-in k env0 b h) t)

  kb-d : ∀ (rn : String) (env0 : Env) (p : String HT.× Bind → Bool)
       → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
       → ∀ k b → keptFlag pc k ≡ True → (k ≡ rn → HP.⊥) → lookupNM k env0 ≡ HM.Just b
       → (In k (HP.map HT.fst (filter (kq rn (filter p env0)) (toListNM env0))) → HP.⊥)
       → (c : Bool) → kq rn (filter p env0) (HT._,_ k b) ≡ c → FreshRef b ⊎ p (HT._,_ k b) ≡ True
  kb-d rn env0 p resp k b kf ne h nk True  c = magic (nk (kq-in rn (filter p env0) env0 k b h c))
  kb-d rn env0 p resp k b kf ne h nk False c = kept-or rn env0 p resp k b kf ne c

  kb-c : ∀ (rn : String) (env0 : Env) (p : String HT.× Bind → Bool)
       → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
       → ∀ k b → keptFlag pc k ≡ True → (k ≡ rn → HP.⊥)
       → FreshRef b ⊎ (lookupNM k env0 ≡ HM.Just b × (In k (HP.map HT.fst (filter (kq rn (filter p env0)) (toListNM env0))) → HP.⊥))
       → FreshRef b ⊎ p (HT._,_ k b) ≡ True
  kb-c rn env0 p resp k b kf ne (inj₁ r)        = inj₁ r
  kb-c rn env0 p resp k b kf ne (inj₂ (h , nk)) =
    kb-d rn env0 p resp k b kf ne h nk (kq rn (filter p env0) (HT._,_ k b)) refl

  KB : String → Env → (String HT.× Bind → Bool) → State → Set
  KB rn env0 p sb = ∀ k b → keptFlag pc k ≡ True → (k ≡ rn → HP.⊥) → lookupNM k (snd sb) ≡ HM.Just b → FreshRef b ⊎ p (HT._,_ k b) ≡ True

  keepBut-kb′ : ∀ (rn : String) (sa : State) (p : String HT.× Bind → Bool)
              → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
              → ∀ {asg σ₁ σ₂}
              → Σ (Grew asg σ₁ σ₂ sa (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))))
                  (λ _ → KJ sa (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))) (HP.map HT.fst (filter (kq rn (filter p (snd sa))) (toListNM (snd sa)))))
              → Σ (Grew asg σ₁ σ₂ sa (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))))
                  (λ _ → KB rn (snd sa) p (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))))
  keepBut-kb′ rn sa p resp (g , J) = g , (λ k b kf ne h → kb-c rn (snd sa) p resp k b kf ne (J k b kf h))

  keepBut-kb : ∀ (rn : String) (sa : State) (p : String HT.× Bind → Bool)
             → (∀ k b b′ → Alike (bVal b′) (bVal b) → p (HT._,_ k b′) ≡ True → p (HT._,_ k b) ≡ True)
             → ∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → OutOK asg (fst (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))))
             → Σ (Grew asg σ₁ σ₂ sa (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))))
                 (λ _ → KB rn (snd sa) p (keepBut pc rn (fst sa) (snd sa) (filter p (snd sa))))
  keepBut-kb rn sa p resp K O = keepBut-kb′ rn sa p resp (copies-kj sa (HP.map HT.fst (filter (kq rn (filter p (snd sa))) (toListNM (snd sa)))) K O)

  -- -------------------------------------------------------------------------
  -- keepAll, at the end of a block: every flag bound, bound to its copy.

  J2 : Env → List String → Set
  J2 E ks = ∀ k b → keptFlag pc k ≡ True → (In k ks → HP.⊥) → lookupNM k E ≡ HM.Just b → isFlagCopy k b ≡ True

  copy-is : ∀ (k : String) (r : Reg) → regName r ≡ k → isFlagCopy k (MkBind r (RegE (flagReg r))) ≡ True
  copy-is k r e = subst (λ z → (flagVar (regName r) == flagVar z) ≡ True) e (eqS-refl (flagVar (regName r)))

  -- A flag bound to its copy before a step, and bound after: to its copy.
  still-copy : ∀ (k : String) (b : Bind) (E : Env) → IsCopyAt k E → lookupNM k E ≡ HM.Just b → isFlagCopy k b ≡ True
  still-copy k b E (b′ , h′ , t) h = subst (λ z → isFlagCopy k z ≡ True) (just-inj (trans (sym h′) h)) t

  -- The flag just copied.
  j2-nand : ∀ {asg σ₁ σ₂} (sa : State) (k : String) (b b0 : Bind) → Keeps asg (snd sa) σ₁ σ₂ → keptFlag pc k ≡ True
          → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k)) → lookupNM k (snd sa) ≡ HM.Just b0 → lookupNM k (snd (copyFlag pc sa k)) ≡ HM.Just b
          → isFlagCopy k b0 ≡ True ⊎ alwaysUnk (bVal b0) ≡ True → isFlagCopy k b ≡ True
  j2-nand sa k b b0 K kf g h0 h (inj₁ t) = still-copy k b (snd (copyFlag pc sa k)) (g-copy g k kf (b0 , h0 , t)) h
  j2-nand sa k b b0 K kf g h0 h (inj₂ u) = magic (bind-known (r-look K k b0 h0) u)

  j2-here′ : ∀ {asg σ₁ σ₂} (sa : State) (k : String) (b b0 : Bind) → Keeps asg (snd sa) σ₁ σ₂ → keptFlag pc k ≡ True
           → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k)) → lookupNM k (snd sa) ≡ HM.Just b0 → lookupNM k (snd (copyFlag pc sa k)) ≡ HM.Just b
           → (c : Bool) → (not (isFlagCopy k b0) && not (alwaysUnk (bVal b0))) ≡ c → isFlagCopy k b ≡ True
  j2-here′ sa k b b0 K kf g h0 h True  c =
    subst (λ z → isFlagCopy k z ≡ True) (just-inj (trans (sym (copyFlag-cf sa k b0 (b-key (r-look K k b0 h0)) h0 c)) h))
          (copy-is k (bReg b0) (b-key (r-look K k b0 h0)))
  j2-here′ sa k b b0 K kf g h0 h False c = j2-nand sa k b b0 K kf g h0 h (nand-cases (isFlagCopy k b0) (alwaysUnk (bVal b0)) c)

  nothing-g : ∀ {b : Bind} {m : HM.Maybe Bind} → m ≡ HM.Nothing → m ≡ HM.Just b → HP.⊥
  nothing-g refl ()

  j2-here : ∀ {asg σ₁ σ₂} (sa : State) (k : String) (b : Bind) → Keeps asg (snd sa) σ₁ σ₂ → keptFlag pc k ≡ True
          → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k)) → lookupNM k (snd (copyFlag pc sa k)) ≡ HM.Just b
          → (m : HM.Maybe Bind) → lookupNM k (snd sa) ≡ m → isFlagCopy k b ≡ True
  j2-here sa k b K kf g h HM.Nothing   eq = magic (nothing-g (g-new g k (kept-virtual k kf) eq) h)
  j2-here sa k b K kf g h (HM.Just b0) eq = j2-here′ sa k b b0 K kf g eq h (not (isFlagCopy k b0) && not (alwaysUnk (bVal b0))) refl

  -- Another flag, done before.
  j2-other : ∀ {asg σ₁ σ₂} (sa : State) (k′ : String) (ks : List String) (k : String) (b : Bind) → J2 (snd sa) (k′ ∷ ks) → keptFlag pc k ≡ True
           → (In k (k′ ∷ ks) → HP.⊥) → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k′)) → lookupNM k (snd (copyFlag pc sa k′)) ≡ HM.Just b
           → (m : HM.Maybe Bind) → lookupNM k (snd sa) ≡ m → isFlagCopy k b ≡ True
  j2-other sa k′ ks k b J kf nk g h HM.Nothing   eq = magic (nothing-g (g-new g k (kept-virtual k kf) eq) h)
  j2-other sa k′ ks k b J kf nk g h (HM.Just b0) eq =
    still-copy k b (snd (copyFlag pc sa k′)) (g-copy g k kf (b0 , eq , J k b0 kf nk eq)) h

  j2-k : ∀ {asg σ₁ σ₂} (sa : State) (k′ : String) (ks : List String) (k : String) (b : Bind) → Keeps asg (snd sa) σ₁ σ₂ → J2 (snd sa) (k′ ∷ ks)
       → keptFlag pc k ≡ True → (In k ks → HP.⊥) → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k′)) → lookupNM k (snd (copyFlag pc sa k′)) ≡ HM.Just b
       → (c : Bool) → (k == k′) ≡ c → isFlagCopy k b ≡ True
  j2-k sa k′ ks k b K J kf nk g h True  c =
    subst (λ z → isFlagCopy z b ≡ True) (sym (eqS k k′ c))
          (j2-here sa k′ b K (subst (λ z → keptFlag pc z ≡ True) (eqS k k′ c) kf) g
                   (subst (λ z → lookupNM z (snd (copyFlag pc sa k′)) ≡ HM.Just b) (eqS k k′ c) h) (lookupNM k′ (snd sa)) refl)
  j2-k sa k′ ks k b K J kf nk g h False c = j2-other sa k′ ks k b J kf (not-in-cons (ne-F k k′ c) nk) g h (lookupNM k (snd sa)) refl

  mutual
    copies-j2 : ∀ (sa : State) (ks : List String) {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → OutOK asg (fst (foldl (copyFlag pc) sa ks))
              → J2 (snd sa) ks → Σ (Grew asg σ₁ σ₂ sa (foldl (copyFlag pc) sa ks)) (λ _ → J2 (snd (foldl (copyFlag pc) sa ks)) [])
    copies-j2 sa []        K O J = step-refl sa K O , J
    copies-j2 sa (k′ ∷ ks) {asg} K O J =
      copies-j2a sa k′ ks K O J (copyFlag-step sa k′ K (out-suf {asg} (foldl-suf (copyFlag pc) (copyFlag-suf pc) (copyFlag pc sa k′) ks) O))

    copies-j2a : ∀ (sa : State) (k′ : String) (ks : List String) {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂
               → OutOK asg (fst (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) → J2 (snd sa) (k′ ∷ ks)
               → (g : Grew asg σ₁ σ₂ sa (copyFlag pc sa k′))
               → Σ (Grew asg σ₁ σ₂ sa (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) (λ _ → J2 (snd (foldl (copyFlag pc) (copyFlag pc sa k′) ks)) [])
    copies-j2a sa k′ ks K O J g =
      copies-j2b g (copies-j2 (copyFlag pc sa k′) ks (kept g) O (λ k b kf nk h → j2-k sa k′ ks k b K J kf nk g h (k == k′) refl))

    copies-j2b : ∀ {asg σ₁ σ₂ sa sb sc} → (g : Grew asg σ₁ σ₂ sa sb) → Σ (Grew asg σ₁ (after g) sb sc) (λ _ → J2 (snd sc) [])
               → Σ (Grew asg σ₁ σ₂ sa sc) (λ _ → J2 (snd sc) [])
    copies-j2b g (g₂ , J) = step-trans′ g g₂ , J

  -- What keepAll copies: each kept flag not bound to its copy.
  kaq : String HT.× Bind → Bool
  kaq kv = keptFlag pc (HT.fst kv) && not (isFlagCopy (HT.fst kv) (HT.snd kv))

  ka-init′ : ∀ (env : Env) (k : String) (b : Bind) → keptFlag pc k ≡ True → (In k (HP.map HT.fst (filter kaq (toListNM env))) → HP.⊥)
           → lookupNM k env ≡ HM.Just b → (c : Bool) → isFlagCopy k b ≡ c → isFlagCopy k b ≡ True
  ka-init′ env k b kf nk h True  c = c
  ka-init′ env k b kf nk h False c =
    magic (nk (in-map HT.fst (HT._,_ k b) _ (in-filter-intro kaq (HT._,_ k b) env (lookup-in k env b h)
                                                (and-T kf (cong not c)))))

  keepAll-j2 : ∀ (sa : State) {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → OutOK asg (fst (keepAll pc (fst sa) (snd sa)))
             → Σ (Grew asg σ₁ σ₂ sa (keepAll pc (fst sa) (snd sa))) (λ _ → J2 (snd (keepAll pc (fst sa) (snd sa))) [])
  keepAll-j2 sa K O =
    copies-j2 sa (HP.map HT.fst (filter kaq (toListNM (snd sa)))) K O
      (λ k b kf nk h → ka-init′ (snd sa) k b kf nk h (isFlagCopy k b) refl)
