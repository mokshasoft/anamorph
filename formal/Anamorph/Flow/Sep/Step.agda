-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- Merging (plan 0.16, section 3): the statements separating puts before a
-- read of a whole keep the relation, and leave no part of a whole read
-- newer than it.
module Anamorph.Flow.Sep.Step where

open import Haskell.Prelude using (Bool; True; False; _&&_; not; _==_; String; any; foldl; map; concatMap; fst; snd)
import           Haskell.Prelude as HP
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_; foldl to foldlˡ)
open import Data.List.Properties using (++-assoc)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
import           Data.Product.Base as P
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import           Data.Sum.Base
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Held
open import Anamorph.Flow.Sep.Join using (module Joins)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Prop.Block using (foldl-same)
open import Anamorph.Flow.Prop using (regsOf)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; T≢F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Bits using (bitAt)

-- ---------------------------------------------------------------------------
-- Lists

in-mapH : ∀ {A B : Set} (f : A → B) {x : A} (xs : List A) → In x xs → In (f x) (map f xs)
in-mapH f (y ∷ xs) in-here      = in-here
in-mapH f (y ∷ xs) (in-there t) = in-there (in-mapH f xs t)

in-mapH-inv : ∀ {A B : Set} (f : A → B) {y : B} (xs : List A) → In y (map f xs) → ∃[ x ] (In x xs × f x ≡ y)
in-mapH-inv f (x ∷ xs) in-here      = x , in-here , refl
in-mapH-inv f (x ∷ xs) (in-there t) = P.map (λ u → u) (P.map in-there (λ u → u)) (in-mapH-inv f xs t)

ne-F : ∀ (a b : String) → (a == b) ≡ False → ¬ (a ≡ b)
ne-F a b e q = magic (T≢F (subst (λ z → (a == z) ≡ True) q (eqS-refl a)) e)

-- ---------------------------------------------------------------------------
-- One merge

module Merges (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Joins sc F SW using (Vv; joined-v)
  module RO = Run cfgO F RFo Wo
  module RF = Run cfgF F RFf Wf

  -- Two runs one after the other.
  exec-++ : ∀ {σ σ′ σ″ a b e e′} → RF.Exec σ a σ′ e → RF.Exec σ′ b σ″ e′ → RF.Exec σ (a HP.++ b) σ″ (e ++ˡ e′)
  exec-++ RF.xNil y = y
  exec-++ {σ″ = σ″} {e′ = e′} (RF.xCons {s = s} {ss = ss} {e = e₁} {e′ = e₂} x xs) y =
    subst (RF.Exec _ (s ∷ (ss HP.++ _)) σ″) (sym (++-assoc e₁ e₂ e′)) (RF.xCons x (exec-++ xs y))

  part-of-nat : ∀ {v n} x p → In (x HT., p) (vParts v) → regName p ≡ n → ∃[ o ] (x ≡ + o)
              → ∃[ o ] ∃[ q ] (In (+ o HT., q) (vParts v) × regName q ≡ n)
  part-of-nat .(+ o) p t e (o , refl) = o , p , t , e

  part-of-op : ∀ {v n} → v ∈V VS → ∀ op → In op (vParts v) → regName (HT.snd op) ≡ n
             → ∃[ o ] ∃[ q ] (In (+ o HT., q) (vParts v) × regName q ≡ n)
  part-of-op {v} iv (x HT., p) t e = part-of-nat {v} x p t e (off-nat sc iv t)

  -- A name among a view's parts is one of them.
  part-of : ∀ {v n} → v ∈V VS → In n (partNames v) → ∃[ o ] ∃[ q ] (In (+ o HT., q) (vParts v) × regName q ≡ n)
  part-of {v} iv t = part-of-op iv (proj₁ (in-mapH-inv _ (vParts v) t)) (proj₁ (proj₂ (in-mapH-inv _ (vParts v) t))) (proj₂ (proj₂ (in-mapH-inv _ (vParts v) t)))

  -- A part of another view is not among this one's.
  not-mine : ∀ {u v o p} → u ∈V VS → v ∈V VS → In (+ o HT., p) (vParts u) → In (regName p) (partNames v) → u ≡ v
  not-mine iu iv t tin =
    proj₁ (part-uniq iu iv t (proj₁ (proj₂ (proj₂ (part-of iv tin)))) (sym (proj₂ (proj₂ (proj₂ (part-of iv tin))))))

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) {v : View} (iv : v ∈V VS) where

    τm : St
    τm = RF.setReg (vWhole v) (Vv R iv) τ

    hm : Held
    hm = setAll InWhole (partNames v) h

    m-exec : RF.Exec1 τ (Assign (vWhole v) (joined (scMachine sc) h v)) τm []
    m-exec = RF.xAssign (joined-v R iv) (f-fit-w iv)

    wv-read : mod2 (WW v) (regs τm (wn v)) ≡ Vv R iv
    wv-read = RegFile.write-read RFf (vWhole v) (Vv R iv) (regs τ) (r-okF R) (f-fit-w iv) (mod2-< (WW v) (regs σ (wn v)))

    other : ∀ n → ¬ (n ≡ wn v) → regs τm n ≡ regs τ n
    other n ne = f-frame (vWhole v) (Vv R iv) (regs τ) n ne

    m-oth : ∀ n → lookupWhole VS n ≡ HM.Nothing → lookupPart VS n ≡ HM.Nothing → regs σ n ≡ regs τm n
    m-oth n nw np =
      trans (r-oth R n nw np) (sym (other n (λ e → magic (lookupWhole-some VS iv (subst (λ z → lookupWhole VS z ≡ HM.Nothing) e nw)))))

    m-part-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isWhole (heldAt hm (regName p)) ≡ False
              → (heldAt hm (regName p) ≡ InWhole × In (regName p) (partNames v)) ⊎ heldAt hm (regName p) ≡ heldAt h (regName p)
              → mod2 (bits (regW p)) (regs τm (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    m-part-by iu t nw (inj₁ q) = magic (T≢F (cong isWhole (proj₁ q)) nw)
    m-part-by {p = p} iu t nw (inj₂ q) =
      trans (cong (mod2 (bits (regW p))) (other (regName p) (part-whole iu iv t))) (r-part R iu t (trans (cong isWhole (sym q)) nw))

    m-part : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isWhole (heldAt hm (regName p)) ≡ False
           → mod2 (bits (regW p)) (regs τm (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    m-part {p = p} iu t nw = m-part-by iu t nw (set-or InWhole (partNames v) h (regName p))

    m-whole-same : ∀ {u o p} → u ≡ v → u ∈V VS → In (+ o HT., p) (vParts u)
                 → slice o (bits (regW p)) (mod2 (WW u) (regs τm (wn u))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    m-whole-same {o = o} {p = p} refl iu t = trans (cong (slice o (bits (regW p))) wv-read) (sym (view-read (regs σ) iv t (r-okO R)))

    m-np : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → ¬ (u ≡ v) → isPart (heldAt hm (regName p)) ≡ False
         → (heldAt hm (regName p) ≡ InWhole × In (regName p) (partNames v)) ⊎ heldAt hm (regName p) ≡ heldAt h (regName p)
         → isPart (heldAt h (regName p)) ≡ False
    m-np iu t ne np (inj₁ q) = ⊥-elim (ne (not-mine iu iv t (proj₂ q)))
    m-np iu t ne np (inj₂ q) = trans (cong isPart (sym q)) np

    m-whole-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isPart (heldAt hm (regName p)) ≡ False → (b : Bool) → (wn u == wn v) ≡ b
               → slice o (bits (regW p)) (mod2 (WW u) (regs τm (wn u))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    m-whole-by iu t np True  e = m-whole-same (whole-uniq iu iv (eqS _ _ e)) iu t
    m-whole-by {u} {o} {p} iu t np False e =
      trans (cong (λ z → slice o (bits (regW p)) (mod2 (WW u) z)) (other (wn u) (ne-F (wn u) (wn v) e)))
            (r-whole R iu t (m-np iu t (λ q → ne-F (wn u) (wn v) e (cong wn q)) np (set-or InWhole (partNames v) h (regName p))))

    m-whole : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isPart (heldAt hm (regName p)) ≡ False
            → slice o (bits (regW p)) (mod2 (WW u) (regs τm (wn u))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    m-whole {u} iu t np = m-whole-by iu t np (wn u == wn v) refl

    m-rest-same : ∀ {u} → u ≡ v → ∀ i → bitAt (mod2 (WW u) (regs τm (wn u))) i ≡ bitAt (mod2 (WW u) (regs σ (wn u))) i
    m-rest-same refl i = cong (λ z → bitAt z i) wv-read

    m-rest-by : ∀ {u} → u ∈V VS → ∀ i → i ℕ.< WW u → Outside (vParts u) i → (b : Bool) → (wn u == wn v) ≡ b
              → bitAt (mod2 (WW u) (regs τm (wn u))) i ≡ bitAt (mod2 (WW u) (regs σ (wn u))) i
    m-rest-by iu i lt f True  e = m-rest-same (whole-uniq iu iv (eqS _ _ e)) i
    m-rest-by {u} iu i lt f False e =
      trans (cong (λ z → bitAt (mod2 (WW u) z) i) (other (wn u) (ne-F (wn u) (wn v) e))) (r-rest R iu i lt f)

    -- One merge keeps the relation, the view's parts now held by the whole.
    merge-rel : SRel hm σ τm
    merge-rel = record
      { r-mem   = r-mem R
      ; r-oth   = m-oth
      ; r-part  = m-part
      ; r-whole = m-whole
      ; r-rest  = λ {u} iu i lt f → m-rest-by iu i lt f (wn u == wn v) refl
      ; r-okO   = r-okO R
      ; r-okF   = RegFile.write-ok RFf (vWhole v) (Vv R iv) (regs τ) (r-okF R) }

    merge-np : NoPart hm v
    merge-np {o} {p} t = cong isPart (set-in InWhole (partNames v) h (regName p) (in-mapH (λ op → regName (HT.snd op)) (vParts v) t))

  -- ---------------------------------------------------------------------------
  -- The merges before a statement

  record SyncOK (σ τ : St) (q : List Stmt HT.× Held) : Set where
    field
      s-τ   : St
      s-ex  : RF.Exec τ (fst q) s-τ []
      s-rel : SRel (snd q) σ s-τ
  open SyncOK public

  merge-ok : ∀ {σ τ acc v} → v ∈V VS → SyncOK σ τ acc → SyncOK σ τ (merge (scMachine sc) acc v)
  merge-ok iv S = record
    { s-τ   = τm (s-rel S) iv
    ; s-ex  = exec-++ (s-ex S) (RF.xCons (m-exec (s-rel S) iv) RF.xNil)
    ; s-rel = merge-rel (s-rel S) iv }

  merges-ok : ∀ {σ τ} vs acc → (∀ u → In u vs → u ∈V VS) → SyncOK σ τ acc → SyncOK σ τ (foldlˡ (merge (scMachine sc)) acc vs)
  merges-ok []       acc m S = S
  merges-ok (u ∷ us) acc m S = merges-ok us (merge (scMachine sc) acc u) (λ w t → m w (in-there t)) (merge-ok (m u in-here) S)

  merges-keep : ∀ vs acc n → isPart (heldAt (snd acc) n) ≡ False → isPart (heldAt (snd (foldlˡ (merge (scMachine sc)) acc vs)) n) ≡ False
  merges-keep []       acc n np = np
  merges-keep (u ∷ us) acc n np = merges-keep us (merge (scMachine sc) acc u) n (set-np (partNames u) (snd acc) n np)

  merges-np : ∀ vs acc u → In u vs → NoPart (snd (foldlˡ (merge (scMachine sc)) acc vs)) u
  merges-np (u ∷ us) acc u in-here {o} {p} t =
    merges-keep us (merge (scMachine sc) acc u) (regName p)
      (cong isPart (set-in InWhole (partNames u) (snd acc) (regName p) (in-mapH (λ op → regName (HT.snd op)) (vParts u) t)))
  merges-np (w ∷ us) acc u (in-there s) t = merges-np us (merge (scMachine sc) acc w) u s t

  -- ---------------------------------------------------------------------------
  -- Membership in the lists syncFor builds

  in-++-inv : ∀ {A : Set} {x : A} (xs ys : List A) → In x (xs HP.++ ys) → In x xs ⊎ In x ys
  in-++-inv []       ys t            = inj₂ t
  in-++-inv (y ∷ xs) ys in-here      = inj₁ in-here
  in-++-inv (y ∷ xs) ys (in-there t) = Data.Sum.Base.map in-there (λ u → u) (in-++-inv xs ys t)

  in-++l : ∀ {A : Set} {x : A} (xs ys : List A) → In x xs → In x (xs HP.++ ys)
  in-++l (y ∷ xs) ys in-here      = in-here
  in-++l (y ∷ xs) ys (in-there t) = in-there (in-++l xs ys t)

  in-++r : ∀ {A : Set} {x : A} (xs ys : List A) → In x ys → In x (xs HP.++ ys)
  in-++r []       ys t = t
  in-++r (y ∷ xs) ys t = in-there (in-++r xs ys t)

  in-cmap-by : ∀ {A B : Set} (f : A → List B) {u : B} (x : A) (xs : List A)
             → (∀ {u′} → In u′ (concatMap f xs) → ∃[ x′ ] (In x′ xs × In u′ (f x′)))
             → In u (f x) ⊎ In u (concatMap f xs) → ∃[ x′ ] (In x′ (x ∷ xs) × In u (f x′))
  in-cmap-by f x xs ih (inj₁ t) = x , in-here , t
  in-cmap-by f x xs ih (inj₂ t) = P.map (λ z → z) (P.map in-there (λ z → z)) (ih t)

  in-cmap-inv : ∀ {A B : Set} (f : A → List B) {u : B} (xs : List A) → In u (concatMap f xs) → ∃[ x ] (In x xs × In u (f x))
  in-cmap-inv f (x ∷ xs) t = in-cmap-by f x xs (in-cmap-inv f xs) (in-++-inv (f x) (concatMap f xs) t)

  in-cmap : ∀ {A B : Set} (f : A → List B) {x : A} {u : B} (xs : List A) → In x xs → In u (f x) → In u (concatMap f xs)
  in-cmap f (y ∷ xs) in-here      tu = in-++l (f y) (concatMap f xs) tu
  in-cmap f (y ∷ xs) (in-there t) tu = in-++r (f y) (concatMap f xs) (in-cmap f xs t tu)

  or-T : ∀ a b → (a HP.|| b) ≡ True → a ≡ True ⊎ b ≡ True
  or-T True  b e = inj₁ refl
  or-T False b e = inj₂ e

  or-F : ∀ a b → (a HP.|| b) ≡ False → a ≡ False × b ≡ False
  or-F False b e = refl , e

  elem-in-by : ∀ (x y : String) (ys : List String) → (x == y) ≡ True ⊎ HP.elem x ys ≡ True → (HP.elem x ys ≡ True → In x ys) → In x (y ∷ ys)
  elem-in-by x y ys (inj₁ e) ih = subst (λ z → In x (z ∷ ys)) (eqS x y e) in-here
  elem-in-by x y ys (inj₂ e) ih = in-there (ih e)

  elem-in : ∀ (x : String) (ys : List String) → HP.elem x ys ≡ True → In x ys
  elem-in x (y ∷ ys) e = elem-in-by x y ys (or-T (x == y) (HP.elem x ys) e) (elem-in x ys)

  -- What is in a list is in it without repeats, or was seen.
  nub-here : ∀ (y : String) (seen ys : List String) (b : Bool) → HP.elem y seen ≡ b
           → In y (if b then nubS seen ys else y ∷ nubS (y ∷ seen) ys) ⊎ In y seen
  nub-here y seen ys True  e = inj₂ (elem-in y seen e)
  nub-here y seen ys False e = inj₁ in-here

  nub-shift : ∀ {x : String} (y : String) (seen ys : List String) → In x (nubS (y ∷ seen) ys) ⊎ In x (y ∷ seen) → In x (y ∷ nubS (y ∷ seen) ys) ⊎ In x seen
  nub-shift y seen ys (inj₁ t)            = inj₁ (in-there t)
  nub-shift y seen ys (inj₂ in-here)      = inj₁ in-here
  nub-shift y seen ys (inj₂ (in-there t)) = inj₂ t

  mutual
    nub-in : ∀ (x : String) (seen xs : List String) → In x xs → In x (nubS seen xs) ⊎ In x seen
    nub-in x seen (x ∷ ys) in-here      = nub-here x seen ys (HP.elem x seen) refl
    nub-in x seen (y ∷ ys) (in-there t) = nub-there x y seen ys t (HP.elem y seen) refl

    nub-there : ∀ (x y : String) (seen ys : List String) → In x ys → (b : Bool) → HP.elem y seen ≡ b
              → In x (if b then nubS seen ys else y ∷ nubS (y ∷ seen) ys) ⊎ In x seen
    nub-there x y seen ys t True  e = nub-in x seen ys t
    nub-there x y seen ys t False e = nub-shift y seen ys (nub-in x (y ∷ seen) ys t)

  nub-done : ∀ {x : String} {xs : List String} → In x xs ⊎ In x [] → In x xs
  nub-done (inj₁ t) = t

  nub-in0 : ∀ (x : String) (xs : List String) → In x xs → In x (nubS [] xs)
  nub-in0 x xs t = nub-done (nub-in x [] xs t)

  need-in-by : ∀ (h : Held) (v u : View) (b : Bool) → In u (if b then v ∷ [] else []) → HM.Just v ≡ HM.Just u
  need-in-by h v u True  in-here = refl
  need-in-by h v u True  (in-there ())
  need-in-by h v u False ()

  need-in : ∀ (h : Held) (m : HM.Maybe View) (u : View) → In u (needMerge h m) → m ≡ HM.Just u
  need-in h (HM.Just v) u t = need-in-by h v u (any (λ p → isPart (heldAt h p)) (partNames v)) t
  need-in h HM.Nothing  u ()

  any-F′ : ∀ (p : String → Bool) (xs : List String) n → any p xs ≡ False → In n xs → p n ≡ False
  any-F′ p (x ∷ xs) n e in-here      = proj₁ (or-F (p x) (any p xs) e)
  any-F′ p (x ∷ xs) n e (in-there t) = any-F′ p xs n (proj₂ (or-F (p x) (any p xs) e)) t

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) (es : List Expr) where

    names : List String
    names = concatMap (λ e → map regName (regsOf e)) es

    L : List View
    L = concatMap (λ r → needMerge h (lookupWhole VS r)) (nubS [] names)

    L-in : ∀ u → In u L → u ∈V VS
    L-in u t =
      proj₁ (lookupWhole-in VS (proj₁ (in-cmap-inv (λ r → needMerge h (lookupWhole VS r)) (nubS [] names) t))
                               (need-in h _ u (proj₂ (proj₂ (in-cmap-inv (λ r → needMerge h (lookupWhole VS r)) (nubS [] names) t)))))

    sf-eq : syncFor (scMachine sc) VS h es ≡ foldlˡ (merge (scMachine sc)) ([] HT., h) L
    sf-eq = foldl-same (merge (scMachine sc)) ([] HT., h) L

    -- The merges run, and keep the relation.
    sync-ok : SyncOK σ τ (syncFor (scMachine sc) VS h es)
    sync-ok = subst (SyncOK σ τ) (sym sf-eq) (merges-ok L ([] HT., h) L-in (record { s-τ = τ ; s-ex = RF.xNil ; s-rel = R }))

    sw-by : ∀ n → In n names → ∀ u → lookupWhole VS n ≡ HM.Just u → (b : Bool) → any (λ p → isPart (heldAt h p)) (partNames u) ≡ b
          → NoPart (snd (foldlˡ (merge (scMachine sc)) ([] HT., h) L)) u
    sw-by n tn u e True  eb =
      merges-np L ([] HT., h) u
        (in-cmap (λ r → needMerge h (lookupWhole VS r)) (nubS [] names) (nub-in0 n names tn)
           (subst (λ m → In u (needMerge h m)) (sym e) (subst (λ b → In u (if b then u ∷ [] else [])) (sym eb) in-here)))
    sw-by n tn u e False eb {o} {p} t =
      merges-keep L ([] HT., h) (regName p)
        (any-F′ (λ q → isPart (heldAt h q)) (partNames u) (regName p) eb (in-mapH (λ op → regName (HT.snd op)) (vParts u) t))

    -- After them no whole read has a part newer than it.
    sync-whole : ∀ n → In n names → ∀ u → lookupWhole VS n ≡ HM.Just u → NoPart (snd (syncFor (scMachine sc) VS h es)) u
    sync-whole n tn u e = subst (λ z → NoPart (snd z) u) (sym sf-eq) (sw-by n tn u e _ refl)
