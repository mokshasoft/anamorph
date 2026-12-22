-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- The region's tree against the cases (plan 0.16, section 3;
-- Anamorph.Flow.Cases): a comparison of a value in x with a constant, a
-- switch on one, and the cases themselves change their answer only at
-- their points; so where the tree and the cases agree at every point (and
-- at 0), they agree at every value of x.
module Anamorph.Flow.Cases.Conds where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)

open import Haskell.Prim using (if_then_else_)
import Haskell.Prim.List as HL
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality; equality')
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger)
import Haskell.Prelude as HP

open import Anamorph.IR.Expr using (widthOf; W; W1; W8; W16; W32; W64; RelOp; Eq; Ne; Lt; Gt; Le; Ge; ULt; UGt; ULe; UGe; FpIs)
open import Anamorph.IR.Stmt using (Cases; MkCases; caseFor; armFor; orElse)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI; boolI; nonzeroI)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; signedI-okW; bitsI-ok)
open import Anamorph.Prim using (eqI; ltI; leI; addI; subI; pow2)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2; signed)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; signed-small; signed-big)
open import Anamorph.Flow.Cases
open import Anamorph.Flow.Cases.Points

-- ---------------------------------------------------------------------------
-- Lists

in-++ˡ : ∀ {a : ℤ} (xs ys : List ℤ) → In a xs → In a (xs HP.++ ys)
in-++ˡ (x ∷ xs) ys in-here      = in-here
in-++ˡ (x ∷ xs) ys (in-there i) = in-there (in-++ˡ xs ys i)

in-++ʳ : ∀ {a : ℤ} (xs ys : List ℤ) → In a ys → In a (xs HP.++ ys)
in-++ʳ []       ys i = i
in-++ʳ (x ∷ xs) ys i = in-there (in-++ʳ xs ys i)

eqI-ok : ∀ a b → eqI a b ≡ true → a ≡ b
eqI-ok (+ m)    (+ n)    e = cong +_ (NP.≡ᵇ⇒≡ m n (subst T (sym e) tt))
eqI-ok -[1+ m ] -[1+ n ] e = cong -[1+_] (NP.≡ᵇ⇒≡ m n (subst T (sym e) tt))
eqI-ok (+ _)    -[1+ _ ] ()
eqI-ok -[1+ _ ] (+ _)    ()

mutual
  elem-in : ∀ (a : ℤ) (xs : List ℤ) → HP.elem a xs ≡ true → In a xs
  elem-in a (x ∷ xs) e = elem-by a x xs e (a HP.== x) refl

  elem-by : ∀ (a x : ℤ) (xs : List ℤ) → ((a HP.== x) HP.|| HP.elem a xs) ≡ true → (b : Bool) → (a HP.== x) ≡ b → In a (x ∷ xs)
  elem-by a x xs e true  eb = subst (λ z → In z (x ∷ xs)) (sym (equality a x eb)) in-here
  elem-by a x xs e false eb = in-there (elem-in a xs (subst (λ z → (z HP.|| HP.elem a xs) ≡ true) eb e))

-- Where it is none of them, elem says so.
elem-no : ∀ (a : ℤ) (xs : List ℤ) → (In a xs → ⊥) → (b : Bool) → HP.elem a xs ≡ b → HP.elem a xs ≡ false
elem-no a xs nin false e = e
elem-no a xs nin true  e = ⊥-elim (nin (elem-in a xs e))

elem-false : ∀ (a : ℤ) (xs : List ℤ) → (In a xs → ⊥) → HP.elem a xs ≡ false
elem-false a xs nin = elem-no a xs nin (HP.elem a xs) refl


or-true : ∀ (b : Bool) → (b HP.|| true) ≡ true
or-true true  = refl
or-true false = refl

in-elem : ∀ (a : ℤ) (xs : List ℤ) → In a xs → HP.elem a xs ≡ true
in-elem a (x ∷ xs) in-here      = cong (λ z → z HP.|| HP.elem a xs) (equality' a a refl)
in-elem a (x ∷ xs) (in-there i) = trans (cong (λ z → (a HP.== x) HP.|| z) (in-elem a xs i)) (or-true (a HP.== x))

&&-l : ∀ (a b : Bool) → (a HP.&& b) ≡ true → a ≡ true
&&-l true  b e = refl
&&-l false b ()

&&-r : ∀ (a b : Bool) → (a HP.&& b) ≡ true → b ≡ true
&&-r true  b e = e
&&-r false b ()

all-at : ∀ (P : ℤ → Bool) (xs : List ℤ) a → HP.all P xs ≡ true → In a xs → P a ≡ true
all-at P (x ∷ xs) a e in-here      = &&-l (P x) (HP.all P xs) e
all-at P (x ∷ xs) a e (in-there i) = all-at P xs a (&&-r (P x) (HP.all P xs) e) i

-- ---------------------------------------------------------------------------
-- Orders: a and one more on the same side of c

record Ord3 (a a′ c : ℤ) : Set where
  constructor ord3
  field
    up  : a′ ≡ ℤ.suc a
    ne0 : a ≡ c → ⊥
    ne1 : a′ ≡ c → ⊥
open Ord3 public

lt-T : ∀ {i j} → i ℤ.< j → (i ℤ.<ᵇ j) ≡ true
lt-T p = T-true (ℤP.<⇒<ᵇ p)

lt-F-by : ∀ i j → (i ℤ.< j → ⊥) → (b : Bool) → (i ℤ.<ᵇ j) ≡ b → (i ℤ.<ᵇ j) ≡ false
lt-F-by i j n false e = e
lt-F-by i j n true  e = ⊥-elim (n (ℤP.<ᵇ⇒< (subst T (sym e) tt)))

lt-F : ∀ {i j} → (i ℤ.< j → ⊥) → (i ℤ.<ᵇ j) ≡ false
lt-F {i} {j} n = lt-F-by i j n (i ℤ.<ᵇ j) refl

le-T : ∀ {i j} → i ℤ.≤ j → (i ℤ.≤ᵇ j) ≡ true
le-T p = T-true (ℤP.≤⇒≤ᵇ p)

le-F-by : ∀ i j → (i ℤ.≤ j → ⊥) → (b : Bool) → (i ℤ.≤ᵇ j) ≡ b → (i ℤ.≤ᵇ j) ≡ false
le-F-by i j n false e = e
le-F-by i j n true  e = ⊥-elim (n (ℤP.≤ᵇ⇒≤ (subst T (sym e) tt)))

le-F : ∀ {i j} → (i ℤ.≤ j → ⊥) → (i ℤ.≤ᵇ j) ≡ false
le-F {i} {j} n = le-F-by i j n (i ℤ.≤ᵇ j) refl

eq-F-by : ∀ i j → (i ≡ j → ⊥) → (b : Bool) → eqI i j ≡ b → eqI i j ≡ false
eq-F-by i j n false e = e
eq-F-by i j n true  e = ⊥-elim (n (eqI-ok i j e))

eq-F : ∀ {i j} → (i ≡ j → ⊥) → eqI i j ≡ false
eq-F {i} {j} n = eq-F-by i j n (eqI i j) refl

below : ∀ {a a′ c} → Ord3 a a′ c → a ℤ.< c → a′ ℤ.< c
below o a<c = ℤP.≤∧≢⇒< (subst (ℤ._≤ _) (sym (up o)) (ℤP.i<j⇒suc[i]≤j a<c)) (ne1 o)

above : ∀ {a a′ c} → Ord3 a a′ c → c ℤ.< a → c ℤ.< a′
above {a} o c<a = ℤP.<-≤-trans c<a (subst (a ℤ.≤_) (sym (up o)) (ℤP.i≤suc[i] a))

-- (by the order of a and c)
lt-by : ∀ {a a′ c} → Ord3 a a′ c → Tri (a ℤ.< c) (a ≡ c) (c ℤ.< a) → (a′ ℤ.<ᵇ c) ≡ (a ℤ.<ᵇ c)
lt-by o (tri< l _ _) = trans (lt-T (below o l)) (sym (lt-T l))
lt-by o (tri≈ _ e _) = ⊥-elim (ne0 o e)
lt-by o (tri> _ _ g) = trans (lt-F (ℤP.<-asym (above o g))) (sym (lt-F (ℤP.<-asym g)))

gt-by : ∀ {a a′ c} → Ord3 a a′ c → Tri (a ℤ.< c) (a ≡ c) (c ℤ.< a) → (c ℤ.<ᵇ a′) ≡ (c ℤ.<ᵇ a)
gt-by o (tri< l _ _) = trans (lt-F (ℤP.<-asym (below o l))) (sym (lt-F (ℤP.<-asym l)))
gt-by o (tri≈ _ e _) = ⊥-elim (ne0 o e)
gt-by o (tri> _ _ g) = trans (lt-T (above o g)) (sym (lt-T g))

le-by : ∀ {a a′ c} → Ord3 a a′ c → Tri (a ℤ.< c) (a ≡ c) (c ℤ.< a) → (a′ ℤ.≤ᵇ c) ≡ (a ℤ.≤ᵇ c)
le-by o (tri< l _ _) = trans (le-T (ℤP.<⇒≤ (below o l))) (sym (le-T (ℤP.<⇒≤ l)))
le-by o (tri≈ _ e _) = ⊥-elim (ne0 o e)
le-by o (tri> _ _ g) = trans (le-F (ℤP.<⇒≱ (above o g))) (sym (le-F (ℤP.<⇒≱ g)))

ge-by : ∀ {a a′ c} → Ord3 a a′ c → Tri (a ℤ.< c) (a ≡ c) (c ℤ.< a) → (c ℤ.≤ᵇ a′) ≡ (c ℤ.≤ᵇ a)
ge-by o (tri< l _ _) = trans (le-F (ℤP.<⇒≱ (below o l))) (sym (le-F (ℤP.<⇒≱ l)))
ge-by o (tri≈ _ e _) = ⊥-elim (ne0 o e)
ge-by o (tri> _ _ g) = trans (le-T (ℤP.<⇒≤ (above o g))) (sym (le-T (ℤP.<⇒≤ g)))

lt-same : ∀ {a a′ c} → Ord3 a a′ c → (a′ ℤ.<ᵇ c) ≡ (a ℤ.<ᵇ c)
lt-same {a} {c = c} o = lt-by o (ℤP.<-cmp a c)

gt-same : ∀ {a a′ c} → Ord3 a a′ c → (c ℤ.<ᵇ a′) ≡ (c ℤ.<ᵇ a)
gt-same {a} {c = c} o = gt-by o (ℤP.<-cmp a c)

le-same : ∀ {a a′ c} → Ord3 a a′ c → (a′ ℤ.≤ᵇ c) ≡ (a ℤ.≤ᵇ c)
le-same {a} {c = c} o = le-by o (ℤP.<-cmp a c)

ge-same : ∀ {a a′ c} → Ord3 a a′ c → (c ℤ.≤ᵇ a′) ≡ (c ℤ.≤ᵇ a)
ge-same {a} {c = c} o = ge-by o (ℤP.<-cmp a c)

eq-same : ∀ {a a′ c} → Ord3 a a′ c → eqI a′ c ≡ eqI a c
eq-same o = trans (eq-F (ne1 o)) (sym (eq-F (ne0 o)))

eq-sameF : ∀ {a a′ c} → Ord3 a a′ c → eqI c a′ ≡ eqI c a
eq-sameF o = trans (eq-F (λ e → ne1 o (sym e))) (sym (eq-F (λ e → ne0 o (sym e))))

-- ---------------------------------------------------------------------------
-- Read as signed: one more, but at half; and no two words alike

S-up-by : ∀ W y0 → suc y0 < 2 ^ W → (suc y0 ≡ 2 ^ (W ∸ 1) → ⊥) → (b : Bool) → (suc y0 ℕ.<ᵇ 2 ^ (W ∸ 1)) ≡ b
        → signed W (suc y0) ≡ ℤ.suc (signed W y0)
S-up-by W y0 lt nh true  eb =
  trans (signed-small W (suc y0) (lt-eb (suc y0) _ eb))
        (cong ℤ.suc (sym (signed-small W y0 (NP.<⇒≤ (lt-eb (suc y0) _ eb)))))
S-up-by W y0 lt nh false eb =
  trans (signed-big W (suc y0) (ge-eb (suc y0) _ eb))
        (trans (ℤP.+-assoc (+ 1) (+ y0) (ℤ.- + (2 ^ W)))
               (cong ℤ.suc (sym (signed-big W y0 (ℕ.s≤s⁻¹ (NP.≤∧≢⇒< (ge-eb (suc y0) _ eb) (λ z → nh (sym z))))))))

S-up : ∀ W y0 → suc y0 < 2 ^ W → (suc y0 ≡ 2 ^ (W ∸ 1) → ⊥) → signed W (suc y0) ≡ ℤ.suc (signed W y0)
S-up W y0 lt nh = S-up-by W y0 lt nh (suc y0 ℕ.<ᵇ 2 ^ (W ∸ 1)) refl

-- (a small word is not a big one less 2^W)
mixed : ∀ W a b → b < 2 ^ W → + a ≡ + b ℤ.- + (2 ^ W) → ⊥
mixed W a b lt e =
  NP.<⇒≱ (subst (_< 2 ^ W) (sym (ℤP.+-injective (trans (cong (ℤ._+ + (2 ^ W)) e) (minus-plus (+ b) (+ (2 ^ W)))))) lt)
         (NP.m≤n+m (2 ^ W) a)

S-inj-by : ∀ W a b → a < 2 ^ W → b < 2 ^ W → signed W a ≡ signed W b
         → (x : Bool) → (a ℕ.<ᵇ 2 ^ (W ∸ 1)) ≡ x → (y : Bool) → (b ℕ.<ᵇ 2 ^ (W ∸ 1)) ≡ y → a ≡ b
S-inj-by W a b la lb e true  ea true  eb =
  ℤP.+-injective (trans (sym (signed-small W a (lt-eb a _ ea))) (trans e (signed-small W b (lt-eb b _ eb))))
S-inj-by W a b la lb e false ea false eb =
  ℤP.+-injective (trans (sym (minus-plus (+ a) (+ (2 ^ W))))
    (trans (cong (ℤ._+ + (2 ^ W)) (trans (sym (signed-big W a (ge-eb a _ ea))) (trans e (signed-big W b (ge-eb b _ eb)))))
           (minus-plus (+ b) (+ (2 ^ W)))))
S-inj-by W a b la lb e true  ea false eb =
  ⊥-elim (mixed W a b lb (trans (sym (signed-small W a (lt-eb a _ ea))) (trans e (signed-big W b (ge-eb b _ eb)))))
S-inj-by W a b la lb e false ea true  eb =
  ⊥-elim (mixed W b a la (trans (sym (signed-small W b (lt-eb b _ eb))) (trans (sym e) (signed-big W a (ge-eb a _ ea)))))

S-inj : ∀ W a b → a < 2 ^ W → b < 2 ^ W → signed W a ≡ signed W b → a ≡ b
S-inj W a b la lb e = S-inj-by W a b la lb e (a ℕ.<ᵇ 2 ^ (W ∸ 1)) refl (b ℕ.<ᵇ 2 ^ (W ∸ 1)) refl

-- ---------------------------------------------------------------------------
-- A comparison with a constant

uOrd : ∀ y0 y1 c → y1 ≡ suc y0 → (y0 ≡ c → ⊥) → (y1 ≡ c → ⊥) → Ord3 (+ y0) (+ y1) (+ c)
uOrd y0 y1 c e n0 n1 = ord3 (cong +_ e) (λ z → n0 (ℤP.+-injective z)) (λ z → n1 (ℤP.+-injective z))

l0 : ∀ {y0 y1 M} → y1 ≡ suc y0 → y1 < M → y0 < M
l0 refl l = NP.<-trans (NP.n<1+n _) l

sOrd : ∀ w y0 y1 c → y1 ≡ suc y0 → y1 < 2 ^ bits w → c < 2 ^ bits w
     → (y0 ≡ c → ⊥) → (y1 ≡ c → ⊥) → (y1 ≡ 2 ^ (bits w ∸ 1) → ⊥)
     → Ord3 (signedI (bitsI w) (+ y0)) (signedI (bitsI w) (+ y1)) (signedI (bitsI w) (+ c))
sOrd w y0 y1 c e l1 lc n0 n1 nh =
  ord3 (trans (signedI-okW w y1 l1)
         (trans (cong (signed (bits w)) e)
           (trans (S-up (bits w) y0 (subst (_< 2 ^ bits w) e l1) (λ z → nh (trans e z)))
                  (cong ℤ.suc (sym (signedI-okW w y0 (l0 e l1)))))))
       (λ z → n0 (S-inj (bits w) y0 c (l0 e l1) lc
                    (trans (sym (signedI-okW w y0 (l0 e l1))) (trans z (signedI-okW w c lc)))))
       (λ z → n1 (S-inj (bits w) y1 c l1 lc
                    (trans (sym (signedI-okW w y1 l1)) (trans z (signedI-okW w c lc)))))

-- relX of one more, and of the value, alike: the value of x on the left
rel-up : ∀ o w y0 y1 c → Ord3 (+ y0) (+ y1) (+ c)
       → Ord3 (signedI (bitsI w) (+ y0)) (signedI (bitsI w) (+ y1)) (signedI (bitsI w) (+ c))
       → relX o (bitsI w) (+ y1) (+ c) ≡ relX o (bitsI w) (+ y0) (+ c)
rel-up Eq       w y0 y1 c u s = eq-same u
rel-up Ne       w y0 y1 c u s = cong HP.not (eq-same u)
rel-up Lt       w y0 y1 c u s = lt-same s
rel-up Gt       w y0 y1 c u s = gt-same s
rel-up Le       w y0 y1 c u s = le-same s
rel-up Ge       w y0 y1 c u s = ge-same s
rel-up ULt      w y0 y1 c u s = lt-same u
rel-up UGt      w y0 y1 c u s = gt-same u
rel-up ULe      w y0 y1 c u s = le-same u
rel-up UGe      w y0 y1 c u s = ge-same u
rel-up (FpIs _) w y0 y1 c u s = refl

-- and on the right
rel-upF : ∀ o w y0 y1 c → Ord3 (+ y0) (+ y1) (+ c)
        → Ord3 (signedI (bitsI w) (+ y0)) (signedI (bitsI w) (+ y1)) (signedI (bitsI w) (+ c))
        → relX o (bitsI w) (+ c) (+ y1) ≡ relX o (bitsI w) (+ c) (+ y0)
rel-upF Eq       w y0 y1 c u s = eq-sameF u
rel-upF Ne       w y0 y1 c u s = cong HP.not (eq-sameF u)
rel-upF Lt       w y0 y1 c u s = gt-same s
rel-upF Gt       w y0 y1 c u s = lt-same s
rel-upF Le       w y0 y1 c u s = ge-same s
rel-upF Ge       w y0 y1 c u s = le-same s
rel-upF ULt      w y0 y1 c u s = gt-same u
rel-upF UGt      w y0 y1 c u s = lt-same u
rel-upF ULe      w y0 y1 c u s = ge-same u
rel-upF UGe      w y0 y1 c u s = le-same u
rel-upF (FpIs _) w y0 y1 c u s = refl

-- The points a comparison with k is pulled back from: k, k + 1 and half.
cmpL : XE → ℤ → List ℤ
cmpL q k = mod2I (bitsI (widthX q)) k ∷ mod2I (bitsI (widthX q)) (addI (mod2I (bitsI (widthX q)) k) (+ 1))
           ∷ pow2 (subI (bitsI (widthX q)) (+ 1)) ∷ []

half-eq : ∀ w → pow2 (subI (bitsI w) (+ 1)) ≡ + (2 ^ (bits w ∸ 1))
half-eq W1  = refl
half-eq W8  = refl
half-eq W16 = refl
half-eq W32 = refl
half-eq W64 = refl

k1-eq : ∀ w k → suc (mod2 (bits w) k) < 2 ^ bits w
      → mod2I (bitsI w) (addI (mod2I (bitsI w) k) (+ 1)) ≡ + suc (mod2 (bits w) k)
k1-eq w k lt =
  trans (cong (λ z → mod2I (bitsI w) (addI z (+ 1))) (mod2I-okW w k))
        (trans (mod2I-okW w (addI (+ mod2 (bits w) k) (+ 1))) (cong +_ (trans (cong (λ t → mod2 (bits w) (+ t)) (NP.+-comm (mod2 (bits w) k) 1)) (mod2-id (bits w) lt))))

cmp-n1 : ∀ q k y1 → (In (+ y1) (+ 0 ∷ cmpL q k) → ⊥) → y1 ≡ mod2 (bits (widthX q)) k → ⊥
cmp-n1 q k y1 nin z = nin (in-there (subst (λ t → In t (cmpL q k)) (sym (trans (cong +_ z) (sym (mod2I-okW (widthX q) k)))) in-here))

cmp-n0 : ∀ q k y0 y1 → y1 ≡ suc y0 → y1 < 2 ^ bits (widthX q) → (In (+ y1) (+ 0 ∷ cmpL q k) → ⊥)
       → y0 ≡ mod2 (bits (widthX q)) k → ⊥
cmp-n0 q k y0 y1 e l1 nin z =
  nin (in-there (in-there (subst (λ t → In t (mod2I (bitsI (widthX q)) (addI (mod2I (bitsI (widthX q)) k) (+ 1)) ∷ pow2 (subI (bitsI (widthX q)) (+ 1)) ∷ []))
                                 (sym (trans (cong +_ (trans e (cong suc z)))
                                             (sym (k1-eq (widthX q) k (subst (_< 2 ^ bits (widthX q)) (trans e (cong suc z)) l1)))))
                                 in-here)))

cmp-nh : ∀ q k y1 → (In (+ y1) (+ 0 ∷ cmpL q k) → ⊥) → y1 ≡ 2 ^ (bits (widthX q) ∸ 1) → ⊥
cmp-nh q k y1 nin z =
  nin (in-there (in-there (in-there (subst (λ t → In t (pow2 (subI (bitsI (widthX q)) (+ 1)) ∷ []))
                                           (sym (trans (cong +_ z) (sym (half-eq (widthX q))))) in-here))))

-- What one step up of q says of k: neither it nor one less is k, nor
-- half.
cmpOrd : ∀ q k y0 y1 → y1 ≡ suc y0 → y1 < 2 ^ bits (widthX q)
       → (In (+ y1) (+ 0 ∷ cmpL q k) → ⊥)
       → Ord3 (+ y0) (+ y1) (+ mod2 (bits (widthX q)) k)
         × Ord3 (signedI (bitsI (widthX q)) (+ y0)) (signedI (bitsI (widthX q)) (+ y1)) (signedI (bitsI (widthX q)) (+ mod2 (bits (widthX q)) k))
cmpOrd q k y0 y1 e l1 nin =
  uOrd y0 y1 (mod2 (bits (widthX q)) k) e (cmp-n0 q k y0 y1 e l1 nin) (cmp-n1 q k y1 nin) ,
  sOrd (widthX q) y0 y1 (mod2 (bits (widthX q)) k) e l1 (mod2-< (bits (widthX q)) k)
       (cmp-n0 q k y0 y1 e l1 nin) (cmp-n1 q k y1 nin) (cmp-nh q k y1 nin)

-- ---------------------------------------------------------------------------
-- A condition

WFC : W → XC → Set
WFC wx (XK _)        = ⊤
WFC wx (XNot a)      = WFC wx a
WFC wx (XAnd a b)    = WFC wx a × WFC wx b
WFC wx (XOr a b)     = WFC wx a × WFC wx b
WFC wx (XRel _ q _)  = WF wx q
WFC wx (XRelF _ _ q) = WF wx q

rel-cond : ∀ {wx} o q k v → WF wx q → suc v < 2 ^ bits wx → Up q (cmpL q k) v
         → condXI (XRel o q k) (+ suc v) ≡ condXI (XRel o q k) (+ v)
rel-cond o q k v wf lt (e , nin) =
  cong boolI
    (trans (cong₂ (relX o (bitsI (widthX q))) (xi q wf lt) (mod2I-okW (widthX q) k))
    (trans (rel-up o (widthX q) (evalN q v) (evalN q (suc v)) (mod2 (bits (widthX q)) k)
                   (proj₁ (cmpOrd q k (evalN q v) (evalN q (suc v)) e (rng q wf lt) nin))
                   (proj₂ (cmpOrd q k (evalN q v) (evalN q (suc v)) e (rng q wf lt) nin)))
           (sym (cong₂ (relX o (bitsI (widthX q))) (xi q wf (l0 refl lt)) (mod2I-okW (widthX q) k)))))

relF-cond : ∀ {wx} o q k v → WF wx q → suc v < 2 ^ bits wx → Up q (cmpL q k) v
          → condXI (XRelF o k q) (+ suc v) ≡ condXI (XRelF o k q) (+ v)
relF-cond o q k v wf lt (e , nin) =
  cong boolI
    (trans (cong₂ (λ a b → relX o (bitsI (widthX q)) b a) (xi q wf lt) (mod2I-okW (widthX q) k))
    (trans (rel-upF o (widthX q) (evalN q v) (evalN q (suc v)) (mod2 (bits (widthX q)) k)
                    (proj₁ (cmpOrd q k (evalN q v) (evalN q (suc v)) e (rng q wf lt) nin))
                    (proj₂ (cmpOrd q k (evalN q v) (evalN q (suc v)) e (rng q wf lt) nin)))
           (sym (cong₂ (λ a b → relX o (bitsI (widthX q)) b a) (xi q wf (l0 refl lt)) (mod2I-okW (widthX q) k)))))

cond-up : ∀ {wx} c v → WFC wx c → suc v < 2 ^ bits wx → (In (+ suc v) (pointsX c) → ⊥)
        → condXI c (+ suc v) ≡ condXI c (+ v)
cond-up (XK k)        v _         lt nin = refl
cond-up (XNot a)      v wf        lt nin = cong (λ z → boolI (eqI z (+ 0))) (cond-up a v wf lt nin)
cond-up (XAnd a b)    v (wa , wb) lt nin =
  cong₂ (λ x y → if nonzeroI x then boolI (nonzeroI y) else (+ 0))
        (cond-up a v wa lt (λ i → nin (in-++ˡ (pointsX a) (pointsX b) i)))
        (cond-up b v wb lt (λ i → nin (in-++ʳ (pointsX a) (pointsX b) i)))
cond-up (XOr a b)     v (wa , wb) lt nin =
  cong₂ (λ x y → if nonzeroI x then (+ 1) else boolI (nonzeroI y))
        (cond-up a v wa lt (λ i → nin (in-++ˡ (pointsX a) (pointsX b) i)))
        (cond-up b v wb lt (λ i → nin (in-++ʳ (pointsX a) (pointsX b) i)))
cond-up (XRel o q k)  v wf        lt nin = rel-cond o q k v wf lt (step q (cmpL q k) v wf lt nin)
cond-up (XRelF o k q) v wf        lt nin = relF-cond o q k v wf lt (step q (cmpL q k) v wf lt nin)

-- ---------------------------------------------------------------------------
-- The cases

key-in : ∀ {k : ℤ} ks → In k ks → In k (keysNext ks)
key-in (k ∷ ks) in-here      = in-here
key-in (k ∷ ks) (in-there i) = in-there (in-there (key-in ks i))

key-next : ∀ {k : ℤ} ks → In k ks → In (addI k (+ 1)) (keysNext ks)
key-next (k ∷ ks) in-here      = in-there in-here
key-next (k ∷ ks) (in-there i) = in-there (in-there (key-next ks i))

suc-eq : ∀ a → addI (+ a) (+ 1) ≡ + suc a
suc-eq a = cong +_ (NP.+-comm a 1)

arms-up : ∀ arms a → (In (+ suc a) (armsPoints arms) → ⊥) → armFor arms (+ suc a) ≡ armFor arms (+ a)
arms-up []                    a nin = refl
arms-up ((ks HT., t) ∷ arms) a nin =
  trans (cong (λ b → if b then HM.Just t else armFor arms (+ suc a))
              (elem-false (+ suc a) ks (λ i → nin (in-++ˡ (keysNext ks) (armsPoints arms) (key-in ks i)))))
  (trans (arms-up arms a (λ i → nin (in-++ʳ (keysNext ks) (armsPoints arms) i)))
         (sym (cong (λ b → if b then HM.Just t else armFor arms (+ a))
                    (elem-false (+ a) ks (λ i → nin (in-++ˡ (keysNext ks) (armsPoints arms)
                                                         (subst (λ z → In z (keysNext ks)) (suc-eq a) (key-next ks i))))))))

-- Where the cases send one more is where they send the value, but at a
-- key or one past it.
case-up : ∀ cs a → (In (+ suc a) (keyPoints cs) → ⊥) → caseFor cs (+ suc a) ≡ caseFor cs (+ a)
case-up (MkCases arms other) a nin = cong (λ m → orElse m other) (arms-up arms a nin)

-- ---------------------------------------------------------------------------
-- The tree

mutual
  TWF : W → Tree → Set
  TWF wx (Exit _)          = ⊤
  TWF wx (Pass _ t)        = TWF wx t
  TWF wx (IfX _ c t f)     = WFC wx c × TWF wx t × TWF wx f
  TWF wx (TabX _ q _ arms) = WF wx q × AWF wx arms

  AWF : W → List (ℤ HT.× Tree) → Set
  AWF wx []                   = ⊤
  AWF wx ((_ HT., t) ∷ arms) = TWF wx t × AWF wx arms

tab-case : ∀ {wx} q cs v → WF wx q → suc v < 2 ^ bits wx → Up q (keyPoints cs) v
         → caseFor cs (evalXI q (+ suc v)) ≡ caseFor cs (evalXI q (+ v))
tab-case q cs v wq lt (e , nin) =
  trans (cong (caseFor cs) (xi q wq lt))
  (trans (cong (λ y → caseFor cs (+ y)) e)
  (trans (case-up cs (evalN q v) (λ i → nin (in-there (subst (λ z → In (+ z) (keyPoints cs)) (sym e) i))))
         (sym (cong (caseFor cs) (xi q wq (l0 refl lt))))))

mutual
  tree-up : ∀ {wx} t v → TWF wx t → suc v < 2 ^ bits wx → (In (+ suc v) (pointsT t) → ⊥)
          → runTree t (+ suc v) ≡ runTree t (+ v)
  tree-up (Exit a)           v _                lt nin = refl
  tree-up (Pass _ t)         v wf               lt nin = tree-up t v wf lt nin
  tree-up (IfX a c t f)      v (wc , wt , wf)   lt nin =
    trans (cong (λ z → if nonzeroI z then runTree t (+ suc v) else runTree f (+ suc v))
                (cond-up c v wc lt (λ i → nin (in-++ˡ (pointsX c) (pointsT t HP.++ pointsT f) i))))
          (cong₂ (λ x y → if nonzeroI (condXI c (+ v)) then x else y)
                 (tree-up t v wt lt (λ i → nin (in-++ʳ (pointsX c) (pointsT t HP.++ pointsT f) (in-++ˡ (pointsT t) (pointsT f) i))))
                 (tree-up f v wf lt (λ i → nin (in-++ʳ (pointsX c) (pointsT t HP.++ pointsT f) (in-++ʳ (pointsT t) (pointsT f) i)))))
  tree-up (TabX a q cs arms) v (wq , wa)        lt nin =
    trans (cong (λ m → runArm arms m (+ suc v))
                (tab-case q cs v wq lt (step q (keyPoints cs) v wq lt (λ i → nin (in-++ˡ (pullX q (keyPoints cs)) (pointsArms arms) i)))))
          (arm-up arms (caseFor cs (evalXI q (+ v))) v wa lt (λ i → nin (in-++ʳ (pullX q (keyPoints cs)) (pointsArms arms) i)))

  arm-up : ∀ {wx} arms m v → AWF wx arms → suc v < 2 ^ bits wx → (In (+ suc v) (pointsArms arms) → ⊥)
         → runArm arms m (+ suc v) ≡ runArm arms m (+ v)
  arm-up arms HM.Nothing  v _  _  _   = refl
  arm-up arms (HM.Just t) v wa lt nin = pick-up arms t v wa lt nin

  pick-up : ∀ {wx} arms t v → AWF wx arms → suc v < 2 ^ bits wx → (In (+ suc v) (pointsArms arms) → ⊥)
          → runPick arms t (+ suc v) ≡ runPick arms t (+ v)
  pick-up []                    t v _         _  _   = refl
  pick-up ((s HT., st) ∷ arms) t v (ws , wa) lt nin =
    cong₂ (λ x y → if s HP.== t then x else y)
          (tree-up st v ws lt (λ i → nin (in-++ˡ (pointsT st) (pointsArms arms) i)))
          (pick-up arms t v wa lt (λ i → nin (in-++ʳ (pointsT st) (pointsArms arms) i)))

-- ---------------------------------------------------------------------------
-- Agreement at every value of x

inRange-T : ∀ x n → n < 2 ^ bits (widthOf x) → inRange x (+ n) ≡ true
inRange-T x n lt = trans (cong (λ b → ltI (+ n) (pow2 b)) (bitsI-ok (widthOf x))) (T-true (NP.<⇒<ᵇ lt))

point-ok : ∀ x cs t ps n → n < 2 ^ bits (widthOf x) → agreesAt x cs t ps ≡ true → In (+ n) (+ 0 ∷ ps)
         → eqMM (caseFor cs (+ n)) (runTree t (+ n)) ≡ true
point-ok x cs t ps n lt ag i =
  subst (λ b → (HP.not b HP.|| eqMM (caseFor cs (+ n)) (runTree t (+ n))) ≡ true) (inRange-T x n lt)
        (all-at (λ p → HP.not (inRange x p) HP.|| eqMM (caseFor cs p) (runTree t p)) (+ 0 ∷ ps) (+ n) ag i)

agree-suc : ∀ x cs t → agreesAt x cs t (pointsT t HP.++ keyPoints cs) ≡ true → TWF (widthOf x) t
          → ∀ v → suc v < 2 ^ bits (widthOf x) → eqMM (caseFor cs (+ v)) (runTree t (+ v)) ≡ true
          → (b : Bool) → HP.elem (+ suc v) (pointsT t HP.++ keyPoints cs) ≡ b
          → eqMM (caseFor cs (+ suc v)) (runTree t (+ suc v)) ≡ true
agree-suc x cs t ag wf v lt ih true  e = point-ok x cs t (pointsT t HP.++ keyPoints cs) (suc v) lt ag (in-there (elem-in (+ suc v) (pointsT t HP.++ keyPoints cs) e))
agree-suc x cs t ag wf v lt ih false e =
  trans (cong₂ eqMM (case-up cs v (λ i → true≢false (trans (sym (in-elem (+ suc v) (pointsT t HP.++ keyPoints cs) (in-++ʳ (pointsT t) (keyPoints cs) i))) e)))
                    (tree-up t v wf lt (λ i → true≢false (trans (sym (in-elem (+ suc v) (pointsT t HP.++ keyPoints cs) (in-++ˡ (pointsT t) (keyPoints cs) i))) e))))
        ih

-- Where the check passed, the tree goes where the cases send every value
-- of x.
agree-top : ∀ x cs t → agreesAt x cs t (pointsT t HP.++ keyPoints cs) ≡ true → TWF (widthOf x) t
          → ∀ v → v < 2 ^ bits (widthOf x) → eqMM (caseFor cs (+ v)) (runTree t (+ v)) ≡ true
agree-top x cs t ag wf zero    lt = point-ok x cs t (pointsT t HP.++ keyPoints cs) 0 lt ag in-here
agree-top x cs t ag wf (suc v) lt =
  agree-suc x cs t ag wf v lt (agree-top x cs t ag wf v (l0 refl lt)) (HP.elem (+ suc v) (pointsT t HP.++ keyPoints cs)) refl

eqMM-ok : ∀ m n → eqMM m n ≡ true → Σ ℤ (λ a → (m ≡ HM.Just a) × (n ≡ HM.Just a))
eqMM-ok (HM.Just b) (HM.Just a) e = b , refl , cong HM.Just (sym (eqI-ok b a e))
eqMM-ok (HM.Just _) HM.Nothing  ()
eqMM-ok HM.Nothing  _           ()
