-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- framePass's step 3 linked (Link.agda): a call's slot arguments are not
-- where it pushes its return address. Both are from the callee's entry
-- stack pointer s, of w bits: the return address at s + j (j below the
-- push), a slot at s + o + m (o its offset, past the push); the two differ
-- by d, more than 0 and less than 2^w, so they differ modulo 2^w (EntryMem's
-- entry-mem).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Disj (cp : ℕ) (dn : Bool) where

open import Data.Nat.DivMod using (m/n≤m)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _^_; _<_; _≤_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂; cong₂)

open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id; mod2-0) renaming (mod2-mod2 to mod2-mod2≤)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2--ˡ)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (nB)

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; null; List; []; _∷_; _++_; iFoldableList; Maybe; Just; Nothing; if_then_else_)
open import Haskell.Data.Maybe using (isJust)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Bool.Base as DB
open import Anamorph.Prim using (leI; ltI; addI)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn using (Region; inside; regionAt; rgOff; rgEnd; rgW; bytesOf; apart)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (bytes-nat; le-ok; lt-ok; apart-ok)

open +-*-Solver using (solve; _:+_; _:-_; :-_; _:=_; con)

-- ---------------------------------------------------------------------------
-- Widths

bits≤64 : ∀ w → bits w ≤ 64
bits≤64 W1  = s≤s z≤n
bits≤64 W8  = NP.m≤m+n 8 56
bits≤64 W16 = NP.m≤m+n 16 48
bits≤64 W32 = NP.m≤m+n 32 32
bits≤64 W64 = NP.≤-refl

nBle : ∀ b (t : Bool) → b ≤ 64 → (if t then b ℕ./ ℕ.suc cp else 0) ≤ 64
nBle b True  h = NP.≤-trans (m/n≤m b (ℕ.suc cp)) h
nBle b False h = z≤n

-- a width's cells: at most its bits
nB≤64 : ∀ w → nB w ≤ 64
nB≤64 w = nBle (bits w) ((bits w ℕ.% ℕ.suc cp) ℕ.≡ᵇ 0) (bits≤64 w)

-- ---------------------------------------------------------------------------
-- Two values apart by d, 0 < d < 2^w: apart modulo 2^w

ring-c : ∀ X D → (X ℤ.+ D) ℤ.- X ≡ D
ring-c = solve 2 (λ X D → (X :+ D) :- X := D) refl

cancel : ∀ w X D → mod2 w (X ℤ.+ D) ≡ mod2 w X → mod2 w D ≡ 0
cancel w X D h =
  trans (cong (mod2 w) (sym (ring-c X D)))
    (trans (sym (mod2--ˡ w (X ℤ.+ D) X))
      (trans (cong (λ z → mod2 w (+ z ℤ.- X)) h)
        (trans (mod2--ˡ w X X) (trans (cong (mod2 w) (ℤP.+-inverseʳ X)) (mod2-0 w)))))

ring-s : ∀ s o m j d → o ℤ.+ m ≡ j ℤ.+ d → (s ℤ.+ o) ℤ.+ m ≡ (s ℤ.+ j) ℤ.+ d
ring-s s o m j d h =
  trans (ℤP.+-assoc s o m) (trans (cong (λ z → s ℤ.+ z) h) (sym (ℤP.+-assoc s j d)))

ne0 : ∀ d → 0 < d → d ≡ 0 → ⊥
ne0 d p refl = NP.<-irrefl refl p

ring-mod : ∀ w s o m j d → o ℤ.+ + m ≡ + j ℤ.+ + d → mod2 w (+ (mod2 w (+ s ℤ.+ o) + m)) ≡ mod2 w ((+ s ℤ.+ + j) ℤ.+ + d)
ring-mod w s o m j d hd =
  trans (cong (mod2 w) (ℤP.pos-+ (mod2 w (+ s ℤ.+ o)) m))
    (trans (mod2-+ˡ w (+ s ℤ.+ o) (+ m)) (cong (mod2 w) (ring-s (+ s) o (+ m) (+ j) (+ d) hd)))

low-w : ∀ w s j → w ≤ 64 → mod2 w (+ mod2 64 (+ s ℤ.+ + j)) ≡ mod2 w (+ s ℤ.+ + j)
low-w w s j w≤ =
  trans (cong (λ z → mod2 w (+ mod2 64 z)) (sym (ℤP.pos-+ s j)))
    (trans (mod2-mod2≤ w≤ (s + j)) (cong (mod2 w) (ℤP.pos-+ s j)))

-- the slot's byte (a = its address + m) is not the pushed one (s + j)
disj : ∀ w s j o m a d → w ≤ 64 → a ≡ mod2 w (+ s ℤ.+ o) + m → a ≡ mod2 64 (+ s ℤ.+ + j)
     → o ℤ.+ + m ≡ + j ℤ.+ + d → 0 < d → d < 2 ^ w → ⊥
disj w s j o m a d w≤ ha hb hd d0 dw =
  ne0 d d0 (trans (sym (mod2-id w dw))
    (cancel w (+ s ℤ.+ + j) (+ d)
      (trans (sym (ring-mod w s o m j d hd))
        (trans (cong (λ z → mod2 w (+ z)) (sym ha))
          (trans (cong (λ z → mod2 w (+ z)) hb) (low-w w s j w≤))))))

ring-u : ∀ s o m d P j → (o ℤ.+ m) ℤ.+ d ≡ (ℤ.- P) ℤ.+ j → ((s ℤ.+ o) ℤ.+ m) ℤ.+ d ≡ (s ℤ.- P) ℤ.+ j
ring-u s o m d P j h =
  trans (cong (ℤ._+ d) (ℤP.+-assoc s o m))
    (trans (ℤP.+-assoc s (o ℤ.+ m) d) (trans (cong (λ z → s ℤ.+ z) h) (sym (ℤP.+-assoc s (ℤ.- P) j))))

-- on a stack growing up the push is below the callee's entry stack
-- pointer s (at s - P): the slot's byte (a = its address + m) is not the
-- pushed one (s - P + j)
disjU : ∀ w s j o m a d P → w ≤ 64 → a ≡ mod2 w (+ s ℤ.+ o) + m → a ≡ mod2 64 (+ mod2 w (+ s ℤ.- + P) ℤ.+ + j)
      → (o ℤ.+ + m) ℤ.+ + d ≡ (ℤ.- + P) ℤ.+ + j → 0 < d → d < 2 ^ w → ⊥
disjU w s j o m a d P w≤ ha hb hd d0 dw =
  ne0 d d0 (trans (sym (mod2-id w dw))
    (cancel w ((+ s ℤ.+ o) ℤ.+ + m) (+ d)
      (trans (cong (mod2 w) (ring-u (+ s) o (+ m) (+ d) (+ P) (+ j) hd))
        (trans (sym (mod2-+ˡ w (+ s ℤ.- + P) (+ j)))
          (trans (sym (low-w w (mod2 w (+ s ℤ.- + P)) j w≤))
            (trans (cong (λ z → mod2 w (+ z)) (sym hb))
              (trans (cong (λ z → mod2 w (+ z)) ha)
                (trans (cong (mod2 w) (ℤP.pos-+ (mod2 w (+ s ℤ.+ o)) m)) (mod2-+ˡ w (+ s ℤ.+ o) (+ m))))))))))

-- The distance, on a stack growing up, from a slot's cell m (its slot at f,
-- n cells, wholly below the depth k = f + n + e) to the push's cell j
-- (just below the callee's entry stack pointer, k + P from sp0).
dU : ℕ → ℕ → ℕ → ℕ → ℕ
dU n e m j = n ∸ m + e + j

dU-pos : ∀ n e m j → m < n → 0 < dU n e m j
dU-pos n e m j h = NP.<-≤-trans (NP.m<n⇒0<n∸m h) (NP.≤-trans (NP.m≤m+n (n ∸ m) e) (NP.m≤m+n (n ∸ m + e) j))

ringU : ∀ f m X e P j → ((f ℤ.- (((f ℤ.+ (m ℤ.+ X)) ℤ.+ e) ℤ.+ P)) ℤ.+ m) ℤ.+ ((X ℤ.+ e) ℤ.+ j) ≡ (ℤ.- P) ℤ.+ j
ringU = solve 6 (λ f m X e P j → ((f :- (((f :+ (m :+ X)) :+ e) :+ P)) :+ m) :+ ((X :+ e) :+ j) := (:- P) :+ j) refl

dU-eq2 : ∀ f e P m j X → ((f ℤ.- (((f ℤ.+ + (m + X)) ℤ.+ + e) ℤ.+ + P)) ℤ.+ + m) ℤ.+ + dU (m + X) e m j ≡ (ℤ.- + P) ℤ.+ + j
dU-eq2 f e P m j X =
  trans (cong₂ (λ a b → ((f ℤ.- (((f ℤ.+ a) ℤ.+ + e) ℤ.+ + P)) ℤ.+ + m) ℤ.+ b)
               (ℤP.pos-+ m X)
               (trans (cong (λ q → + (q + e + j)) (NP.m+n∸m≡n m X))
                      (trans (ℤP.pos-+ (X + e) j) (cong (ℤ._+ + j) (ℤP.pos-+ X e)))))
        (ringU f (+ m) (+ X) (+ e) (+ P) (+ j))

dU-eq : ∀ f k n e P m j o → k ≡ (f ℤ.+ + n) ℤ.+ + e → o ≡ f ℤ.- (k ℤ.+ + P) → m ≤ n
      → (o ℤ.+ + m) ℤ.+ + dU n e m j ≡ (ℤ.- + P) ℤ.+ + j
dU-eq f k n e P m j o hk ho h =
  trans (cong (λ z → (z ℤ.+ + m) ℤ.+ + dU n e m j) (trans ho (cong (λ q → f ℤ.- (q ℤ.+ + P)) hk)))
        (subst (λ N → ((f ℤ.- (((f ℤ.+ + N) ℤ.+ + e) ℤ.+ + P)) ℤ.+ + m) ℤ.+ + dU N e m j ≡ (ℤ.- + P) ℤ.+ + j)
               (NP.m+[n∸m]≡n h) (dU-eq2 f e P m j (n ∸ m)))

ring-w : ∀ f n e P → ((((f ℤ.+ n) ℤ.+ e) ℤ.+ P) ℤ.- f) ≡ (n ℤ.+ e) ℤ.+ P
ring-w = solve 4 (λ f n e P → ((((f :+ n) :+ e) :+ P) :- f) := (n :+ e) :+ P) refl

dU-lim : ∀ f k n e P m j W → k ≡ (f ℤ.+ + n) ℤ.+ + e → (k ℤ.+ + P) ℤ.- f ℤ.≤ + 1048576 → j < P → 21 ≤ W → dU n e m j < 2 ^ W
dU-lim f k n e P m j W hk h jl hW =
  NP.<-≤-trans (NP.≤-<-trans (NP.+-monoˡ-≤ j (NP.+-monoˡ-≤ e (NP.m∸n≤m n m))) (NP.+-monoʳ-< (n + e) jl))
    (NP.≤-trans (ℤP.drop‿+≤+ (subst (ℤ._≤ + 1048576)
                                    (trans (cong (λ q → (q ℤ.+ + P) ℤ.- f) hk)
                                           (trans (ring-w f (+ n) (+ e) (+ P)) (trans (cong (ℤ._+ + P) (sym (ℤP.pos-+ n e))) (sym (ℤP.pos-+ (n + e) P)))))
                                    h))
                (NP.≤-trans (NP.≤ᵇ⇒≤ 1048576 2097152 _) (NP.^-monoʳ-≤ 2 hW)))

ring-n : ∀ f a b c → f ℤ.- (((f ℤ.+ a) ℤ.+ b) ℤ.+ c) ≡ ℤ.- ((a ℤ.+ b) ℤ.+ c)
ring-n = solve 4 (λ f a b c → f :- (((f :+ a) :+ b) :+ c) := :- ((a :+ b) :+ c)) refl

-- on a stack growing up, a slot wholly below the depth k (at f, n > 0
-- cells) is below the callee's entry stack pointer (k + P)
negU : ∀ f k n e P o → k ≡ (f ℤ.+ + n) ℤ.+ + e → o ≡ f ℤ.- (k ℤ.+ + P) → 0 < n → o ℤ.< + 0
negU f k (ℕ.suc n) e P o hk ho _ =
  subst (ℤ._< + 0)
        (sym (trans ho (trans (cong (λ q → f ℤ.- (q ℤ.+ + P)) hk)
                (trans (ring-n f (+ ℕ.suc n) (+ e) (+ P))
                       (cong ℤ.-_ (trans (cong (ℤ._+ + P) (sym (ℤP.pos-+ (ℕ.suc n) e))) (sym (ℤP.pos-+ (ℕ.suc n + e) P))))))))
        ℤ.-<+

-- ---------------------------------------------------------------------------
-- The order, as the check's Booleans

T→≡ : ∀ b → DB.T b → b ≡ True
T→≡ True _ = refl

le-T : ∀ {a b} → a ℤ.≤ b → leI a b ≡ True
le-T {a} {b} h = T→≡ (leI a b) (ℤP.≤⇒≤ᵇ h)

lt-T : ∀ {a b} → a ℤ.< b → ltI a b ≡ True
lt-T {a} {b} h = T→≡ (ltI a b) (ℤP.<⇒<ᵇ h)

tf : True ≡ False → ⊥
tf ()

leF : ∀ a b → leI a b ≡ False → b ℤ.< a
leF a b h = ℤP.≰⇒> (λ q → tf (trans (sym (le-T q)) h))

and-F : ∀ (a b : Bool) → (a && b) ≡ False → (a ≡ False) ⊎ (b ≡ False)
and-F False b h = inj₁ refl
and-F True  b h = inj₂ h

-- ---------------------------------------------------------------------------
-- A byte in a slot at offset f from s0 (+ s0 + f = + y): y ≤ a < y + n, both ways

ring1 : ∀ s a → s ℤ.+ (a ℤ.- s) ≡ a
ring1 = solve 2 (λ s a → s :+ (a :- s) := a) refl

ring-b : ∀ s f m → ((s ℤ.+ f) ℤ.+ m) ℤ.- s ≡ f ℤ.+ m
ring-b = solve 3 (λ s f m → ((s :+ f) :+ m) :- s := f :+ m) refl

top : ∀ s0 f y n → + s0 ℤ.+ f ≡ + y → + s0 ℤ.+ (f ℤ.+ + n) ≡ + (y + n)
top s0 f y n h = trans (sym (ℤP.+-assoc (+ s0) f (+ n))) (trans (cong (ℤ._+ + n) h) (sym (ℤP.pos-+ y n)))

inS-bounds : ∀ s0 f y a n → + s0 ℤ.+ f ≡ + y → f ℤ.≤ (+ a ℤ.- + s0) → (+ a ℤ.- + s0) ℤ.< f ℤ.+ + n → (y ℕ.≤ a) × (a ℕ.< y ℕ.+ n)
inS-bounds s0 f y a n h hl hr =
  ℤP.drop‿+≤+ (subst (ℤ._≤ + a) h (subst (λ z → + s0 ℤ.+ f ℤ.≤ z) (ring1 (+ s0) (+ a)) (ℤP.+-monoʳ-≤ (+ s0) hl)))
  , ℤP.drop‿+<+ (subst (ℤ._< + (y + n)) (ring1 (+ s0) (+ a)) (subst (λ z → + s0 ℤ.+ (+ a ℤ.- + s0) ℤ.< z) (top s0 f y n h) (ℤP.+-monoʳ-< (+ s0) hr)))

off-eq : ∀ s0 f y a m → + s0 ℤ.+ f ≡ + y → a ≡ y + m → + a ℤ.- + s0 ≡ f ℤ.+ + m
off-eq s0 f y a m h refl =
  trans (cong (ℤ._- + s0) (trans (ℤP.pos-+ y m) (cong (ℤ._+ + m) (sym h)))) (ring-b (+ s0) f (+ m))

inS-back : ∀ s0 f y a m n → + s0 ℤ.+ f ≡ + y → a ≡ y + m → m ℕ.< n → (f ℤ.≤ (+ a ℤ.- + s0)) × ((+ a ℤ.- + s0) ℤ.< f ℤ.+ + n)
inS-back s0 f y a m n h ha m<n =
  subst (f ℤ.≤_) (sym (off-eq s0 f y a m h ha)) (subst (ℤ._≤ f ℤ.+ + m) (ℤP.+-identityʳ f) (ℤP.+-monoʳ-≤ f (ℤ.+≤+ z≤n)))
  , subst (ℤ._< f ℤ.+ + n) (sym (off-eq s0 f y a m h ha)) (ℤP.+-monoʳ-< f (ℤ.+<+ m<n))

-- ---------------------------------------------------------------------------
-- A byte in no region (the regions from s0: + s0 + rgOff g = + base)

ring2 : ∀ s c → s ℤ.+ (c ℤ.+ + 1) ≡ (s ℤ.+ c) ℤ.+ + 1
ring2 s c = sym (ℤP.+-assoc s c (+ 1))

out-lo : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base → (+ a ℤ.- + s0) ℤ.< rgOff g → a ℕ.< base
out-lo s0 base a g hb h = ℤP.drop‿+<+ (subst (ℤ._< + base) (ring1 (+ s0) (+ a)) (subst (λ z → + s0 ℤ.+ (+ a ℤ.- + s0) ℤ.< z) hb (ℤP.+-monoʳ-< (+ s0) h)))

out-hi : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base → rgEnd g ℤ.< (+ a ℤ.- + s0) ℤ.+ + 1 → base + nB (rgW g) ℕ.≤ a
out-hi s0 base a g hb h =
  NP.≤-pred (ℤP.drop‿+<+
    (subst₂ ℤ._<_ (trans (cong (λ z → + s0 ℤ.+ (rgOff g ℤ.+ z)) (bytes-nat (rgW g))) (top s0 (rgOff g) base (nB (rgW g)) hb))
                  (trans (ring2 (+ s0) (+ a ℤ.- + s0)) (trans (cong (ℤ._+ + 1) (ring1 (+ s0) (+ a))) (trans (sym (ℤP.pos-+ a 1)) (cong +_ (NP.+-comm a 1)))))
                  (ℤP.+-monoʳ-< (+ s0) h)))

out-c : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base
      → (leI (rgOff g) (+ a ℤ.- + s0) ≡ False) ⊎ (leI ((+ a ℤ.- + s0) ℤ.+ + 1) (rgEnd g) ≡ False) → (a ℕ.< base) ⊎ (base + nB (rgW g) ℕ.≤ a)
out-c s0 base a g hb (inj₁ h) = inj₁ (out-lo s0 base a g hb (leF (rgOff g) (+ a ℤ.- + s0) h))
out-c s0 base a g hb (inj₂ h) = inj₂ (out-hi s0 base a g hb (leF ((+ a ℤ.- + s0) ℤ.+ + 1) (rgEnd g) h))

out-of : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base → inside (+ a ℤ.- + s0) (+ 1) g ≡ False → (a ℕ.< base) ⊎ (base + nB (rgW g) ℕ.≤ a)
out-of s0 base a g hb h = out-c s0 base a g hb (and-F (leI (rgOff g) (+ a ℤ.- + s0)) (leI ((+ a ℤ.- + s0) ℤ.+ + 1) (rgEnd g)) h)

-- ---------------------------------------------------------------------------
-- any, in and out

ai-t : ∀ {A : Set} {p : A → Bool} {y : A} {ys : List A} → Σ A (λ x → In x ys × (p x ≡ True)) → Σ A (λ x → In x (y ∷ ys) × (p x ≡ True))
ai-t (x , i , h) = x , in-there i , h

ai-b : ∀ {A : Set} (p : A → Bool) y (ys : List A) (b : Bool) → p y ≡ b → (b || any p ys) ≡ True → Σ A (λ x → In x (y ∷ ys) × (p x ≡ True))
any-in : ∀ {A : Set} (p : A → Bool) (xs : List A) → any p xs ≡ True → Σ A (λ x → In x xs × (p x ≡ True))
ai-b p y ys True  e h = y , in-here , e
ai-b p y ys False e h = ai-t (any-in p ys h)
any-in p (y ∷ ys) h = ai-b p y ys (p y) refl h

or-T′ : ∀ (a : Bool) → (a || True) ≡ True
or-T′ True  = refl
or-T′ False = refl

any-intro : ∀ {A : Set} (p : A → Bool) (xs : List A) x → In x xs → p x ≡ True → any p xs ≡ True
any-intro p (y ∷ ys) x in-here      h = cong (_|| any p ys) h
any-intro p (y ∷ ys) x (in-there i) h = trans (cong (p y ||_) (any-intro p ys x i h)) (or-T′ (p y))

-- ---------------------------------------------------------------------------
-- Lists, Booleans, regions

null-nil : ∀ {A : Set} (xs : List A) → null xs ≡ True → xs ≡ []
null-nil [] _ = refl

app-nil : ∀ {A : Set} (xs : List A) → (xs ++ []) ≡ xs
app-nil []       = refl
app-nil (x ∷ xs) = cong (x ∷_) (app-nil xs)

and-T2 : ∀ (a : Bool) → (a && True) ≡ False → a ≡ False
and-T2 False _ = refl

and-TT : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
and-TT refl refl = refl

isJ-F : ∀ {A : Set} (m : Maybe A) → isJust m ≡ False → m ≡ Nothing
isJ-F Nothing _ = refl

ra-none : ∀ gs c n → regionAt gs c n ≡ Nothing → ∀ g → In g gs → inside c n g ≡ False
ra-none-b : ∀ h hs c n (b : Bool) → inside c n h ≡ b → (if b then Just h else regionAt hs c n) ≡ Nothing → ∀ g → In g (h ∷ hs) → inside c n g ≡ False
ra-none-b h hs c n False e q g in-here      = e
ra-none-b h hs c n False e q g (in-there i) = ra-none hs c n q g i
ra-none (h ∷ hs) c n q = ra-none-b h hs c n (inside c n h) refl q


-- ---------------------------------------------------------------------------
-- The distance, for a push of P bytes (j below it) and a slot e bytes past
-- it (its byte m): d = e + (P - j) + m

d-of : ℕ → ℕ → ℕ → ℕ → ℕ
d-of e P j m = e + (P ∸ j) + m

d-pos : ∀ e P j m → j < P → 0 < d-of e P j m
d-pos e P j m h = NP.<-≤-trans (NP.m<n⇒0<n∸m h) (NP.≤-trans (NP.m≤n+m (P ∸ j) e) (NP.m≤m+n (e + (P ∸ j)) m))

d-lim : ∀ e P j m W → e + P < 1048576 → m < 64 → 21 ≤ W → d-of e P j m < 2 ^ W
d-lim e P j m W h1 h2 h3 =
  NP.<-≤-trans (NP.≤-<-trans (NP.+-monoˡ-≤ m (NP.+-monoʳ-≤ e (NP.m∸n≤m P j))) (NP.+-mono-< h1 h2))
               (NP.≤-trans (NP.≤ᵇ⇒≤ 1048640 2097152 _) (NP.^-monoʳ-≤ 2 h3))

ring-d : ∀ e i q m → (e ℤ.+ (i ℤ.+ q)) ℤ.+ m ≡ i ℤ.+ ((e ℤ.+ q) ℤ.+ m)
ring-d = solve 4 (λ e i q m → (e :+ (i :+ q)) :+ m := i :+ ((e :+ q) :+ m)) refl

od-eq : ∀ e P j m → j ≤ P → (+ e ℤ.+ + P) ℤ.+ + m ≡ + j ℤ.+ + d-of e P j m
od-eq e P j m h =
  trans (cong (λ z → (+ e ℤ.+ z) ℤ.+ + m) (trans (cong +_ (sym (NP.m+[n∸m]≡n h))) (ℤP.pos-+ j (P ∸ j))))
    (trans (ring-d (+ e) (+ j) (+ (P ∸ j)) (+ m))
           (cong (λ z → + j ℤ.+ z) (sym (trans (ℤP.pos-+ (e + (P ∸ j)) m) (cong (ℤ._+ + m) (ℤP.pos-+ e (P ∸ j)))))))

ring-o : ∀ k e q → (k ℤ.+ e) ℤ.- (k ℤ.- q) ≡ e ℤ.+ q
ring-o = solve 3 (λ k e q → (k :+ e) :- (k :- q) := e :+ q) refl

o-eq : ∀ k f e P o → f ≡ k ℤ.+ + e → o ≡ f ℤ.- (k ℤ.- + P) → o ≡ + e ℤ.+ + P
o-eq k f e P o hf ho = trans ho (trans (cong (λ z → z ℤ.- (k ℤ.- + P)) hf) (ring-o k (+ e) (+ P)))

ring-z : ∀ k e → (k ℤ.+ e) ℤ.- k ≡ e
ring-z = solve 2 (λ k e → (k :+ e) :- k := e) refl

eP-lim : ∀ k f e P → f ≡ k ℤ.+ + e → (f ℤ.- k) ℤ.+ + P ℤ.< + 1048576 → e + P < 1048576
eP-lim k f e P hf h =
  ℤP.drop‿+<+ (subst (ℤ._< + 1048576) (trans (cong (λ z → (z ℤ.- k) ℤ.+ + P) hf) (trans (cong (ℤ._+ + P) (ring-z k (+ e))) (sym (ℤP.pos-+ e P)))) h)

-- ---------------------------------------------------------------------------
-- In a region or not, from its address (+ s0 + rgOff g = + base)

leI-F : ∀ a b → b ℤ.< a → leI a b ≡ False
leI-F2 : ∀ a b → b ℤ.< a → (x : Bool) → leI a b ≡ x → leI a b ≡ False
leI-F2 a b h True  e = ⊥-elim (ℤP.<⇒≱ h (le-ok e))
leI-F2 a b h False e = e
leI-F a b h = leI-F2 a b h (leI a b) refl

ltI-F : ∀ a b → b ℤ.≤ a → ltI a b ≡ False
ltI-F2 : ∀ a b → b ℤ.≤ a → (x : Bool) → ltI a b ≡ x → ltI a b ≡ False
ltI-F2 a b h True  e = ⊥-elim (ℤP.<⇒≱ (lt-ok e) h)
ltI-F2 a b h False e = e
ltI-F a b h = ltI-F2 a b h (ltI a b) refl

and-Fl : ∀ {a : Bool} (b : Bool) → a ≡ False → (a && b) ≡ False
and-Fl b refl = refl

and-Fr : ∀ (a : Bool) {b : Bool} → b ≡ False → (a && b) ≡ False
and-Fr True  refl = refl
and-Fr False refl = refl

-- (ℤ: a - s0 below rgOff when a is below base; at or past rgEnd when a is at or past base + n)
lt-off : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base → a ℕ.< base → (+ a ℤ.- + s0) ℤ.< rgOff g
lt-off s0 base a g hb h =
  subst (λ z → (+ a ℤ.- + s0) ℤ.< z) (ring-z (+ s0) (rgOff g)) (ℤP.+-monoˡ-< (ℤ.- + s0) (subst (+ a ℤ.<_) (sym hb) (ℤ.+<+ h)))

ge-end : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base → base + nB (rgW g) ℕ.≤ a → rgEnd g ℤ.≤ (+ a ℤ.- + s0)
ge-end s0 base a g hb h =
  subst (ℤ._≤ (+ a ℤ.- + s0)) (trans (ring-z (+ s0) (rgOff g ℤ.+ + nB (rgW g))) (cong (λ z → rgOff g ℤ.+ z) (sym (bytes-nat (rgW g)))))
    (ℤP.+-monoˡ-≤ (ℤ.- + s0) (subst (ℤ._≤ + a) (sym (top s0 (rgOff g) base (nB (rgW g)) hb)) (ℤ.+≤+ h)))

lt1 : ∀ x → x ℤ.< x ℤ.+ + 1
lt1 x = subst (ℤ._< x ℤ.+ + 1) (ℤP.+-identityʳ x) (ℤP.+-monoʳ-< x (ℤ.+<+ (s≤s z≤n)))

out-in-F : ∀ s0 base a (g : Region) → + s0 ℤ.+ rgOff g ≡ + base → (a ℕ.< base) ⊎ (base + nB (rgW g) ℕ.≤ a)
         → inside (+ a ℤ.- + s0) (+ 1) g ≡ False
out-in-F s0 base a g hb (inj₁ h) = and-Fl _ (leI-F (rgOff g) (+ a ℤ.- + s0) (lt-off s0 base a g hb h))
out-in-F s0 base a g hb (inj₂ h) =
  and-Fr (leI (rgOff g) (+ a ℤ.- + s0))
    (leI-F ((+ a ℤ.- + s0) ℤ.+ + 1) (rgEnd g) (ℤP.≤-<-trans (ge-end s0 base a g hb h) (lt1 (+ a ℤ.- + s0))))

ra-nb : ∀ h hs c n (b : Bool) → b ≡ False → regionAt hs c n ≡ Nothing → (if b then Just h else regionAt hs c n) ≡ Nothing
ra-nb h hs c n False _ q = q

ra-nothing : ∀ gs c n → (∀ g → In g gs → inside c n g ≡ False) → regionAt gs c n ≡ Nothing
ra-nothing []       c n h = refl
ra-nothing (g ∷ gs) c n h = ra-nb g gs c n (inside c n g) (h g in-here) (ra-nothing gs c n (λ q i → h q (in-there i)))

-- a region's byte: inside it, so in some region
off-j : ∀ s0 (g : Region) base j → + s0 ℤ.+ rgOff g ≡ + base → (+ (base + j) ℤ.- + s0) ≡ rgOff g ℤ.+ + j
off-j s0 g base j hb = trans (cong (ℤ._- + s0) (trans (ℤP.pos-+ base j) (cong (ℤ._+ + j) (sym hb)))) (ring-b (+ s0) (rgOff g) (+ j))

in-in-T : ∀ s0 (g : Region) base j → + s0 ℤ.+ rgOff g ≡ + base → j ℕ.< nB (rgW g) → inside (+ (base + j) ℤ.- + s0) (+ 1) g ≡ True
in-in-T s0 g base j hb lt =
  subst (λ z → inside z (+ 1) g ≡ True) (sym (off-j s0 g base j hb))
    (and-TT (le-T (subst (ℤ._≤ rgOff g ℤ.+ + j) (ℤP.+-identityʳ (rgOff g)) (ℤP.+-monoʳ-≤ (rgOff g) (ℤ.+≤+ z≤n))))
            (le-T (subst (λ z → (rgOff g ℤ.+ + j) ℤ.+ + 1 ℤ.≤ rgOff g ℤ.+ z) (sym (bytes-nat (rgW g)))
                    (subst (ℤ._≤ rgOff g ℤ.+ + nB (rgW g)) (sym (ℤP.+-assoc (rgOff g) (+ j) (+ 1)))
                       (ℤP.+-monoʳ-≤ (rgOff g) (subst (ℤ._≤ + nB (rgW g)) (ℤP.pos-+ j 1) (ℤ.+≤+ (subst (ℕ._≤ nB (rgW g)) (NP.+-comm 1 j) lt))))))))

ra-jb : ∀ h hs c n g (b : Bool) → inside c n h ≡ b → In g (h ∷ hs) → inside c n g ≡ True → (In g hs → isJust (regionAt hs c n) ≡ True)
      → isJust (if b then Just h else regionAt hs c n) ≡ True
ra-jb h hs c n g True  e i t ih = refl
ra-jb h hs c n g False e in-here      t ih = ⊥-elim (tf (trans (sym t) e))
ra-jb h hs c n g False e (in-there i) t ih = ih i

ra-just : ∀ gs c n g → In g gs → inside c n g ≡ True → isJust (regionAt gs c n) ≡ True
ra-just (h ∷ hs) c n g i t = ra-jb h hs c n g (inside c n h) refl i t (λ i′ → ra-just hs c n g i′ t)

-- any, false: each false
any-none : ∀ {A : Set} (p : A → Bool) (xs : List A) → (∀ x → In x xs → p x ≡ False) → any p xs ≡ False
any-none p []       h = refl
any-none p (x ∷ xs) h = trans (cong (_|| any p xs) (h x in-here)) (any-none p xs (λ y i → h y (in-there i)))

afa : ∀ {A : Set} (p : A → Bool) (xs : List A) → any p xs ≡ False → ∀ x → In x xs → (b : Bool) → p x ≡ b → p x ≡ False
afa p xs h x i True  e = ⊥-elim (tf (trans (sym (any-intro p xs x i e)) h))
afa p xs h x i False e = e

any-F-all : ∀ {A : Set} (p : A → Bool) (xs : List A) → any p xs ≡ False → ∀ x → In x xs → p x ≡ False
any-F-all p xs h x i = afa p xs h x i (p x) refl

-- a byte of a region apart from a slot: not in the slot
or-F : ∀ (a b : Bool) → (a || b) ≡ False → (a ≡ False) × (b ≡ False)
or-F False False _ = refl , refl

not-F : ∀ (a : Bool) → not a ≡ False → a ≡ True
not-F True _ = refl

inSlot-F : ∀ (c f : ℤ) (n : ℕ) (g : Region) → rgOff g ℤ.≤ c → c ℤ.< rgOff g ℤ.+ + nB (rgW g)
         → (f ℤ.+ + n ℤ.≤ rgOff g) ⊎ (rgOff g ℤ.+ + nB (rgW g) ℤ.≤ f)
         → (leI f c && ltI c (f ℤ.+ + n)) ≡ False
inSlot-F c f n g lo hi (inj₁ h) = and-Fr (leI f c) (ltI-F c (f ℤ.+ + n) (ℤP.≤-trans h lo))
inSlot-F c f n g lo hi (inj₂ h) = and-Fl _ (leI-F f c (ℤP.<-≤-trans hi h))

