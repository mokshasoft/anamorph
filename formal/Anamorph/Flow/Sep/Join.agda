-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- The whole merged from its parts (plan 0.16, section 3): the expression
-- separating writes to a whole before it is read, each part from a
-- variable that holds it, has the machine's value of the whole.
module Anamorph.Flow.Sep.Join where

open import Haskell.Prelude using (Bool; True; False; _&&_; not; _==_; String; ⊥; filter; map; reverse; flip; _++_)
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)
open import Haskell.Prim.Foldable using (foldr)

open import Data.Bool.Base using (true; false; _∧_; _∨_; _xor_)
import           Data.Bool.Base as B
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; _<ᵇ_; _^_)
import           Data.Nat.Properties as NP
import           Data.Integer.Properties as IP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim using (addI; subI; mulI; pow2; eqI; andI; xorI)
open import Anamorph.Flow.Sep
open import Anamorph.Prim.Names.Laws using (T≢F)
open import Anamorph.Flow.Live.Parts using (bitsI-bits)
open import Anamorph.Word using (mod2; andN; orN; xorN)
open import Anamorph.Word.Bits using (bitAt; bitAt-0; andN-bit; orN-bit; xorN-bit; mul-bit; mod-bit; bit-ext)
open import Anamorph.Word.BitLaws using (ones-bit)
open import Anamorph.Word.Slice using (T-≡)
open import Data.List.Base using () renaming (foldl to foldlˡ)
open import Anamorph.Flow.Sep.Rel using (Outside; jlt; nlt-F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Data.Bool.Properties using (∧-identityʳ; ∨-zeroʳ; ∨-identityʳ; ∧-zeroʳ; ∧-distribʳ-∨)
open import Data.Maybe.Base using (just; _>>=_)
import           Data.Maybe.Base as DM
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Typing using (_∶_; tReg; tBin; tShift; tConst)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (simplifyT; cnst; resize)
open import Anamorph.IR.Simplify.Typing using (simplifyT-t; resize-t)
open import Anamorph.IR.Simplify.Value.Base using (run)
import           Anamorph.IR.Simplify.Value as V
import           Anamorph.IR.Simplify.Value.Width as Wd
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)
open import Anamorph.Word.BitLaws using (bitAt-below)
open import Anamorph.Word.Slice using (slice; slice-bit; ≡-T)
open import Anamorph.Word.Shift using (shl-bit)
open import Anamorph.Word using () renaming (shl to shlN; or to orW; and to andW)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sep.Rel using (_∈V_; SepWorld; module Rels; WW; wn; PartOr; inPart; outside; partOr; off-nat)
open import Anamorph.Flow.Sep.Read using (module Reads; whole-part)
open import Anamorph.Flow.Prop.Block using (foldl-same)

nlt-ᵇ : ∀ {o i} → o ≤ i → (i <ᵇ o) ≡ false
nlt-ᵇ {o} {i} le = nlt-F i o (i <ᵇ o) refl (NP.≤⇒≯ le)

-- ---------------------------------------------------------------------------
-- The constants, as naturals

-- A part's bits in place.
rangeN : ℕ → ℕ → ℕ
rangeN o k = (2 ^ k ∸ 1) * 2 ^ o

pos1 : ∀ k → 1 ℕ.≤ 2 ^ k
pos1 zero    = ℕ.s≤s ℕ.z≤n
pos1 (suc k) = NP.≤-trans (pos1 k) (NP.m≤m+n (2 ^ k) _)

sub1 : ∀ k → subI (+ (2 ^ k)) (+ 1) ≡ + (2 ^ k ∸ 1)
sub1 k = trans (IP.m-n≡m⊖n (2 ^ k) 1) (IP.⊖-≥ (pos1 k))

range-nat : ∀ o (p : Reg) → rangeOf (+ o HT., p) ≡ + rangeN o (bits (regW p))
range-nat o p =
  trans (cong (λ z → mulI (subI (pow2 z) (+ 1)) (+ (2 ^ o))) (bitsI-bits (regW p)))
        (trans (cong (λ z → mulI z (+ (2 ^ o))) (sub1 (bits (regW p)))) (sym (IP.pos-* (2 ^ bits (regW p) ∸ 1) (2 ^ o))))

range-bit : ∀ o k i → bitAt (rangeN o k) i ≡ (B.if i <ᵇ o then false else ((i ∸ o) <ᵇ k))
range-bit o k i = trans (mul-bit o (2 ^ k ∸ 1) i) (cong (λ z → B.if i <ᵇ o then false else z) (ones-bit k (i ∸ o)))

-- A part's range, an offset that is no natural giving none (pow2 of it is 0).
rangeOfN : ℤ HT.× Reg → ℕ
rangeOfN (+ o HT., p)      = rangeN o (bits (regW p))
rangeOfN (-[1+ n ] HT., p) = 0

range-natZ : ∀ op → rangeOf op ≡ + rangeOfN op
range-natZ (+ o HT., p)      = range-nat o p
range-natZ (-[1+ n ] HT., p) = IP.*-zeroʳ (subI (pow2 (bitsI (regW p))) (+ 1))

keepN : ℕ → List (ℤ HT.× Reg) → ℕ
keepN F []        = F
keepN F (op ∷ os) = andN (keepN F os) (xorN F (rangeOfN op))

keep-nat : ∀ F os → keepOf (+ F) os ≡ + keepN F os
keep-nat F []        = refl
keep-nat F (op ∷ os) =
  cong₂ (λ a b → andI a (xorI (+ F) b)) (keep-nat F os) (range-natZ op)

anyR : List (ℤ HT.× Reg) → ℕ → Bool
anyR []        i = false
anyR (op ∷ os) i = bitAt (rangeOfN op) i ∨ anyR os i

keep-step : ∀ f r a → ((f ∧ B.not a) ∧ (f xor r)) ≡ (f ∧ B.not (r ∨ a))
keep-step false r     a     = refl
keep-step true  false false = refl
keep-step true  false true  = refl
keep-step true  true  false = refl
keep-step true  true  true  = refl

keep-bit : ∀ F os i → bitAt (keepN F os) i ≡ (bitAt F i ∧ B.not (anyR os i))
keep-bit F []        i = sym (∧-identityʳ (bitAt F i))
keep-bit F (op ∷ os) i =
  trans (andN-bit (keepN F os) (xorN F (rangeOfN op)) i)
    (trans (cong₂ _∧_ (keep-bit F os i) (xorN-bit F (rangeOfN op) i))
           (keep-step (bitAt F i) (bitAt (rangeOfN op) i) (anyR os i)))

-- In a part's range, or not.
range-in : ∀ o k i → o ≤ i → i < o + k → bitAt (rangeN o k) i ≡ true
range-in o k i a b =
  trans (range-bit o k i)
    (trans (cong (λ z → B.if z then false else ((i ∸ o) <ᵇ k)) (nlt-ᵇ a)) (T-≡ (NP.<⇒<ᵇ (jlt a b))))

range-out : ∀ o k i → i < o ⊎ o + k ≤ i → bitAt (rangeN o k) i ≡ false
range-out o k i (inj₁ lt) = trans (range-bit o k i) (cong (λ z → B.if z then false else ((i ∸ o) <ᵇ k)) (T-≡ (NP.<⇒<ᵇ lt)))
range-out o k i (inj₂ le) =
  trans (range-bit o k i)
    (trans (cong (λ z → B.if z then false else ((i ∸ o) <ᵇ k)) (nlt-ᵇ (NP.≤-trans (NP.m≤m+n o k) le)))
           (nlt-ᵇ (subst (_≤ i ∸ o) (NP.m+n∸m≡n o k) (NP.∸-monoˡ-≤ o le))))

anyR-in : ∀ {o p} os i → In (+ o HT., p) os → o ≤ i → i < o + bits (regW p) → anyR os i ≡ true
anyR-in (op ∷ os) i in-here      a b = cong (_∨ anyR os i) (range-in _ _ i a b)
anyR-in (op ∷ os) i (in-there t) a b = trans (cong (bitAt (rangeOfN op) i ∨_) (anyR-in os i t a b)) (∨-zeroʳ _)

anyR-out : ∀ os i → Outside os i → anyR os i ≡ false
anyR-out []                       i f = refl
anyR-out ((+ o HT., p) ∷ os)      i f = cong₂ _∨_ (range-out o (bits (regW p)) i (f in-here)) (anyR-out os i (λ t → f (in-there t)))
anyR-out ((-[1+ n ] HT., p) ∷ os) i f = cong₂ _∨_ (bitAt-0 i) (anyR-out os i (λ t → f (in-there t)))

-- ---------------------------------------------------------------------------
-- Lists

flt-in : ∀ {A : Set} (q : A → Bool) (x y : A) (xs : List A) (b : Bool) → q y ≡ b
       → (In x xs → q x ≡ True → In x (filter q xs)) → In x (y ∷ xs) → q x ≡ True
       → In x (if b then y ∷ filter q xs else filter q xs)
flt-in q x y xs True  e ih in-here      qx = in-here
flt-in q x y xs True  e ih (in-there t) qx = in-there (ih t qx)
flt-in q x y xs False e ih in-here      qx = magic (T≢F qx e)
flt-in q x y xs False e ih (in-there t) qx = ih t qx

in-filterL : ∀ {A : Set} (q : A → Bool) (x : A) (xs : List A) → In x xs → q x ≡ True → In x (filter q xs)
in-filterL q x (y ∷ xs) t qx = flt-in q x y xs (q y) refl (in-filterL q x xs) t qx

flt-out : ∀ {A : Set} (q : A → Bool) (x y : A) (xs : List A) (b : Bool) → q y ≡ b
        → (In x (filter q xs) → In x xs × q x ≡ True)
        → In x (if b then y ∷ filter q xs else filter q xs) → In x (y ∷ xs) × q x ≡ True
flt-out q x y xs True  e ih in-here      = in-here , e
flt-out q x y xs True  e ih (in-there t) = Data.Product.Base.map in-there (λ u → u) (ih t)
flt-out q x y xs False e ih t            = Data.Product.Base.map in-there (λ u → u) (ih t)

out-filterL : ∀ {A : Set} (q : A → Bool) (x : A) (xs : List A) → In x (filter q xs) → In x xs × q x ≡ True
out-filterL q x []       ()
out-filterL q x (y ∷ xs) t = flt-out q x y xs (q y) refl (out-filterL q x xs) t

or-rot : ∀ a b c → (b ∨ (a ∨ c)) ≡ ((a ∨ b) ∨ c)
or-rot false b     c = refl
or-rot true  false c = refl
or-rot true  true  c = refl

anyR-revl : ∀ acc xs i → anyR (foldlˡ (λ ys y → y ∷ ys) acc xs) i ≡ (anyR xs i ∨ anyR acc i)
anyR-revl acc []       i = refl
anyR-revl acc (y ∷ xs) i = trans (anyR-revl (y ∷ acc) xs i) (or-rot (bitAt (rangeOfN y) i) (anyR xs i) (anyR acc i))

anyR-rev : ∀ xs i → anyR (reverse xs) i ≡ anyR xs i
anyR-rev xs i = trans (cong (λ z → anyR z i) (foldl-same (flip _∷_) [] xs)) (trans (anyR-revl [] xs i) (∨-identityʳ _))

-- ---------------------------------------------------------------------------
-- Bits

low-by : ∀ W x i → x < 2 ^ W → (c : Bool) → (i <ᵇ W) ≡ c → (bitAt x i ∧ (i <ᵇ W)) ≡ bitAt x i
low-by W x i lt true  e = trans (cong (bitAt x i ∧_) e) (∧-identityʳ _)
low-by W x i lt false e = trans (cong (bitAt x i ∧_) e) (trans (∧-zeroʳ _) (sym (bitAt-below W x i lt e)))

low-and : ∀ W x i → x < 2 ^ W → (bitAt x i ∧ (i <ᵇ W)) ≡ bitAt x i
low-and W x i lt = low-by W x i lt (i <ᵇ W) refl

T≢f : ∀ {A : Set} → true ≡ false → A
T≢f ()

bit-lt-by : ∀ W x i → x < 2 ^ W → bitAt x i ≡ true → Dec (i < W) → i < W
bit-lt-by W x i lt b (yes l) = l
bit-lt-by W x i lt b (no n)  = T≢f (trans (sym b) (bitAt-below W x i lt (nlt-F i W (i <ᵇ W) refl n)))

bit-lt : ∀ W x i → x < 2 ^ W → bitAt x i ≡ true → i < W
bit-lt W x i lt b = bit-lt-by W x i lt b (i NP.<? W)

-- ---------------------------------------------------------------------------
-- Small facts

bool3t : ∀ b → (((b ∧ true) ∧ true) ∧ true) ≡ b
bool3t false = refl
bool3t true  = refl

bool3 : ∀ a b e → (a ≡ true → e ≡ true) → ((a ∧ ((b ∧ e) ∧ e)) ∧ e) ≡ (a ∧ b)
bool3 false b e h = refl
bool3 true  b e h = trans (cong (λ z → ((b ∧ z) ∧ z) ∧ z) (h refl)) (bool3t b)

bool4t : ∀ c → ((c ∧ true) ∧ true) ≡ (c ∧ true)
bool4t false = refl
bool4t true  = refl

bool4 : ∀ a c d e → (a ≡ true → d ≡ true) → (a ≡ true → e ≡ true) → (((a ∧ c) ∧ d) ∧ e) ≡ (c ∧ a)
bool4 false c d e hd he = sym (∧-zeroʳ c)
bool4 true  c d e hd he = trans (cong₂ (λ x y → (c ∧ x) ∧ y) (hd refl) (he refl)) (bool4t c)

and-imp : ∀ a b → (b ≡ true → a ≡ true) → (a ∧ b) ≡ b
and-imp a false h = ∧-zeroʳ a
and-imp a true  h = cong (_∧ true) (h refl)

notT : ∀ a → false ≡ (true ∧ B.not a) → a ≡ true
notT true  e = refl
notT false ()

not-T : ∀ {b} → not b ≡ True → b ≡ False
not-T {False} e = refl
not-T {True}  ()

bits1 : ∀ w → 0 < bits w
bits1 W1  = ℕ.s≤s ℕ.z≤n
bits1 W8  = ℕ.s≤s ℕ.z≤n
bits1 W16 = ℕ.s≤s ℕ.z≤n
bits1 W32 = ℕ.s≤s ℕ.z≤n
bits1 W64 = ℕ.s≤s ℕ.z≤n

bits≤64 : ∀ w → bits w ≤ 64
bits≤64 W1  = NP.m≤m+n 1 63
bits≤64 W8  = NP.m≤m+n 8 56
bits≤64 W16 = NP.m≤m+n 16 48
bits≤64 W32 = NP.m≤m+n 32 32
bits≤64 W64 = NP.≤-refl

cnst-t : ∀ w k → cnst w k ∶ w
cnst-t w k = subst (λ z → Const w z ∶ w) (sym (mod2I-okW w k)) (tConst (mod2-< (bits w) k))

shl-lt-by : ∀ W x k (c : Bool) → (k <ᵇ W) ≡ c → shlN W x k < 2 ^ W
shl-lt-by W x k true  e = subst (λ z → (B.if z then mod2 W (+ (x * 2 ^ k)) else 0) < 2 ^ W) (sym e) (mod2-< W (+ (x * 2 ^ k)))
shl-lt-by W x k false e = subst (λ z → (B.if z then mod2 W (+ (x * 2 ^ k)) else 0) < 2 ^ W) (sym e) (NP.m^n>0 2 W)

shl-lt : ∀ W x k → shlN W x k < 2 ^ W
shl-lt W x k = shl-lt-by W x k (k <ᵇ W) refl

amt : ∀ n → n < 256 → mod2 (bits W8) (mod2I (bitsI W8) (+ n)) ≡ n
amt n lt = trans (cong (mod2 8) (mod2I-okW W8 (+ n))) (trans (cong (λ z → mod2 8 (+ z)) (mod2-id 8 lt)) (mod2-id 8 lt))

ge-of : ∀ {o i} → (i <ᵇ o) ≡ false → o ≤ i
ge-of e = NP.≮⇒≥ (λ lt → T≢f (trans (sym (T-≡ (NP.<⇒<ᵇ lt))) e))

rv-c : ∀ {A : Set} {x : A} (acc : List A) (y : A) (xs : List A) → In x xs ⊎ In x (y ∷ acc) → In x (y ∷ xs) ⊎ In x acc
rv-c acc y xs (inj₁ t)            = inj₁ (in-there t)
rv-c acc y xs (inj₂ in-here)      = inj₁ in-here
rv-c acc y xs (inj₂ (in-there t)) = inj₂ t

rv-l : ∀ {A : Set} {x : A} (acc xs : List A) → In x (foldlˡ (λ ys y → y ∷ ys) acc xs) → In x xs ⊎ In x acc
rv-l acc []       t = inj₂ t
rv-l acc (y ∷ xs) t = rv-c acc y xs (rv-l (y ∷ acc) xs t)

rv-done : ∀ {A : Set} {x : A} {xs : List A} → In x xs ⊎ In x [] → In x xs
rv-done (inj₁ t) = t

in-revH : ∀ {A : Set} {x : A} (xs : List A) → In x (reverse xs) → In x xs
in-revH {x = x} xs t = rv-done (rv-l [] xs (subst (In x) (foldl-same (flip _∷_) [] xs) t))

-- ---------------------------------------------------------------------------
-- The merged whole's value

module Joins (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Reads sc F (SepWorld.model SW) using (E; CA)

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) {v : View} (iv : v ∈V VS) where

    Vv : ℕ
    Vv = mod2 (WW v) (regs σ (wn v))

    Tw : ℕ
    Tw = mod2 (WW v) (regs τ (wn v))

    own : List (ℤ HT.× Reg)
    own = ownParts h v

    -- An expression of the whole's width, with its value's bits.
    record Ev (e : Expr) (f : ℕ → Bool) : Set where
      field
        ev-x  : ℕ
        ev-e  : E τ e ≡ just ev-x
        ev-lt : ev-x < 2 ^ WW v
        ev-t  : e ∶ regW (vWhole v)
        ev-b  : ∀ i → bitAt ev-x i ≡ f i
    open Ev

    ev-conv : ∀ {e f g} → Ev e f → (∀ i → f i ≡ g i) → Ev e g
    ev-conv A fg = record { ev-x = ev-x A ; ev-e = ev-e A ; ev-lt = ev-lt A ; ev-t = ev-t A ; ev-b = λ i → trans (ev-b A i) (fg i) }

    or-bits : ∀ x y i → x < 2 ^ WW v → y < 2 ^ WW v → bitAt (orW (WW v) x y) i ≡ (bitAt x i ∨ bitAt y i)
    or-bits x y i lx ly =
      trans (mod-bit (WW v) (orN x y) i)
        (trans (cong (_∧ (i <ᵇ WW v)) (orN-bit x y i))
          (trans (∧-distribʳ-∨ (i <ᵇ WW v) (bitAt x i) (bitAt y i)) (cong₂ _∨_ (low-and (WW v) x i lx) (low-and (WW v) y i ly))))

    ev-or : ∀ {e e2 es f g} → Ev e f → Ev (orAll (e2 ∷ es)) g → Ev (orAll (e ∷ e2 ∷ es)) (λ i → f i ∨ g i)
    ev-or {e} {e2} {es} A B = record
      { ev-x  = orW (WW v) (ev-x A) (ev-x B)
      ; ev-e  = trans (cong (λ m → m >>= λ x → E τ (orAll (e2 ∷ es)) >>= λ y → just (orW (bits (widthOf e)) x y)) (ev-e A))
                  (trans (cong (λ m → m >>= λ y → just (orW (bits (widthOf e)) (ev-x A) y)) (ev-e B))
                         (cong (λ u → just (orW (bits u) (ev-x A) (ev-x B))) (widthOf-sound (ev-t A))))
      ; ev-lt = mod2-< (WW v) (+ orN (ev-x A) (ev-x B))
      ; ev-t  = tBin (ev-t A) (ev-t B)
      ; ev-b  = λ i → trans (or-bits _ _ i (ev-lt A) (ev-lt B)) (cong₂ _∨_ (ev-b A i) (ev-b B i)) }

    -- The bits no part held by itself names.
    full-nat : subI (pow2 (bitsI (regW (vWhole v)))) (+ 1) ≡ + (2 ^ WW v ∸ 1)
    full-nat = trans (cong (λ z → subI (pow2 z) (+ 1)) (bitsI-bits (regW (vWhole v)))) (sub1 (WW v))

    kn : ℕ
    kn = keepN (2 ^ WW v ∸ 1) own

    keepI : ℤ
    keepI = keepOf (subI (pow2 (bitsI (regW (vWhole v)))) (+ 1)) own

    keep-eq : keepI ≡ + kn
    keep-eq = trans (cong (λ z → keepOf z own) full-nat) (keep-nat (2 ^ WW v ∸ 1) own)

    RestE : Expr
    RestE = Bin And (RegE (vWhole v)) (cnst (regW (vWhole v)) keepI)

    cv-bit : ∀ i → bitAt (mod2 (WW v) (mod2I (bitsI (regW (vWhole v))) keepI)) i ≡ ((bitAt kn i ∧ (i <ᵇ WW v)) ∧ (i <ᵇ WW v))
    cv-bit i =
      trans (cong (λ z → bitAt (mod2 (WW v) z) i) (trans (mod2I-okW (regW (vWhole v)) keepI) (cong (λ z → + mod2 (WW v) z) keep-eq)))
            (trans (mod-bit (WW v) (mod2 (WW v) (+ kn)) i) (cong (_∧ (i <ᵇ WW v)) (mod-bit (WW v) kn i)))

    tw-lt : ∀ i → bitAt Tw i ≡ true → (i <ᵇ WW v) ≡ true
    tw-lt i b = T-≡ (NP.<⇒<ᵇ (bit-lt (WW v) Tw i (mod2-< (WW v) (regs τ (wn v))) b))

    rest-ev : Ev RestE (λ i → bitAt Tw i ∧ bitAt kn i)
    rest-ev = record
      { ev-x  = andW (WW v) Tw (mod2 (WW v) (mod2I (bitsI (regW (vWhole v))) keepI))
      ; ev-e  = refl
      ; ev-lt = mod2-< (WW v) (+ andN Tw (mod2 (WW v) (mod2I (bitsI (regW (vWhole v))) keepI)))
      ; ev-t  = tBin tReg (cnst-t (regW (vWhole v)) keepI)
      ; ev-b  = λ i → trans (mod-bit (WW v) (andN Tw _) i)
                  (trans (cong (_∧ (i <ᵇ WW v)) (trans (andN-bit Tw _ i) (cong (bitAt Tw i ∧_) (cv-bit i))))
                         (bool3 (bitAt Tw i) (bitAt kn i) (i <ᵇ WW v) (tw-lt i))) }

    -- A part held by itself, put in place.
    pv : Reg → ℕ
    pv p = mod2 (bits (regW p)) (regs τ (regName p))

    pv-slice : ∀ {o p} → In (+ o HT., p) (vParts v) → isWhole (heldAt h (regName p)) ≡ False → pv p ≡ slice o (bits (regW p)) Vv
    pv-slice t nw = trans (r-part R iv t nw) (view-read (regs σ) iv t (r-okO R))

    ry-e : ∀ p → E τ (resize (regW (vWhole v)) (RegE p)) ≡ just (mod2 (WW v) (+ pv p))
    ry-e p = Wd.resize-ok (mach F τ) (sfl τ) (regW (vWhole v)) (RegE p) tReg refl

    y-bit : ∀ {o p} → In (+ o HT., p) (vParts v) → isWhole (heldAt h (regName p)) ≡ False → ∀ j
          → bitAt (mod2 (WW v) (+ pv p)) j ≡ ((bitAt Vv (o + j) ∧ (j <ᵇ bits (regW p))) ∧ (j <ᵇ WW v))
    y-bit {o} {p} t nw j =
      trans (mod-bit (WW v) (pv p) j) (cong (_∧ (j <ᵇ WW v)) (trans (cong (λ z → bitAt z j) (pv-slice t nw)) (slice-bit o (bits (regW p)) Vv j)))

    v-lt : ∀ i → bitAt Vv i ≡ true → i < WW v
    v-lt i b = bit-lt (WW v) Vv i (mod2-< (WW v) (regs σ (wn v))) b

    sh-fin-by : ∀ {o p} → In (+ o HT., p) (vParts v) → isWhole (heldAt h (regName p)) ≡ False → ∀ i → (c : Bool) → (i <ᵇ o) ≡ c
              → ((B.if i <ᵇ o then false else bitAt (mod2 (WW v) (+ pv p)) (i ∸ o)) ∧ (i <ᵇ WW v))
                ≡ (bitAt (rangeN o (bits (regW p))) i ∧ bitAt Vv i)
    sh-fin-by {o} {p} t nw i true e =
      trans (cong (λ z → (B.if z then false else bitAt (mod2 (WW v) (+ pv p)) (i ∸ o)) ∧ (i <ᵇ WW v)) e)
            (sym (cong (_∧ bitAt Vv i) (trans (range-bit o (bits (regW p)) i) (cong (λ z → B.if z then false else ((i ∸ o) <ᵇ bits (regW p))) e))))
    sh-fin-by {o} {p} t nw i false e =
      trans (cong (λ z → (B.if z then false else bitAt (mod2 (WW v) (+ pv p)) (i ∸ o)) ∧ (i <ᵇ WW v)) e)
        (trans (cong (_∧ (i <ᵇ WW v)) (y-bit t nw (i ∸ o)))
          (trans (cong (λ z → ((bitAt Vv z ∧ ((i ∸ o) <ᵇ bits (regW p))) ∧ ((i ∸ o) <ᵇ WW v)) ∧ (i <ᵇ WW v)) (NP.m+[n∸m]≡n (ge-of {o} {i} e)))
            (trans (bool4 (bitAt Vv i) ((i ∸ o) <ᵇ bits (regW p)) ((i ∸ o) <ᵇ WW v) (i <ᵇ WW v)
                      (λ b → T-≡ (NP.<⇒<ᵇ (NP.≤-<-trans (NP.m∸n≤m i o) (v-lt i b)))) (λ b → T-≡ (NP.<⇒<ᵇ (v-lt i b))))
                   (sym (cong (_∧ bitAt Vv i) (trans (range-bit o (bits (regW p)) i) (cong (λ z → B.if z then false else ((i ∸ o) <ᵇ bits (regW p))) e)))))))

    o<W : ∀ {o p} → In (+ o HT., p) (vParts v) → o < WW v
    o<W {o} {p} t = NP.<-≤-trans (NP.m<m+n o (bits1 (regW p))) (fits iv t)

    lt256 : ∀ {o p} → In (+ o HT., p) (vParts v) → o < 256
    lt256 t = NP.<-≤-trans (o<W t) (NP.≤-trans (bits≤64 (regW (vWhole v))) (NP.m≤m+n 64 192))

    placed-ev : ∀ o p → In (+ o HT., p) (vParts v) → isWhole (heldAt h (regName p)) ≡ False
              → Ev (placed (vWhole v) (+ o HT., p)) (λ i → bitAt (rangeN o (bits (regW p))) i ∧ bitAt Vv i)
    placed-ev zero p t nw = record
      { ev-x  = mod2 (WW v) (+ pv p)
      ; ev-e  = ry-e p
      ; ev-lt = mod2-< (WW v) (+ pv p)
      ; ev-t  = resize-t (regW (vWhole v)) (RegE p) tReg
      ; ev-b  = λ i → trans (sym (low-and (WW v) _ i (mod2-< (WW v) (+ pv p)))) (sh-fin-by t nw i (i <ᵇ 0) refl) }
    placed-ev (suc o) p t nw = record
      { ev-x  = shlN (WW v) (mod2 (WW v) (+ pv p)) (suc o)
      ; ev-e  = trans (cong (λ m → m >>= λ x → DM.map (shlN (bits (widthOf (resize (regW (vWhole v)) (RegE p)))) x)
                                                       (E τ (cnst W8 (+ suc o)))) (ry-e p))
                      (cong₂ (λ u k → just (shlN (bits u) (mod2 (WW v) (+ pv p)) k))
                             (widthOf-sound (resize-t (regW (vWhole v)) (RegE p) tReg)) (amt (suc o) (lt256 t)))
      ; ev-lt = shl-lt (WW v) (mod2 (WW v) (+ pv p)) (suc o)
      ; ev-t  = tShift (resize-t (regW (vWhole v)) (RegE p) tReg) (cnst-t W8 (+ suc o))
      ; ev-b  = λ i → trans (shl-bit (WW v) _ (suc o) i) (sh-fin-by t nw i (i <ᵇ suc o) refl) }

    placed-nat : ∀ x p → In (x HT., p) (vParts v) → isWhole (heldAt h (regName p)) ≡ False → ∃[ o ] (x ≡ + o)
               → Ev (placed (vWhole v) (x HT., p)) (λ i → bitAt (rangeOfN (x HT., p)) i ∧ bitAt Vv i)
    placed-nat .(+ o) p t nw (o , refl) = placed-ev o p t nw

    own-in : ∀ op → In op own → In op (vParts v) × isWhole (heldAt h (regName (HT.snd op))) ≡ False
    own-in op t = Data.Product.Base.map (λ u → u) not-T (out-filterL _ op (vParts v) t)

    placed-op : ∀ op → In op own → Ev (placed (vWhole v) op) (λ i → bitAt (rangeOfN op) i ∧ bitAt Vv i)
    placed-op (x HT., p) t = placed-nat x p (proj₁ (own-in _ t)) (proj₂ (own-in _ t)) (off-nat sc iv (proj₁ (own-in _ t)))

    placed-list : ∀ r rs → (∀ op → In op (r ∷ rs) → In op own)
                → Ev (orAll (map (placed (vWhole v)) (r ∷ rs))) (λ i → anyR (r ∷ rs) i ∧ bitAt Vv i)
    placed-list r []        m = ev-conv (placed-op r (m r in-here)) (λ i → cong (_∧ bitAt Vv i) (sym (∨-identityʳ _)))
    placed-list r (r2 ∷ rs) m =
      ev-conv (ev-or {es = map (placed (vWhole v)) rs} (placed-op r (m r in-here)) (placed-list r2 rs (λ op t → m op (in-there t))))
              (λ i → sym (∧-distribʳ-∨ (bitAt Vv i) (bitAt (rangeOfN r) i) (anyR (r2 ∷ rs) i)))

    -- Where no part held by itself is, the whole's bits are the machine's.
    tw-part : ∀ i → anyR own i ≡ false → ∀ {o p} → In (+ o HT., p) (vParts v) → o ≤ i → i < o + bits (regW p)
            → (b : Bool) → isWhole (heldAt h (regName p)) ≡ b → bitAt Tw i ≡ bitAt Vv i
    tw-part i a t le lt True  e = bit-part R i iv t (whole-part _ e) le lt
    tw-part i a {o} {p} t le lt False e =
      T≢f (trans (sym (anyR-in own i (in-filterL _ (+ o HT., p) (vParts v) t (cong not e)) le lt)) a)

    tw-by : ∀ i → i < WW v → anyR own i ≡ false → PartOr (vParts v) i → bitAt Tw i ≡ bitAt Vv i
    tw-by i lt a (inPart {o} {p} t le lt2) = tw-part i a t le lt2 (isWhole (heldAt h (regName p))) refl
    tw-by i lt a (outside f)               = r-rest R iv i lt f

    rest-by : ∀ i → anyR own i ≡ false → Dec (i < WW v) → bitAt Tw i ≡ bitAt Vv i
    rest-by i a (yes lt) = tw-by i lt a (partOr (vParts v) i)
    rest-by i a (no n)   =
      trans (bitAt-below (WW v) Tw i (mod2-< (WW v) (regs τ (wn v))) (nlt-F i (WW v) _ refl n))
            (sym (bitAt-below (WW v) Vv i (mod2-< (WW v) (regs σ (wn v))) (nlt-F i (WW v) _ refl n)))

    fin-rest : ∀ i → anyR own i ≡ false → (bitAt Tw i ∧ bitAt kn i) ≡ bitAt Vv i
    fin-rest i a =
      trans (cong (bitAt Tw i ∧_) (trans (keep-bit (2 ^ WW v ∸ 1) own i)
                                         (trans (cong₂ (λ x z → x ∧ B.not z) (ones-bit (WW v) i) a) (∧-identityʳ _))))
            (trans (low-and (WW v) Tw i (mod2-< (WW v) (regs τ (wn v)))) (rest-by i a (i NP.<? WW v)))

    fin-by : ∀ i (b : Bool) → anyR own i ≡ b → ((bitAt Tw i ∧ bitAt kn i) ∨ (b ∧ bitAt Vv i)) ≡ bitAt Vv i
    fin-by i true  a =
      trans (cong (λ k → (bitAt Tw i ∧ k) ∨ bitAt Vv i)
                  (trans (keep-bit (2 ^ WW v ∸ 1) own i) (trans (cong (λ z → bitAt (2 ^ WW v ∸ 1) i ∧ B.not z) a) (∧-zeroʳ _))))
            (cong (_∨ bitAt Vv i) (∧-zeroʳ (bitAt Tw i)))
    fin-by i false a = trans (∨-identityʳ _) (fin-rest i a)

    fin : ∀ i → ((bitAt Tw i ∧ bitAt kn i) ∨ (anyR own i ∧ bitAt Vv i)) ≡ bitAt Vv i
    fin i = fin-by i (anyR own i) refl

    -- No bit left over: every bit of the whole is in a part held by itself.
    kn0 : eqI keepI (+ 0) ≡ True → ∀ i → i < WW v → anyR own i ≡ true
    kn0 e i lt =
      notT (anyR own i)
        (trans (sym (trans (cong (λ z → bitAt z i) (NP.≡ᵇ⇒≡ kn 0 (≡-T (trans (cong (λ z → eqI z (+ 0)) (sym keep-eq)) e)))) (bitAt-0 i)))
               (trans (keep-bit (2 ^ WW v ∸ 1) own i) (cong (_∧ B.not (anyR own i)) (trans (ones-bit (WW v) i) (T-≡ (NP.<⇒<ᵇ lt))))))

    rev-any : ∀ rs → reverse own ≡ rs → ∀ i → anyR rs i ≡ anyR own i
    rev-any rs er i = trans (cong (λ z → anyR z i) (sym er)) (anyR-rev own i)

    rev-in : ∀ rs → reverse own ≡ rs → ∀ op → In op rs → In op own
    rev-in rs er op t = in-revH own (subst (In op) (sym er) t)

    ev-fin : ∀ (c : Bool) → eqI keepI (+ 0) ≡ c → ∀ rs → reverse own ≡ rs
           → Ev (orAll ((if c then [] else RestE ∷ []) ++ map (placed (vWhole v)) rs)) (λ i → bitAt Vv i)
    ev-fin True  e []       er = T≢f (trans (sym (kn0 e 0 (bits1 (regW (vWhole v))))) (sym (rev-any [] er 0)))
    ev-fin True  e (r ∷ rs) er =
      ev-conv (placed-list r rs (rev-in (r ∷ rs) er))
              (λ i → trans (cong (_∧ bitAt Vv i) (rev-any (r ∷ rs) er i)) (and-imp (anyR own i) (bitAt Vv i) (λ b → kn0 e i (v-lt i b))))
    ev-fin False e []       er = ev-conv rest-ev (λ i → fin-rest i (sym (rev-any [] er i)))
    ev-fin False e (r ∷ rs) er =
      ev-conv (ev-or {es = map (placed (vWhole v)) rs} rest-ev (placed-list r rs (rev-in (r ∷ rs) er)))
              (λ i → trans (cong (λ z → (bitAt Tw i ∧ bitAt kn i) ∨ (z ∧ bitAt Vv i)) (rev-any (r ∷ rs) er i)) (fin i))

    joined-pre : Ev (orAll (restOf (vWhole v) keepI ++ map (placed (vWhole v)) (reverse own))) (λ i → bitAt Vv i)
    joined-pre = ev-fin (eqI keepI (+ 0)) refl (reverse own) refl

    -- The merged whole reads, in the variables, as the machine's whole.
    joined-v : E τ (joined (scMachine sc) h v) ≡ just Vv
    joined-v =
      trans (run (V.simplifyT-ok (mach F τ) (sfl τ) (scMachine sc) (CA τ) _ (ev-t joined-pre)) (ev-e joined-pre))
            (cong just (bit-ext _ _ (ev-b joined-pre)))

    joined-t : joined (scMachine sc) h v ∶ regW (vWhole v)
    joined-t = simplifyT-t (mach F τ) (scMachine sc) (CA τ) _ (ev-t joined-pre)
