-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- The decoder and the encoder a pattern gives are inverse, for every
-- pattern; two patterns with a fixed bit apart share no word; and a table
-- decodes what a row encodes to that row, if no row before it has the
-- word. So what is left to an instruction set is its table, and that its
-- rows do not overlap, which is computed.
module Anamorph.Isa.Table.Sound where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _<_; _≤_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Haskell.Prim using (Bool; True; False; if_then_else_; List; []; _∷_)
open import Haskell.Prim.Bool using (not; _&&_)
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.EvalI.Model using (mod2I-ok; divI-pow2)
open import Anamorph.Isa.Op.Parts using (comb-lo; comb-hi)
open import Anamorph.Isa.Table
open import Anamorph.Prim
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2; andN; shiftRℕ)
open import Anamorph.Word.Bits using (bitAt; bit-ext; below-or; below-bit; andN-bit)
open import Anamorph.Word.BitLaws using (andN-comm; andN-assoc; andN-<ˡ; andN-ones; andN-0)
open import Anamorph.Word.Halves using (high-div; low-mod)
open import Anamorph.Word.Laws using (mod2-<)
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n)

-- ---------------------------------------------------------------------------
-- Small things

private
  eqI-refl : ∀ n → eqI (+ n) (+ n) ≡ True
  eqI-refl zero    = refl
  eqI-refl (suc n) = eqI-refl n

  eqI-eq : ∀ m n → eqI (+ m) (+ n) ≡ True → m ≡ n
  eqI-eq m n e = NP.≡ᵇ⇒≡ m n (subst T (sym e) _)

  ifT : ∀ {A : Set} {b} {x y : A} → b ≡ True → (if b then x else y) ≡ x
  ifT refl = refl

  T≢F : ∀ {b} → b ≡ True → b ≡ False → ⊥
  T≢F refl ()

  -- a word is its low n bits and the rest
  split : ∀ n x → x ≡ mod2 n (+ x) + 2 ^ n * shiftRℕ x n
  split n x = trans (m≡m%n+[m/n]*n x (2 ^ n) ⦃ NP.m^n≢0 2 n ⦄) (cong (λ z → mod2 n (+ x) + z) (NP.*-comm (shiftRℕ x n) (2 ^ n)))

  join-ℤ : ∀ v n w → addI (+ v) (mulI (pow2 (+ n)) (+ w)) ≡ + (v + 2 ^ n * w)
  join-ℤ v n w = cong (λ z → + v ℤ.+ z) (sym (ℤP.pos-* (2 ^ n) w))

  shift-ℤ : ∀ n w → mulI (pow2 (+ n)) (+ w) ≡ + (2 ^ n * w)
  shift-ℤ n w = sym (ℤP.pos-* (2 ^ n) w)

  low : ∀ n x → modI (+ x) (pow2 (+ n)) ≡ + mod2 n (+ x)
  low n x = mod2I-ok n (+ x)

  high : ∀ n x → divI (+ x) (pow2 (+ n)) ≡ + shiftRℕ x n
  high n x = trans (divI-pow2 (+ x) n) refl

-- ---------------------------------------------------------------------------
-- Patterns whose fixed numbers fit, and values that do

data Good : Pattern → Set where
  end  : Good []
  fix  : ∀ n v {ps} → v < 2 ^ n → Good ps → Good (Fix (+ n) (+ v) ∷ ps)
  free : ∀ n {ps} → Good ps → Good (Free (+ n) ∷ ps)

data Fits : Pattern → List ℤ → Set where
  end  : Fits [] []
  fix  : ∀ {n v ps vs} → Fits ps vs → Fits (Fix n v ∷ ps) vs
  free : ∀ {n ps vs} v → v < 2 ^ n → Fits ps vs → Fits (Free (+ n) ∷ ps) (+ v ∷ vs)

-- | The word a row's values make, a natural number.
word : ∀ {p vs} → Good p → Fits p vs → ℕ
word end           end            = 0
word (fix n v _ g)  (fix f)        = v + 2 ^ n * word g f
word (free n g)     (free v _ f)   = v + 2 ^ n * word g f

fill-word : ∀ {p vs} (g : Good p) (f : Fits p vs) → fill p vs ≡ + word g f
fill-word end            end          = refl
fill-word (fix n v _ g)   (fix f)      = trans (cong (λ z → addI (+ v) (mulI (pow2 (+ n)) z)) (fill-word g f)) (join-ℤ v n (word g f))
fill-word (free n g)      (free v _ f) = trans (cong (λ z → addI (+ v) (mulI (pow2 (+ n)) z)) (fill-word g f)) (join-ℤ v n (word g f))

-- ---------------------------------------------------------------------------
-- Encoded, then decoded

match-word : ∀ {p vs} (g : Good p) (f : Fits p vs) → match p (+ word g f) ≡ Just vs
match-word end end = refl
match-word (fix n v {ps} l g) (fix {vs = vs} f) =
  trans (cong₂ (λ a b → if eqI a (+ v) then match ps b else Nothing)
           (trans (low n x) (cong +_ (low-mod n v w l)))
           (trans (high n x) (cong +_ (high-div n v w l))))
    (trans (ifT (eqI-refl v)) (match-word g f))
  where w = word g f
        x = v + 2 ^ n * w
match-word (free n {ps} g) (free {vs = vs} v l f) =
  trans (cong₂ (λ a b → consM a (match ps b))
           (trans (low n x) (cong +_ (low-mod n v w l)))
           (trans (high n x) (cong +_ (high-div n v w l))))
    (cong (consM (+ v)) (match-word g f))
  where w = word g f
        x = v + 2 ^ n * w

-- | The decoder undoes the encoder.
match-fill : ∀ {p vs} → Good p → Fits p vs → match p (fill p vs) ≡ Just vs
match-fill {p} g f = trans (cong (match p) (fill-word g f)) (match-word g f)

-- ---------------------------------------------------------------------------
-- Decoded, then encoded

record Came {p : Pattern} (g : Good p) (x : ℕ) (vs : List ℤ) : Set where
  constructor came
  field
    fits : Fits p vs
    same : word g fits ≡ x
open Came public

match-came : ∀ {p vs} (g : Good p) x → match p (+ x) ≡ Just vs → Came g x vs
match-came end x h = by x h
  where by : ∀ x {vs} → (if eqI (+ x) (+ 0) then Just [] else Nothing) ≡ Just vs → Came end x vs
        by zero    refl = came end refl
        by (suc x) ()
match-came (fix n v {ps} l g) x h = by (eqI (modI (+ x) (pow2 (+ n))) (+ v)) refl h
  where
  by : ∀ b {vs} → eqI (modI (+ x) (pow2 (+ n))) (+ v) ≡ b → (if b then match ps (divI (+ x) (pow2 (+ n))) else Nothing) ≡ Just vs → Came (fix n v l g) x vs
  by True  e h = at (match-came g (shiftRℕ x n) (trans (cong (match ps) (sym (high n x))) h))
    where at : ∀ {vs} → Came g (shiftRℕ x n) vs → Came (fix n v l g) x vs
          at (came f s) = came (fix f) (trans (cong₂ (λ a b → a + 2 ^ n * b) (sym (eqI-eq (mod2 n (+ x)) v (trans (cong (λ z → eqI z (+ v)) (sym (low n x))) e))) s) (sym (split n x)))
  by False e ()
match-came (free n {ps} g) x h =
  by (match ps (divI (+ x) (pow2 (+ n)))) refl (trans (cong (λ a → consM a (match ps (divI (+ x) (pow2 (+ n))))) (sym (low n x))) h)
  where
  by : ∀ m {vs} → match ps (divI (+ x) (pow2 (+ n))) ≡ m → consM (+ mod2 n (+ x)) m ≡ Just vs → Came (free n g) x vs
  by (Just us) e refl = at (match-came g (shiftRℕ x n) (trans (cong (match ps) (sym (high n x))) e))
    where at : Came g (shiftRℕ x n) us → Came (free n g) x (+ mod2 n (+ x) ∷ us)
          at (came f s) = came (free (mod2 n (+ x)) (mod2-< n (+ x)) f) (trans (cong (λ b → mod2 n (+ x) + 2 ^ n * b) s) (sym (split n x)))
  by Nothing   e ()

-- | The encoder undoes the decoder.
fill-match : ∀ {p vs} → Good p → ∀ x → match p (+ x) ≡ Just vs → fill p vs ≡ + x
fill-match g x h = trans (fill-word g (fits c)) (cong +_ (same c))
  where c = match-came g x h

-- ---------------------------------------------------------------------------
-- Two patterns apart

maskN bitsN : ∀ {p} → Good p → ℕ
maskN end           = 0
maskN (fix n v _ g) = (2 ^ n ∸ 1) + 2 ^ n * maskN g
maskN (free n g)    = 2 ^ n * maskN g
bitsN end           = 0
bitsN (fix n v _ g) = v + 2 ^ n * bitsN g
bitsN (free n g)    = 2 ^ n * bitsN g

mask-ℤ : ∀ {p} (g : Good p) → maskOf p ≡ + maskN g
mask-ℤ end           = refl
mask-ℤ (fix n v _ g) = trans (cong₂ (λ a b → addI a (mulI (pow2 (+ n)) b)) (trans (ℤP.m-n≡m⊖n (2 ^ n) 1) (ℤP.⊖-≥ (NP.m^n>0 2 n))) (mask-ℤ g)) (join-ℤ (2 ^ n ∸ 1) n (maskN g))
mask-ℤ (free n g)    = trans (cong (mulI (pow2 (+ n))) (mask-ℤ g)) (shift-ℤ n (maskN g))

bits-ℤ : ∀ {p} (g : Good p) → bitsOfP p ≡ + bitsN g
bits-ℤ end           = refl
bits-ℤ (fix n v _ g) = trans (cong (λ b → addI (+ v) (mulI (pow2 (+ n)) b)) (bits-ℤ g)) (join-ℤ v n (bitsN g))
bits-ℤ (free n g)    = trans (cong (mulI (pow2 (+ n))) (bits-ℤ g)) (shift-ℤ n (bitsN g))

-- & of two joined: of the parts
and-join : ∀ n r q a b → r < 2 ^ n → a < 2 ^ n → andN (r + 2 ^ n * q) (a + 2 ^ n * b) ≡ andN r a + 2 ^ n * andN q b
and-join n r q a b lr la = bit-ext _ _ λ i → trans (andN-bit (r + 2 ^ n * q) (a + 2 ^ n * b) i) (by i (below-or n i))
  where
  open import Data.Bool.Base using (_∧_)
  lra = andN-<ˡ n r a lr
  by : ∀ i → (i <ᵇ n) ≡ true ⊎ ∃ (λ j → i ≡ n + j) → (bitAt (r + 2 ^ n * q) i ∧ bitAt (a + 2 ^ n * b) i) ≡ bitAt (andN r a + 2 ^ n * andN q b) i
  by i (inj₁ e) = trans (cong₂ _∧_ (comb-lo n r q i lr e) (comb-lo n a b i la e)) (trans (sym (andN-bit r a i)) (sym (comb-lo n (andN r a) (andN q b) i lra e)))
  by .(n + j) (inj₂ (j , refl)) = trans (cong₂ _∧_ (comb-hi n r q j lr) (comb-hi n a b j la)) (trans (sym (andN-bit q b j)) (sym (comb-hi n (andN r a) (andN q b) j lra)))

private
  ones< : ∀ n → 2 ^ n ∸ 1 < 2 ^ n
  ones< n = NP.≤-reflexive (trans (NP.+-comm 1 (2 ^ n ∸ 1)) (NP.m∸n+n≡m (NP.m^n>0 2 n)))

-- | A word of the pattern, under its mask: its fixed bits.
word-mask : ∀ {p vs} (g : Good p) (f : Fits p vs) → andN (word g f) (maskN g) ≡ bitsN g
word-mask end            end          = refl
word-mask (fix n v l g)   (fix f)      = trans (and-join n v (word g f) (2 ^ n ∸ 1) (maskN g) l (ones< n)) (cong₂ (λ a b → a + 2 ^ n * b) (andN-ones n v l) (word-mask g f))
word-mask (free n g)      (free v l f) = trans (and-join n v (word g f) 0 (maskN g) l (NP.m^n>0 2 n)) (cong₂ (λ a b → a + 2 ^ n * b) (andN-0 v) (word-mask g f))

-- | No word is of both.
clash-apart : ∀ {p q vs} (g : Good p) (h : Good q) x → clash p q ≡ True → match p (+ x) ≡ Just vs → match q (+ x) ≡ Nothing
clash-apart {p} {q} g h x c m = by (match q (+ x)) refl
  where
  cp = match-came g x m
  ofP : andN x (maskN g) ≡ bitsN g
  ofP = trans (cong (λ z → andN z (maskN g)) (sym (same cp))) (word-mask g (fits cp))
  by : ∀ r → match q (+ x) ≡ r → r ≡ Nothing
  by Nothing   e = refl
  by (Just us) e = ⊥-elim (T≢F alike (notT c))
    where
    cq = match-came h x e
    ofQ : andN x (maskN h) ≡ bitsN h
    ofQ = trans (cong (λ z → andN z (maskN h)) (sym (same cq))) (word-mask h (fits cq))
    notT : ∀ {b} → not b ≡ True → b ≡ False
    notT {False} _ = refl
    eqN : andN (maskN g) (bitsN h) ≡ andN (maskN h) (bitsN g)
    eqN = trans (cong (andN (maskN g)) (sym ofQ)) (trans (sym (andN-assoc (maskN g) x (maskN h)))
            (trans (cong (λ z → andN z (maskN h)) (trans (andN-comm (maskN g) x) ofP)) (andN-comm (bitsN g) (maskN h))))
    alike : eqI (andI (maskOf p) (bitsOfP q)) (andI (maskOf q) (bitsOfP p)) ≡ True
    alike = trans (cong₂ eqI (cong₂ andI (mask-ℤ g) (bits-ℤ h)) (cong₂ andI (mask-ℤ h) (bits-ℤ g)))
              (trans (cong (λ z → eqI (+ z) (+ andN (maskN h) (bitsN g))) eqN) (eqI-refl (andN (maskN h) (bitsN g))))

-- ---------------------------------------------------------------------------
-- A table

module _ {A : Set} where
  -- | A row at its place, and that no row before it has a word.
  data At (r : Row A) (x : ℤ) : List (Row A) → Set where
    here  : ∀ {rs} → At r x (r ∷ rs)
    later : ∀ {s rs} → rowFor s x ≡ Nothing → At r x rs → At r x (s ∷ rs)

  decode-at : ∀ {p ok o x vs rs} → At (MkRow p ok o) x rs → match p x ≡ Just vs → ok vs ≡ True → decodeBy rs x ≡ Just (o HT., vs)
  decode-at {p} {ok} {o} {x} {vs} (here {rs}) m k = trans (cong (λ z → orRow (named ok o z) (decodeBy rs x)) m) (cong (λ z → orRow z (decodeBy rs x)) (ifT k))
  decode-at {x = x} (later {s} {rs} n a) m k = trans (cong (λ z → orRow z (decodeBy rs x)) n) (decode-at a m k)

  -- | What a row encodes is decoded to it.
  decode-fill : ∀ {p ok o vs rs} → Good p → Fits p vs → ok vs ≡ True → At (MkRow p ok o) (fill p vs) rs
              → decodeBy rs (fill p vs) ≡ Just (o HT., vs)
  decode-fill g f k a = decode-at a (match-fill g f) k

  -- | A row that clashes with the one a word is of does not have it.
  clash-row : ∀ {p q : Pattern} {ok : List ℤ → Bool} {o : A} {vs} → Good p → Good q → clash p q ≡ True → Fits p vs → rowFor (MkRow q ok o) (fill p vs) ≡ Nothing
  clash-row {p} {q} {ok} {o} {vs} g h c f = cong (named ok o)
    (trans (cong (match q) (fill-word g f)) (clash-apart {p} {q} {vs} g h (word g f) c (match-word g f)))

  -- | What is decoded is some row's, and that row encodes it.
  record Of (rs : List (Row A)) (x : ℕ) (o : A) (vs : List ℤ) : Set where
    constructor of
    field
      pat   : Pattern
      cond  : List ℤ → Bool
      place : At (MkRow pat cond o) (+ x) rs
      reads : match pat (+ x) ≡ Just vs
      holds : cond vs ≡ True

  decode-of : ∀ rs x {o vs} → decodeBy rs (+ x) ≡ Just (o HT., vs) → Of rs x o vs
  decode-of (MkRow p ok o′ ∷ rs) x h = by (match p (+ x)) refl h
    where
    next-row : ∀ {o vs} → rowFor (MkRow p ok o′) (+ x) ≡ Nothing → Of rs x o vs → Of (MkRow p ok o′ ∷ rs) x o vs
    next-row n (of q c a r k) = of q c (later n a) r k
    by : ∀ m {o vs} → match p (+ x) ≡ m → orRow (named ok o′ m) (decodeBy rs (+ x)) ≡ Just (o HT., vs) → Of (MkRow p ok o′ ∷ rs) x o vs
    by Nothing   e h = next-row (cong (named ok o′) e) (decode-of rs x h)
    by (Just us) e h = at (ok us) refl h
      where
      at : ∀ b {o vs} → ok us ≡ b → orRow (if b then Just (o′ HT., us) else Nothing) (decodeBy rs (+ x)) ≡ Just (o HT., vs) → Of (MkRow p ok o′ ∷ rs) x o vs
      at True  k refl = of p ok here e k
      at False k h    = next-row (trans (cong (named ok o′) e) (cong (λ b → if b then Just (o′ HT., us) else Nothing) k)) (decode-of rs x h)

-- ---------------------------------------------------------------------------
-- A whole table, by a computation: every pattern's fixed numbers fit, and no
-- word is of two rows. Then each row's words are decoded as that row's,
-- whatever the order, and what is decoded is a row's.

goodP : Pattern → Bool
goodP []                         = True
goodP (Fix (+ n) (+ v) ∷ ps)     = (v ℕ.<ᵇ 2 ^ n) && goodP ps
goodP (Free (+ n) ∷ ps)          = goodP ps
goodP _                          = False

private
  andˡ : ∀ {a b} → (a && b) ≡ True → a ≡ True
  andˡ {True} h = refl

  andʳ : ∀ {a b} → (a && b) ≡ True → b ≡ True
  andʳ {True} h = h

good-of : ∀ p → goodP p ≡ True → Good p
good-of []                            h = end
good-of (Fix (+ n) (+ v) ∷ ps)        h = fix n v (NP.<ᵇ⇒< v (2 ^ n) (subst T (sym (andˡ {v ℕ.<ᵇ 2 ^ n} h)) _)) (good-of ps (andʳ {v ℕ.<ᵇ 2 ^ n} h))
good-of (Fix (+ n) ℤ.-[1+ v ] ∷ ps)   ()
good-of (Fix ℤ.-[1+ n ] v ∷ ps)       ()
good-of (Free (+ n) ∷ ps)             h = free n (good-of ps h)
good-of (Free ℤ.-[1+ n ] ∷ ps)        ()

module _ {A : Set} where
  clashAll : Pattern → List (Row A) → Bool
  clashAll q []                 = True
  clashAll q (MkRow p _ _ ∷ rs) = clash p q && clashAll q rs

  tableOk : List (Row A) → Bool
  tableOk []                 = True
  tableOk (MkRow p _ _ ∷ rs) = goodP p && (clashAll p rs && tableOk rs)

  row-good : ∀ rs {p ok o} → tableOk rs ≡ True → In (MkRow p ok o) rs → Good p
  row-good (MkRow p _ _ ∷ rs) h in-here      = good-of p (andˡ {goodP p} h)
  row-good (MkRow p _ _ ∷ rs) h (in-there i) = row-good rs (andʳ {clashAll p rs} (andʳ {goodP p} h)) i

  private
    clash-in : ∀ q rs {p ok} {o : A} → clashAll q rs ≡ True → In (MkRow p ok o) rs → clash p q ≡ True
    clash-in q (MkRow p _ _ ∷ rs) h in-here      = andˡ {clash p q} h
    clash-in q (MkRow p _ _ ∷ rs) h (in-there i) = clash-in q rs (andʳ {clash p q} h) i

    at-row : ∀ rs {p ok o vs} → tableOk rs ≡ True → In (MkRow p ok o) rs → Fits p vs → At (MkRow p ok o) (fill p vs) rs
    at-row (MkRow q k u ∷ rs) h in-here f = here {rs = rs}
    at-row (MkRow q k u ∷ rs) {p} {ok} {o} {vs} h (in-there i) f =
      later {s = MkRow q k u} {rs = rs}
        (clash-row {A} {p = p} {q} {k} {u} {vs} (row-good rs (andʳ {clashAll q rs} (andʳ {goodP q} h)) i) (good-of q (andˡ {goodP q} h))
          (clash-in q rs (andˡ {clashAll q rs} (andʳ {goodP q} h)) i) f)
        (at-row rs (andʳ {clashAll q rs} (andʳ {goodP q} h)) i f)

    at-in : ∀ {r : Row A} {x rs} → At r x rs → In r rs
    at-in here        = in-here
    at-in (later _ a) = in-there (at-in a)

  -- | Every row's every word is decoded as it.
  decode-row : ∀ rs {p ok o vs} → tableOk rs ≡ True → In (MkRow p ok o) rs → Fits p vs → ok vs ≡ True
             → decodeBy rs (fill p vs) ≡ Just (o HT., vs)
  decode-row rs {p} {ok} {o} {vs} h i f k = decode-fill {A} {p} {ok} {o} {vs} {rs} (row-good rs h i) f k (at-row rs h i f)

  -- | What is decoded: some row's, with values that fit its fields, and its
  -- encoder gives the word back.
  record From (rs : List (Row A)) (x : ℕ) (o : A) (vs : List ℤ) : Set where
    constructor from
    field
      {pat}  : Pattern
      {cond} : List ℤ → Bool
      row    : In (MkRow pat cond o) rs
      fields : Fits pat vs
      back   : fill pat vs ≡ + x

  decode-from : ∀ rs x {o vs} → tableOk rs ≡ True → decodeBy rs (+ x) ≡ Just (o HT., vs) → From rs x o vs
  decode-from rs x {o} {vs} h e = by (decode-of rs x e)
    where by : Of rs x o vs → From rs x o vs
          by (of p c a r _) = from (at-in a) (fits (match-came g x r)) (fill-match g x r)
            where g = row-good rs h (at-in a)
