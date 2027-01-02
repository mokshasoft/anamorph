-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- Shifts' last bits, rotations, fields, extensions and saturation: each
-- builder of Anamorph.Isa.Build.Bits has the value Anamorph.Isa.Op gives
-- it, where its operands have theirs, in every machine.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.Isa.Build.Parts (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base as B using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _+_; _*_; _^_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (kOf)
open import Anamorph.Isa.Build.Bits
open import Anamorph.Isa.Build.Has M
import Anamorph.Isa.Op as Op
open import Anamorph.Isa.Op.Bits using (shrOut-shr; shlOut-shr)
open import Anamorph.Isa.Op.Insert using (fieldMask; insert-or)
open import Anamorph.Isa.Op.Parts using (rot-or; mask-low; field-mask; bias; join-or)
open import Anamorph.Isa.Op.Sar using (sarOut-sar)
open import Anamorph.Isa.Op.Wide using (signed-fit; In±)
import Anamorph.Word as Word
open Word using (mod2; signed; sext; odd; shr; sar)
open import Anamorph.Word.Insert using (insert)
open import Anamorph.Word.Laws using (mod2-<; mod2-id; mod2-signed)
open import Anamorph.Word.Slice using (slice)

private
  n<2^ : ∀ n → n < 2 ^ n
  n<2^ zero    = s≤s z≤n
  n<2^ (suc n) = NP.<-≤-trans (s≤s (n<2^ n)) (NP.≤-trans (NP.+-monoˡ-≤ (2 ^ n) (NP.m^n>0 2 n)) (NP.≤-reflexive (cong (λ z → 2 ^ n + z) (sym (NP.+-identityʳ (2 ^ n))))))

  -- a count, or a place, up to the width is a word
  place : ∀ w {k} → k ≤ bits w → mod2 (bits w) (+ k) ≡ k
  place w le = mod2-id (bits w) (NP.≤-<-trans le (n<2^ (bits w)))

  -- 2^n - 1
  ones : ∀ n → + (2 ^ n) ℤ.- + 1 ≡ + (2 ^ n ∸ 1)
  ones n = trans (ℤP.m-n≡m⊖n (2 ^ n) 1) (ℤP.⊖-≥ (NP.m^n>0 2 n))

  ones-word : ∀ w {n} → n ≤ bits w → mod2 (bits w) (+ (2 ^ n) ℤ.- + 1) ≡ 2 ^ n ∸ 1
  ones-word w {n} le = trans (cong (mod2 (bits w)) (ones n))
    (mod2-id (bits w) (NP.<-≤-trans (NP.≤-reflexive (trans (NP.+-comm 1 (2 ^ n ∸ 1)) (NP.m∸n+n≡m (NP.m^n>0 2 n)))) (NP.^-monoʳ-≤ 2 le)))

  low1 : ∀ n → mod2 1 (+ n) ≡ bool (odd n)
  low1 n = by (mod2 1 (+ n)) (Data.Nat.DivMod.m%n<n n 2)
    where import Data.Nat.DivMod
          by : ∀ r → r < 2 → r ≡ bool (r ℕ.≡ᵇ 1)
          by zero          _ = refl
          by (suc zero)    _ = refl
          by (suc (suc r)) (s≤s (s≤s ()))

-- ---------------------------------------------------------------------------
-- The last bit shifted out

module _ {a c : Expr} {w u : W} {x k : ℕ} (l : W1 <W w) (ha : Has a w x) (hc : Has c u k) where
  bitB-ok : Has (bitB a c) W1 (bool (odd (shr (bits w) x k)))
  bitB-ok = to (low1 (shr (bits w) x k)) (h-trunc l (h-sh ha hc))

  asBit-ok : Has (asBit a c) W1 (bool (odd (mod2 1 (+ sar (bits w) x k))))
  asBit-ok = to (trans (low1 (sar (bits w) x k)) (cong bool (sym (odd2 (sar (bits w) x k))))) (h-trunc l (h-sh ha hc))
    where import Data.Nat.DivMod
          odd2 : ∀ n → odd (mod2 1 (+ n)) ≡ odd n
          odd2 n = cong (ℕ._≡ᵇ 1) (Data.Nat.DivMod.m%n%n≡m%n n 2)

  -- | To the right by n: bit n - 1. To the left by n, up to the width: bit
  -- w - n.
  shrOut-ok : ∀ n → k ≡ n ∸ 1 → Has (bitB a c) W1 (bool (Op.shrOut x n))
  shrOut-ok n refl = to (cong bool (sym (shrOut-shr (bits w) x n (below ha)))) bitB-ok

  shlOut-ok : ∀ n → n ≤ bits w → k ≡ bits w ∸ n → Has (bitB a c) W1 (bool (Op.shlOut (bits w) x n))
  shlOut-ok n le refl = to (cong bool (sym (shlOut-shr (bits w) x n (below ha) le))) bitB-ok

  sarOut-ok : ∀ n → k ≡ n ∸ 1 → Has (asBit a c) W1 (bool (Op.sarOut (bits w) x n))
  sarOut-ok n refl = to (cong bool (sym (at (bits w) (bits>0 w) (below ha)))) asBit-ok
    where at : ∀ m → 0 < m → x < 2 ^ m → Op.sarOut m x n ≡ odd (mod2 1 (+ sar m x (n ∸ 1)))
          at (suc v) _ lx = sarOut-sar v x n lx

-- ---------------------------------------------------------------------------
-- Rotations

-- | To the right by n, below the width.
rotB-ok : ∀ {a c d w u t x n} → n < bits w → Has a w x → Has c u n → Has d t (bits w ∸ n)
        → Has (rotB a c d) w (Op.rotr (bits w) x n)
rotB-ok {w = w} {x = x} {n} lt ha hc hd = h-bin (h-sh ha hc) (h-sh ha hd) (cong just (at (bits w) lt (below ha)))
  where at : ∀ m → n < m → x < 2 ^ m → Word.or m (shr m x n) (Word.shl m x (m ∸ n)) ≡ Op.rotr m x n
        at m lt lx = subst (λ z → Word.or z (shr z x n) (Word.shl z x (m ∸ n)) ≡ Op.rotr z x n) e
                       (rot-or n (m ∸ n) x (NP.m<n⇒0<n∸m lt) (subst (λ z → x < 2 ^ z) (sym e) lx))
          where e : n + (m ∸ n) ≡ m
                e = NP.m+[n∸m]≡n (NP.<⇒≤ lt)

-- ---------------------------------------------------------------------------
-- The low bits, a field

module _ {a : Expr} {w : W} {x : ℕ} (ha : Has a w x) where
  lowB-ok : ∀ n → n ≤ bits w → Has (lowB (+ n) a) w (mod2 n (+ x))
  lowB-ok n le = h-bin ha (to (ones-word w le) (h-kOf (+ (2 ^ n) ℤ.- + 1) ha)) (cong just (mask-low (bits w) n x le))

  -- | The low n bits as a signed number.
  signB-ok : ∀ v → suc v ≤ bits w → Has (signB (+ suc v) a) w (Op.signBits (bits w) (suc v) x)
  signB-ok v le =
    h-bin (h-bin {o = Xor} (lowB-ok (suc v) le) half refl) half
      (cong just (bias (bits w) v (mod2 (suc v) (+ x)) le (mod2-< (suc v) (+ x))))
    where
    half : Has (kOf a (+ (2 ^ v))) w (2 ^ v)
    half = to (mod2-id (bits w) (NP.<-≤-trans (NP.^-monoʳ-< 2 (s≤s (s≤s z≤n)) (NP.n<1+n v)) (NP.^-monoʳ-≤ 2 le))) (h-kOf (+ (2 ^ v)) ha)

  signW-ok : ∀ {v} → v <W w → Has (signW v a) w (Op.signBits (bits w) (bits v) x)
  signW-ok {v} l = subst (λ u → Has (SExt u (Trunc v a)) w (Op.signBits (bits w) (bits v) x)) (sym (widthOf-sound (typed ha))) (h-sext l (h-trunc l ha))

fieldB-ok : ∀ {a w x} → Has a w x → ∀ o n → o < bits w → n ≤ bits w → Has (fieldB (+ o) (+ n) a) w (slice o n x)
fieldB-ok {w = w} {x} ha o n lo le =
  h-bin hs (to (ones-word w le) (h-kOf (+ (2 ^ n) ℤ.- + 1) hs)) (cong just (field-mask (bits w) o n x lo le))
  where hs = h-sh {o = Shr} ha (to (place w (NP.<⇒≤ lo)) (h-kOf (+ o) ha))

-- | A field written.
insertB-ok : ∀ {v x w a b} → Has v w a → Has x w b → ∀ o n → o + n ≤ bits w
           → Has (insertB (+ o) (+ n) v x) w (insert o n a b)
insertB-ok {w = w} {a} {b} hv hx o n le =
  h-bin (h-bin {o = And} hx (to mask (h-kOf (ℤ.- ((+ (2 ^ n) ℤ.- + 1) ℤ.* + (2 ^ o)) ℤ.- + 1) hx)) refl)
        (h-sh {o = Shl} (lowB-ok hv n (NP.≤-trans (NP.m≤n+m n o) le)) (to (place w (NP.≤-trans (NP.m≤m+n o n) le)) (h-kOf (+ o) hv)))
        (cong just (insert-or (bits w) o n a b le (below hx)))
  where
  mask : mod2 (bits w) (ℤ.- ((+ (2 ^ n) ℤ.- + 1) ℤ.* + (2 ^ o)) ℤ.- + 1) ≡ Word.inv (bits w) (fieldMask o n)
  mask = cong (λ z → mod2 (bits w) (ℤ.- z ℤ.- + 1)) (trans (cong (ℤ._* + (2 ^ o)) (ones n)) (sym (ℤP.pos-* (2 ^ n ∸ 1) (2 ^ o))))

-- | Two words joined.
joinB-ok : ∀ {hi lo u v w a b} → u <W w → v <W w → bits u + bits v ≤ bits w → Has hi u a → Has lo v b
         → Has (joinB w (+ bits v) hi lo) w (Op.join (bits v) a b)
joinB-ok {u = u} {v} {w} {a} {b} lu lv le hh hl =
  h-bin (h-sh {o = Shl} (h-zext lu hh) (to (place w v≤) (h-cnst w (+ bits v)))) (h-zext lv hl)
    (cong just (join-or (bits w) (bits v) a b (below hl) (NP.<-≤-trans (below hh) (NP.^-monoʳ-≤ 2 room)) v≤))
  where
  v≤ : bits v ≤ bits w
  v≤ = NP.≤-trans (NP.m≤n+m (bits v) (bits u)) le
  room : bits u ≤ bits w ∸ bits v
  room = subst (_≤ bits w ∸ bits v) (NP.m+n∸n≡m (bits u) (bits v)) (NP.∸-monoˡ-≤ (bits v) le)

-- ---------------------------------------------------------------------------
-- The nearest number in a range of signed words

clampB-ok : ∀ {a w x} lo hi → In± (2 ^ (bits w ∸ 1)) lo → In± (2 ^ (bits w ∸ 1)) hi → Has a w x
          → Has (clampB lo hi a) w (mod2 (bits w) (Op.clampZ lo hi (signed (bits w) x)))
clampB-ok {w = w} {x} lo hi il ih ha =
  to (by (signed n x ℤ.<ᵇ lo) (hi ℤ.<ᵇ signed n x))
    (h-sel (to (cong (λ z → bool (signed n x ℤ.<ᵇ z)) (fit lo il)) (h-rel ha (h-kOf lo ha) refl)) (h-kOf lo ha)
      (h-sel (to (cong (λ z → bool (z ℤ.<ᵇ signed n x)) (fit hi ih)) (h-rel ha (h-kOf hi ha) refl)) (h-kOf hi ha) ha))
  where
  n = bits w
  fit′ : ∀ m z → 0 < m → In± (2 ^ (m ∸ 1)) z → signed m (mod2 m z) ≡ z
  fit′ (suc v) z _ i = signed-fit v z i
  fit : ∀ z → In± (2 ^ (n ∸ 1)) z → signed n (mod2 n z) ≡ z
  fit z i = fit′ n z (bits>0 w) i
  own : x ≡ mod2 n (signed n x)
  own = sym (trans (mod2-signed {n} {n} NP.≤-refl x) (mod2-id n (below ha)))
  by : ∀ p q → (B.if p then mod2 n lo else (B.if q then mod2 n hi else x)) ≡ mod2 n (B.if p then lo else (B.if q then hi else signed n x))
  by true  q     = refl
  by false true  = refl
  by false false = own
