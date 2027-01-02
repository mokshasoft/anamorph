-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a, a statement's effect on the relation:
-- a store outside every region, the same on both
-- sides; a store inside a region, on the input's bytes and as the
-- region's variable set to `merged` in the output; a register the code
-- names, set alike. What the register file must give of the regions'
-- variables (their names in no other's overlaps, each fitting) are
-- parameters, as the regions' being apart, each its own name.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Store (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; elem; filter; if_then_else_; List; []; _∷_; String; _==_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim using (magic)
open import Agda.Builtin.String using (primStringToList)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (T)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (upTo; applyUpTo; foldr)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; _∸_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (mod2) renaming (shl to shlN; or to orW; and to andW)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Bits using (bitAt; bit-ext)
open import Anamorph.Word.Insert using (insert; ins-mid; ins-hi; ltb-t; if-T; if-F)
open import Anamorph.Prim using (eqI; subI; pow2)
open import Anamorph.Prim.Names.Laws using (eqS; neqS)
open import Anamorph.Prim.Names.Member using (_∉N_; In; in-here; in-there)
open import Anamorph.Flow.Target using (lcOverlaps; LiveCfg)
open import Anamorph.Flow.Sep using (keepOf)
open import Anamorph.Flow.Sep.Join using (keepN; keep-nat; sub1)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; mach; Floats; RegFile; Name; storeAt; putByte)
open import Anamorph.Flow.Sem.Laws using (putByte-cong)
open import Anamorph.Flow.Frame.Sp using (SpCfg; sp0Name)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN; sumB; sumB-lt; stF; st-off; st-ok; eqb-f)
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; regB<; sumB-cong; stIn; store-in; store-apart; above; lim-in)
open import Anamorph.Flow.Frame.Slots.Merge cp using (maskN; mask-lt; merge-val)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module Rel; accIdx; idx-nB)

-- ---------------------------------------------------------------------------
-- Stores, byte by byte

puts-at : ∀ x v (μ₁ μ₂ : ℕ → ℤ) is y → μ₁ y ≡ μ₂ y → foldr (putByte cp x v) μ₁ is y ≡ foldr (putByte cp x v) μ₂ is y
puts-at x v μ₁ μ₂ []       y h = h
puts-at x v μ₁ μ₂ (i ∷ is) y h = putByte-cong cp x v i (foldr (putByte cp x v) μ₁ is) (foldr (putByte cp x v) μ₂ is) y (puts-at x v μ₁ μ₂ is y h)

puts-miss : ∀ x v (μ : ℕ → ℤ) is y → (∀ i → In i is → y ≡ mod2 64 (+ x ℤ.+ + i) → ⊥) → foldr (putByte cp x v) μ is y ≡ μ y
puts-miss x v μ []       y h = refl
puts-miss x v μ (i ∷ is) y h =
  trans (if-F (eqb-f y (mod2 64 (+ x ℤ.+ + i)) (h i in-here))) (puts-miss x v μ is y (λ j t → h j (in-there t)))

-- After a store the memory still holds bytes.
store-hb : ∀ w x v μ → (∀ a → μ a ≡ + byteN μ a) → ∀ a → storeAt cp w x v μ a ≡ + byteN (storeAt cp w x v μ) a
store-hb w x v μ h a = st-ok x v μ (upTo (ℕ._⊔_ 1 (w ℕ./ ℕ.suc cp))) a (h a)

-- A store of a width of bytes: Region's.
sa-in : ∀ w x v μ → 0 < nB w → storeAt cp (bits w) x v μ ≡ stIn μ x (nB w) v
sa-in w x v μ pos = cong (λ k → foldr (putByte cp x v) μ (upTo k)) (idx-nB w pos)

-- An address in a region is in it.
in-out′ : ∀ A n j → j < n → (A + j < A) ⊎ (A + n ≤ A + j) → ⊥
in-out′ A n j j< (inj₁ lt) = NP.n≮n A (NP.≤-<-trans (NP.m≤m+n A j) lt)
in-out′ A n j j< (inj₂ le) = NP.<⇒≱ j< (NP.+-cancelˡ-≤ A n j le)

-- ---------------------------------------------------------------------------
-- Values

bI : ∀ w → bitsI w ≡ + bits w
bI W1  = refl
bI W8  = refl
bI W16 = refl
bI W32 = refl
bI W64 = refl

shl-0 : ∀ n v → 0 < n → v < 2 ^ n → shlN n v 0 ≡ v
shl-0 n v pos lt = trans (if-T (ltb-t 0 n pos)) (trans (cong (λ z → mod2 n (+ z)) (NP.*-identityʳ v)) (mod2-id n lt))

ins0-at : ∀ k v X i → v < 2 ^ k → X < 2 ^ k → Dec (i < k) → bitAt (insert 0 k v X) i ≡ bitAt v i
ins0-at k v X i v< X< (yes i<) = ins-mid 0 k v X i (ltb-t i k i<)
ins0-at k v X i v< X< (no ¬i<) =
  subst (λ z → bitAt (insert 0 k v X) z ≡ bitAt v z) (NP.m+[n∸m]≡n (NP.≮⇒≥ ¬i<))
        (trans (ins-hi 0 k v X (i ∸ k))
               (trans (above k X (k + (i ∸ k)) X< (NP.m≤m+n k (i ∸ k))) (sym (above k v (k + (i ∸ k)) v< (NP.m≤m+n k (i ∸ k))))))

-- A store of the whole region: the value.
ins0 : ∀ k v X → v < 2 ^ k → X < 2 ^ k → insert 0 k v X ≡ v
ins0 k v X v< X< = bit-ext _ _ (λ i → ins0-at k v X i v< X< (i NP.<? k))

cancel0 : ∀ d n → d + n ≤ n → d ≡ 0
cancel0 zero    n le = refl
cancel0 (suc d) n le = ⊥-elim (NP.<⇒≱ (s≤s (NP.m≤n+m n d)) le)

-- merged's mask: Merge's.
mask-eq : ∀ W sh (p : Reg) → mod2 (bits W) (keepOf (subI (pow2 (bitsI W)) (+ 1)) ((+ sh HT., p) ∷ [])) ≡ maskN (bits W) sh p
mask-eq W sh p =
  trans (cong (λ z → mod2 (bits W) (keepOf z ((+ sh HT., p) ∷ []))) (trans (cong (λ z → subI (pow2 z) (+ 1)) (bI W)) (sub1 (bits W))))
        (trans (cong (mod2 (bits W)) (keep-nat (2 ^ bits W ∸ 1) ((+ sh HT., p) ∷ []))) (mod2-id (bits W) (mask-lt (bits W) sh p)))

eq0 : ∀ m → eqI (+ m) (+ 0) ≡ True → m ≡ 0
eq0 m e = NP.≡ᵇ⇒≡ m 0 (subst T (sym e) tt)

le8 : ∀ d w W → 0 < nB w → 0 < nB W → d + nB w ≤ nB W → d * (ℕ.suc cp) + bits w ≤ bits W
le8 d w W pw pW le =
  subst₂ _≤_ (trans (NP.*-distribʳ-+ (ℕ.suc cp) d (nB w)) (cong (λ z → d * (ℕ.suc cp) + z) (trans (NP.*-comm (nB w) (ℕ.suc cp)) (sym (bits-nB w pw)))))
             (trans (NP.*-comm (nB W) (ℕ.suc cp)) (sym (bits-nB W pW)))
             (NP.*-monoˡ-≤ (ℕ.suc cp) le)

pos-bits : ∀ w → 0 < nB w → 0 < bits w
pos-bits w p = subst (0 <_) (sym (bits-nB w p)) (NP.<-≤-trans p (NP.m≤n*m (nB w) (ℕ.suc cp)))

ltd-of : ∀ d w W → 0 < nB w → d * (ℕ.suc cp) + bits w ≤ bits W → d * (ℕ.suc cp) < bits W
ltd-of d w W pw le = NP.<-≤-trans (NP.m<m+n (d * (ℕ.suc cp)) (pos-bits w pw)) le

vW-of : ∀ v d w W → v < 2 ^ bits w → d * (ℕ.suc cp) + bits w ≤ bits W → v < 2 ^ bits W
vW-of v d w W v< le = NP.<-≤-trans v< (NP.^-monoʳ-≤ 2 (NP.≤-trans (NP.m≤n+m (bits w) (d * (ℕ.suc cp))) le))

||-F′ : ∀ a {b} → (a || b) ≡ False → a ≡ False HT.× b ≡ False
||-F′ False h = refl HT., h

-- ---------------------------------------------------------------------------
-- Names dead (step 3's link, 3): a list's, filtered

tf : True ≡ False → ⊥
tf ()

ne-p : ∀ (p : String → Bool) v y → p v ≡ True → p y ≡ False → ∀ b → (v == y) ≡ b → b ≡ False
ne-p p v y pv py True  q = ⊥-elim (tf (trans (sym pv) (trans (cong p (eqS v y q)) py)))
ne-p p v y pv py False q = refl

-- a name the filter keeps is in it as in the list
ef-by : ∀ (p : String → Bool) (v y : String) (ys : List String) → p v ≡ True
      → elem v (filter p ys) ≡ elem v ys → (b : Bool) → p y ≡ b → elem v (filter p (y ∷ ys)) ≡ elem v (y ∷ ys)
ef-by p v y ys pv ih True  e = subst (λ z → elem v (if z then y ∷ filter p ys else filter p ys) ≡ elem v (y ∷ ys)) (sym e) (cong ((v == y) ||_) ih)
ef-by p v y ys pv ih False e =
  subst (λ z → elem v (if z then y ∷ filter p ys else filter p ys) ≡ elem v (y ∷ ys)) (sym e) (trans ih (cong (_|| elem v ys) (sym (ne-p p v y pv e (v == y) refl))))

elem-filt : ∀ (p : String → Bool) (v : String) (ys : List String) → p v ≡ True → elem v (filter p ys) ≡ elem v ys
elem-filt p v []       pv = refl
elem-filt p v (y ∷ ys) pv = ef-by p v y ys pv (elem-filt p v ys pv) (p y) refl

-- a name not in the list is in no filter of it
fF-by : ∀ (p : String → Bool) (v y : String) (ys : List String) → ((v == y) || elem v ys) ≡ False
      → (elem v ys ≡ False → elem v (filter p ys) ≡ False) → (b : Bool) → p y ≡ b → elem v (filter p (y ∷ ys)) ≡ False
fF-by p v y ys h ih True  e = subst (λ z → elem v (if z then y ∷ filter p ys else filter p ys) ≡ False) (sym e)
                                    (cong₂ _||_ (HT.fst (||-F′ (v == y) h)) (ih (HT.snd (||-F′ (v == y) h))))
fF-by p v y ys h ih False e = subst (λ z → elem v (if z then y ∷ filter p ys else filter p ys) ≡ False) (sym e) (ih (HT.snd (||-F′ (v == y) h)))

filt-F : ∀ (p : String → Bool) (v : String) (ys : List String) → elem v ys ≡ False → elem v (filter p ys) ≡ False
filt-F p v []       h = refl
filt-F p v (y ∷ ys) h = fF-by p v y ys h (filt-F p v ys) (p y) refl

-- ---------------------------------------------------------------------------
-- The relation, a statement's effect

module StoreRel (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (sc : SpCfg) (gs : List Region)
  (s0 : ℕ) (base : Region → ℕ)
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  (Dd : ℕ → Bool)
  (nsp      : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥))
  -- each region of a width of bytes, apart from the others, its name its own
  (gpos     : ∀ g → In g gs → 0 < nB (rgW g))
  (uniq     : ∀ g h → In g gs → In h gs → rgName g ≡ rgName h → g ≡ h)
  (sep      : ∀ g h → In g gs → In h gs → (rgName g ≡ rgName h → ⊥) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g))
  -- a region's name in no other register's overlaps, nor another name in
  -- its; its variable fitting
  (ovR      : ∀ g r → In g gs → (regName r ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName r))
  (ovV      : ∀ g n → In g gs → (n ≡ rgName g → ⊥) → n ∉N lcOverlaps cfg (rgName g))
  (fitsV    : ∀ g → In g gs → RegFile.Fits RF (rgVar g)) where

  open RegFile RF
  open Rel cfg F RF sc gs s0 base base-at base-lim Dd nsp public

  in-out : ∀ g j → In g gs → j < nB (rgW g) → Out (base g + j) → ⊥
  in-out g j gi j< o = in-out′ (base g) (nB (rgW g)) j j< (o g gi)

  -- A store none of whose bytes is in a region: alike on both sides.
  st-miss : ∀ w x v (out : ∀ i → In i (accIdx w) → OutD (mod2 64 (+ x ℤ.+ + i))) μ g j → In g gs → j < nB (rgW g)
          → storeAt cp (bits w) x v μ (base g + j) ≡ μ (base g + j)
  st-miss w x v out μ g j gi j< = puts-miss x v μ (accIdx w) (base g + j) (λ i t e → in-out g j gi j< (subst Out (sym e) (proj₁ (out i t))))

  store-out : ∀ {ds σ τ} → SR ds σ τ → ∀ w x v → (∀ i → In i (accIdx w) → OutD (mod2 64 (+ x ℤ.+ + i)))
            → SR ds (st (regs σ) (storeAt cp (bits w) x v (bytes σ))) (st (regs τ) (storeAt cp (bits w) x v (bytes τ)))
  store-out {ds} {σ} {τ} R w x v out =
    sr (s-regs R)
       (λ y o → puts-at x v (bytes τ) (bytes σ) (accIdx w) y (s-mem R y o))
       (λ g gi lv → trans (s-var R g gi lv) (sym (sumB-cong _ _ (nB (rgW g)) (λ j j< → cong (mod2 (ℕ.suc cp)) (st-miss w x v out (bytes σ) g j gi j<)))))
       (λ g gi j j< → trans (st-miss w x v out (bytes σ) g j gi j<)
                            (trans (s-byte R g gi j j<) (cong (λ z → + mod2 (ℕ.suc cp) z) (sym (st-miss w x v out (bytes σ) g j gi j<)))))
       (s-okσ R) (s-okτ R) (store-hb (bits w) x v (bytes σ) (s-hbσ R)) (store-hb (bits w) x v (bytes τ) (s-hbτ R))

  -- A register the code names, set alike.
  assign-code : ∀ {ds σ τ} → SR ds σ τ → ∀ r v → NotVar (regName r)
              → SR ds (st (write r v (regs σ)) (bytes σ)) (st (write r v (regs τ)) (bytes τ))
  assign-code {ds} {σ} {τ} R r v nv =
    sr (λ n nn ns → local r v (regs τ) (regs σ) n (s-regs R n nn ns))
       (s-mem R)
       (λ g gi lv → trans (cong (mod2 (bits (rgW g))) (frame r v (regs τ) (rgName g) (ovR g r gi (nv g gi)))) (s-var R g gi lv))
       (s-byte R) (write-ok r v (regs σ) (s-okσ R)) (write-ok r v (regs τ) (s-okτ R)) (s-hbσ R) (s-hbτ R)

  -- A region's variable set to its bytes in new memory, the others' kept.
  var-at : ∀ (ρ : Name → ℤ) g → In g gs → (μ : ℕ → ℤ) → Ok ρ
         → mod2 (bits (rgW g)) (write (rgVar g) (regionV μ (base g) (nB (rgW g))) ρ (rgName g)) ≡ regionV μ (base g) (nB (rgW g))
  var-at ρ g gi μ ok =
    write-read (rgVar g) _ ρ ok (fitsV g gi)
      (subst (λ z → regionV μ (base g) (nB (rgW g)) < 2 ^ z) (sym (bits-nB (rgW g) (gpos g gi))) (sumB-lt _ (nB (rgW g)) (regB< μ (base g))))

  ne-of : ∀ a b → (a == b) ≡ False → a ≡ b → ⊥
  ne-of a b e q = magic (neqS a b (cong not e) (sym q))

  var-by : ∀ {ds σ τ} → SR ds σ τ → ∀ g → In g gs → (μ : ℕ → ℤ)
         → (∀ h → In h gs → (rgName h ≡ rgName g → ⊥) → regionV μ (base h) (nB (rgW h)) ≡ valR σ h)
         → ∀ h → In h gs → elem (rgName h) (dropName (rgName g) ds) ≡ False → (b : Bool) → (rgName h == rgName g) ≡ b
         → mod2 (bits (rgW h)) (write (rgVar g) (regionV μ (base g) (nB (rgW g))) (regs τ) (rgName h)) ≡ regionV μ (base h) (nB (rgW h))
  var-by {ds} {σ} {τ} R g gi μ oth h hi lv True e =
    subst (λ k → mod2 (bits (rgW k)) (write (rgVar g) (regionV μ (base g) (nB (rgW g))) (regs τ) (rgName k)) ≡ regionV μ (base k) (nB (rgW k)))
          (sym (uniq h g hi gi (eqS (rgName h) (rgName g) e))) (var-at (regs τ) g gi μ (s-okτ R))
  var-by {ds} {σ} {τ} R g gi μ oth h hi lv False e =
    trans (cong (mod2 (bits (rgW h))) (frame (rgVar g) _ (regs τ) (rgName h) (ovV g (rgName h) gi (ne-of (rgName h) (rgName g) e))))
          (trans (s-var R h hi (trans (sym (elem-filt (λ m → not (m == rgName g)) (rgName h) ds (cong not e))) lv))
                 (sym (oth h hi (ne-of (rgName h) (rgName g) e))))

  assign-var : ∀ {ds σ τ} → SR ds σ τ → ∀ g → In g gs → (μ : ℕ → ℤ)
             → (∀ y → OutD y → μ y ≡ bytes σ y)
             → (∀ h → In h gs → (rgName h ≡ rgName g → ⊥) → regionV μ (base h) (nB (rgW h)) ≡ valR σ h)
             → (∀ h → In h gs → ∀ j → j < nB (rgW h) → μ (base h + j) ≡ + byteN μ (base h + j))
             → (∀ a → μ a ≡ + byteN μ a)
             → SR (dropName (rgName g) ds) (st (regs σ) μ) (st (write (rgVar g) (regionV μ (base g) (nB (rgW g))) (regs τ)) (bytes τ))
  assign-var {ds} {σ} {τ} R g gi μ mout oth mok mhb =
    sr (λ n nn ns → trans (frame (rgVar g) _ (regs τ) n (ovV g n gi (nn g gi))) (s-regs R n nn ns))
       (λ y o → trans (s-mem R y o) (sym (mout y o)))
       (λ h hi lv → var-by R g gi μ oth h hi lv (rgName h == rgName g) refl)
       mok (s-okσ R) (write-ok (rgVar g) _ (regs τ) (s-okτ R)) mhb (s-hbτ R)

  -- A store of k bytes at d in region g, in the input's memory.
  module InRegion (g : Region) (gi : In g gs) (d k : ℕ) (v : ℕ) (le : d + k ≤ nB (rgW g)) where

    lim : (base g + d) + (0 + k) ≤ 2 ^ 64
    lim = lim-in (base g) (nB (rgW g)) d k (base-lim g gi) le

    dk-le : (base g + d) + k ≤ base g + nB (rgW g)
    dk-le = subst (_≤ base g + nB (rgW g)) (sym (NP.+-assoc (base g) d k)) (NP.+-monoʳ-≤ (base g) le)

    side : ∀ y → (y < base g) ⊎ (base g + nB (rgW g) ≤ y) → (y < (base g + d) + 0) ⊎ ((base g + d) + (0 + k) ≤ y)
    side y (inj₁ lt) = inj₁ (NP.<-≤-trans lt (NP.≤-trans (NP.m≤m+n (base g) d) (NP.m≤m+n (base g + d) 0)))
    side y (inj₂ ge) = inj₂ (NP.≤-trans dk-le ge)

    mout : ∀ μ y → Out y → stIn μ (base g + d) k v y ≡ μ y
    mout μ y o = st-off (base g + d) v μ k (λ i → i) 0 y (λ i → refl) lim (side y (o g gi))

    ap : ∀ h → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g)
       → (base h + nB (rgW h) ≤ base g + d) ⊎ ((base g + d) + k ≤ base h)
    ap h (inj₁ le1) = inj₂ (NP.≤-trans dk-le le1)
    ap h (inj₂ le2) = inj₁ (NP.≤-trans le2 (NP.m≤m+n (base g) d))

    oth : ∀ μ h → In h gs → (rgName h ≡ rgName g → ⊥) → regionV (stIn μ (base g + d) k v) (base h) (nB (rgW h)) ≡ regionV μ (base h) (nB (rgW h))
    oth μ h hi ne = store-apart μ (base h) (nB (rgW h)) (base g + d) k v lim (ap h (sep g h gi hi (λ q → ne (sym q))))

    val : ∀ μ → regionV (stIn μ (base g + d) k v) (base g) (nB (rgW g)) ≡ insert ((ℕ.suc cp) * d) ((ℕ.suc cp) * k) v (regionV μ (base g) (nB (rgW g)))
    val μ = store-in μ (base g) (nB (rgW g)) d k v (base-lim g gi) le

    store-var : ∀ {ds σ τ} → SR ds σ τ
              → SR (dropName (rgName g) ds) (st (regs σ) (stIn (bytes σ) (base g + d) k v))
                   (st (write (rgVar g) (insert ((ℕ.suc cp) * d) ((ℕ.suc cp) * k) v (valR σ g)) (regs τ)) (bytes τ))
    store-var {ds} {σ} {τ} R =
      subst (λ V → SR (dropName (rgName g) ds) (st (regs σ) (stIn (bytes σ) (base g + d) k v)) (st (write (rgVar g) V (regs τ)) (bytes τ))) (val (bytes σ))
            (assign-var R g gi (stIn (bytes σ) (base g + d) k v) (λ y o → mout (bytes σ) y (proj₁ o))
                        (λ h hi ne → oth (bytes σ) h hi ne)
                        (λ h hi j j< → st-ok (base g + d) v (bytes σ) (applyUpTo (λ i → i) k) (base h + j) (s-byte R h hi j j<))
                        (λ a → st-ok (base g + d) v (bytes σ) (applyUpTo (λ i → i) k) a (s-hbσ R a)))

  -- ---------------------------------------------------------------------------
  -- merged's value, in the output

  -- fewer regions live
  sr-weak : ∀ {ds es σ τ} → SR ds σ τ → (∀ n → elem n es ≡ False → elem n ds ≡ False) → SR es σ τ
  sr-weak R w = sr (s-regs R) (s-mem R) (λ g gi lv → s-var R g gi (w (rgName g) lv)) (s-byte R) (s-okσ R) (s-okτ R) (s-hbσ R) (s-hbτ R)

  module Merged {ds : List String} {σ τ : St} (R : SR ds σ τ) where

    sh-ev : ∀ W e′ v d → ev τ e′ ≡ just v → v < 2 ^ bits W → 0 < bits W → d * (ℕ.suc cp) < bits W → (b : Bool) → eqI (+ (d * (ℕ.suc cp))) (+ 0) ≡ b
          → ev τ (shiftUp (+ (d * (ℕ.suc cp))) (ZExt W e′)) ≡ just (shlN (bits W) v (d * (ℕ.suc cp)))
    sh-ev W e′ v d h v< pos lt True e =
      trans (cong (ev τ) (if-T′ (eqI (+ (d * (ℕ.suc cp))) (+ 0)) e))
            (trans h (cong just (sym (subst (λ z → shlN (bits W) v z ≡ v) (sym (eq0 (d * (ℕ.suc cp)) e)) (shl-0 (bits W) v pos v<)))))
    sh-ev W e′ v d h v< pos lt False e =
      trans (cong (ev τ) (if-F′ (eqI (+ (d * (ℕ.suc cp))) (+ 0)) e))
            (trans (cong (λ m → m >>= λ x → map (shlN (bits W) x) (just (mod2 8 (+ (d * ℕ.suc cp))))) h)
                   (cong (λ z → just (shlN (bits W) v z)) (mod2-id 8 (NP.<-≤-trans lt (NP.≤-trans (bits-64 W) (NP.m≤m+n 64 192))))))

    V<-of : ∀ g → 0 < nB (rgW g) → valR σ g < 2 ^ bits (rgW g)
    V<-of g posG = subst (λ z → valR σ g < 2 ^ z) (sym (bits-nB (rgW g) posG)) (valR-< σ g)

    mv-or : ∀ g d e′ v (p : Reg) → In g gs → regW p ≡ widthOf e′ → ev τ e′ ≡ just v → v < 2 ^ bits (widthOf e′)
          → d * (ℕ.suc cp) + bits (widthOf e′) ≤ bits (rgW g) → 0 < nB (rgW g) → 0 < nB (widthOf e′) → elem (rgName g) ds ≡ False
          → ev τ (Bin Or (Bin And (RegE (rgVar g)) (Const (rgW g) (keepOf (subI (pow2 (bitsI (rgW g))) (+ 1)) ((+ (d * (ℕ.suc cp)) HT., p) ∷ []))))
                         (shiftUp (+ (d * (ℕ.suc cp))) (ZExt (rgW g) e′)))
            ≡ just (insert (d * (ℕ.suc cp)) (bits (widthOf e′)) v (valR σ g))
    mv-or g d e′ v p gi pw h v< le posG posw lv =
      trans (cong (λ m → m >>= λ y → just (orW (bits (rgW g)) (andW (bits (rgW g)) (mod2 (bits (rgW g)) (regs τ (rgName g)))
                                                                   (mod2 (bits (rgW g)) (keepOf (subI (pow2 (bitsI (rgW g))) (+ 1)) ((+ (d * (ℕ.suc cp)) HT., p) ∷ [])))) y))
                  (sh-ev (rgW g) e′ v d h (vW-of v d (widthOf e′) (rgW g) v< le)
                         (NP.≤-<-trans z≤n (ltd-of d (widthOf e′) (rgW g) posw le)) (ltd-of d (widthOf e′) (rgW g) posw le)
                         (eqI (+ (d * (ℕ.suc cp))) (+ 0)) refl))
            (cong just (trans (cong₂ (λ A M → orW (bits (rgW g)) (andW (bits (rgW g)) A M) (shlN (bits (rgW g)) v (d * (ℕ.suc cp))))
                                     (s-var R g gi lv) (mask-eq (rgW g) (d * (ℕ.suc cp)) p))
                              (subst (λ u → orW (bits (rgW g)) (andW (bits (rgW g)) (valR σ g) (maskN (bits (rgW g)) (d * (ℕ.suc cp)) p)) (shlN (bits (rgW g)) v (d * (ℕ.suc cp)))
                                            ≡ insert (d * (ℕ.suc cp)) (bits u) v (valR σ g)) pw
                                     (merge-val (bits (rgW g)) (d * (ℕ.suc cp)) p (valR σ g) v (V<-of g posG)
                                                (subst (λ u → v < 2 ^ bits u) (sym pw) v<) (subst (λ u → d * (ℕ.suc cp) + bits u ≤ bits (rgW g)) (sym pw) le)))))

    -- merged, at d bytes into the region: the region's number with the
    -- value's bytes there.
    merged-ev : ∀ g d e′ v → In g gs → ev τ e′ ≡ just v → v < 2 ^ bits (widthOf e′) → d + nB (widthOf e′) ≤ nB (rgW g) → 0 < nB (widthOf e′)
              → (b : Bool) → eqW (widthOf e′) (rgW g) ≡ b → (b || not (elem (rgName g) ds)) ≡ True
              → ev τ (merged g (+ (d * (ℕ.suc cp))) e′) ≡ just (insert ((ℕ.suc cp) * d) ((ℕ.suc cp) * nB (widthOf e′)) v (valR σ g))
    merged-ev g d e′ v gi h v< le posw True e lv =
      trans (cong (ev τ) (if-T′ (eqW (widthOf e′) (rgW g)) e))
            (trans h (cong just (sym (subst (λ z → insert ((ℕ.suc cp) * z) ((ℕ.suc cp) * nB (widthOf e′)) v (valR σ g) ≡ v)
                                            (sym (cancel0 d (nB (rgW g)) (subst (λ u → d + nB u ≤ nB (rgW g)) (eqW-sound (widthOf e′) (rgW g) e) le)))
                                            (subst (λ o → insert o ((ℕ.suc cp) * nB (widthOf e′)) v (valR σ g) ≡ v) (sym (NP.*-zeroʳ (ℕ.suc cp)))
                                             (ins0 ((ℕ.suc cp) * nB (widthOf e′)) v (valR σ g)
                                                  (subst (λ z → v < 2 ^ z) (bits-nB (widthOf e′) posw) v<)
                                                  (subst (λ u → valR σ g < 2 ^ ((ℕ.suc cp) * nB u)) (sym (eqW-sound (widthOf e′) (rgW g) e)) (valR-< σ g))))))))
    merged-ev g d e′ v gi h v< le posw False e lv =
      trans (cong (ev τ) (if-F′ (eqW (widthOf e′) (rgW g)) e))
            (trans (mv-or g d e′ v (MkReg (primStringToList "") (widthOf e′)) gi refl h v< (le8 d (widthOf e′) (rgW g) posw (gpos g gi) le) (gpos g gi) posw (nt _ lv))
                   (cong just (cong₂ (λ a b → insert a b v (valR σ g)) (NP.*-comm d (ℕ.suc cp)) (bits-nB (widthOf e′) posw))))
