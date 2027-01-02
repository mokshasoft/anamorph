-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Bits, which agda2hs compiles.)
--
-- Flow.Bits' needs is enough: where two states have the same memory and
-- their registers are alike on the bits an expression needs, a value it
-- has in the one it has in the other, alike on the bits asked for.
module Anamorph.Flow.Bits.Sound where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _*_; _^_; ⊥; if_then_else_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base as ℕ using (ℕ; _^_; _∸_; _<ᵇ_; _≡ᵇ_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Unit.Base using (tt) renaming (⊤ to Unit)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Flow.Bits
open import Anamorph.Flow.Sem using (Floats; mach; regs; St)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval using (module Ops; load-eq)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.EvalI.Model using (bitsI-ok; divI-pow2; mod2I-okW; pow2-suc)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Value.Bounds using (bitLen-<)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim using (andI; ltI; pow2)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Word using (andN; bitLen; mod2; sext; shiftRℕ; trunc)
open import Anamorph.Word.Arith using (mod2--ʳ; mod2--ˡ)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)
open import Anamorph.Word.Mask

-- A mask is not negative.
NN : Ask → Set
NN Every           = Unit
NN (Only (+ _))    = Unit
NN (Only -[1+ _ ]) = ⊥

-- Two values alike on what is asked.
AskOn : Ask → ℕ → ℕ → Set
AskOn Every    x y = x ≡ y
AskOn (Only m) x y = On ∣ m ∣ x y

-- ---------------------------------------------------------------------------
-- The masks, as the numbers they are

pow-1 : ∀ n → + (2 ^ n) ℤ.- + 1 ≡ + (2 ^ n ∸ 1)
pow-1 n = subst (λ m → + m ℤ.- + 1 ≡ + (m ∸ 1)) (sym (pow2-suc n)) refl

maskW-ok : ∀ w → maskW w ≡ + (2 ^ bits w ∸ 1)
maskW-ok w = trans (cong (λ b → pow2 b ℤ.- + 1) (bitsI-ok w)) (pow-1 (bits w))

belowI-ok : ∀ m → belowI (+ m) ≡ + (2 ^ bitLen m ∸ 1)
belowI-ok m = pow-1 (bitLen m)

atW-nat : ∀ w a → NN a → Σ ℕ (λ m → atW w a ≡ + m)
atW-nat w Every        _ = _ , maskW-ok w
atW-nat w (Only (+ m)) _ = m , refl

≤64 : ∀ w → bits w ≤ 64
≤64 W1  = NP.≤ᵇ⇒≤ 1 64 tt
≤64 W8  = NP.≤ᵇ⇒≤ 8 64 tt
≤64 W16 = NP.≤ᵇ⇒≤ 16 64 tt
≤64 W32 = NP.≤ᵇ⇒≤ 32 64 tt
≤64 W64 = NP.≤ᵇ⇒≤ 64 64 tt

-- A value below 2^w, alike on the mask of the width: the same.
whole : ∀ w {z z′} → On (2 ^ w ∸ 1) (mod2 w z) (mod2 w z′) → mod2 w z ≡ mod2 w z′
whole w {z} {z′} p = trans (sym (mod2-id w (mod2-< w z))) (trans (low-≡ w p) (mod2-id w (mod2-< w z′)))

-- Alike on the mask that is asked for at the width: as asked.
asked : ∀ w a {z z′} m → NN a → atW w a ≡ + m → On m (mod2 (bits w) z) (mod2 (bits w) z′) → AskOn a (mod2 (bits w) z) (mod2 (bits w) z′)
asked w Every {z} {z′} m _ e p = whole (bits w) {z} {z′} (subst (λ k → On k _ _) (ℤP.+-injective (trans (sym e) (maskW-ok w))) p)
asked w (Only (+ k)) m _ e p = subst (λ k → On k _ _) (sym (ℤP.+-injective e)) p

-- ---------------------------------------------------------------------------
-- Maybe

bind-inv : ∀ {A B : Set} (m : Maybe A) {f : A → Maybe B} {v} → (m >>= f) ≡ just v → Σ A (λ x → (m ≡ just x) × (f x ≡ just v))
bind-inv (just x) h = x , refl , h

map-inv : ∀ {A B : Set} (m : Maybe A) {f : A → B} {v} → map f m ≡ just v → Σ A (λ x → (m ≡ just x) × (f x ≡ v))
map-inv (just x) refl = x , refl , refl

-- ---------------------------------------------------------------------------
-- The registers needed, alike

-- (a register's contents, as 64 bits: no register is wider)
Alike : Need → St → St → Set
Alike ns σ τ = ∀ {n m} → In (n HT., m) ns → On ∣ m ∣ (mod2 64 (regs σ n)) (mod2 64 (regs τ n))

in-++ˡ : ∀ {A : Set} {x : A} {xs} ys → In x xs → In x (xs ++ ys)
in-++ˡ ys in-here      = in-here
in-++ˡ ys (in-there i) = in-there (in-++ˡ ys i)

in-++ʳ : ∀ {A : Set} {x : A} xs {ys} → In x ys → In x (xs ++ ys)
in-++ʳ []       i = i
in-++ʳ (_ ∷ xs) i = in-there (in-++ʳ xs i)

module _ {cp : ℕ} (F : Floats cp) (σ τ : St) (hm : SameMem σ τ) where
  private
    module E₁ = Meaning (mach F σ)
    module E₂ = Meaning (mach F τ)
  open Ops F σ τ using (binOp-eq; relOp-eq; unOp-eq)

  -- what is to be shown of an expression, at what is asked
  Out : Expr → Ask → Set
  Out e a = ∀ {v} → E₁.eval e ≡ just v → Σ ℕ (λ v′ → (E₂.eval e ≡ just v′) × AskOn a v v′)

  Good : Expr → Set
  Good e = ∀ a → NN a → Alike (needs e a) σ τ → Out e a

  const-ok : ∀ b k → constAt b ≡ HM.Just k → Σ ℕ (λ n → (k ≡ + n) × (E₁.eval b ≡ just n) × (E₂.eval b ≡ just n))
  const-ok (Const w k) _ refl = mod2 (bits w) k , mod2I-okW w k , refl , refl

  -- (an operand of which every bit is asked)
  ev : ∀ {e} → Good e → Alike (needs e Every) σ τ → ∀ {v} → E₁.eval e ≡ just v → E₂.eval e ≡ just v
  ev g al h with g Every tt al h
  ... | v′ , h′ , refl = h′

  on : ∀ {e} m → Good e → Alike (needs e (Only (+ m))) σ τ → ∀ {v} → E₁.eval e ≡ just v → Σ ℕ (λ v′ → (E₂.eval e ≡ just v′) × On m v v′)
  on m g al h = g (Only (+ m)) tt al h

  -- the same value is alike on whatever is asked
  as-is : ∀ ask {e v} → E₂.eval e ≡ just v → Σ ℕ (λ v′ → (E₂.eval e ≡ just v′) × AskOn ask v v′)
  as-is Every    h = _ , h , refl
  as-is (Only m) h = _ , h , on-refl ∣ m ∣ _

  module _ (a b : Expr) (ga : Good a) (gb : Good b) where
    private
      w = bits (widthOf a)

    -- both asked whole: the same value
    bin-every : ∀ o → Alike (both (needs a) (needs b) Every) σ τ → ∀ {v}
              → E₁.eval (Bin o a b) ≡ just v → E₂.eval (Bin o a b) ≡ just v
    bin-every o al h =
      let (x , ea , h1) = bind-inv (E₁.eval a) h
          (y , eb , h2) = bind-inv (E₁.eval b) h1
      in trans (cong (λ p → p >>= λ x → E₂.eval b >>= λ y → E₂.binOp o w x y) (ev {a} ga (λ i → al (in-++ˡ _ i)) ea))
           (trans (cong (λ p → p >>= λ y → E₂.binOp o w x y) (ev {b} gb (λ i → al (in-++ʳ (needs a Every) i)) eb))
             (trans (sym (binOp-eq o w x y)) h2))

    -- each asked a mask n, and the operator gives what is asked of that
    bin-on : ∀ o ask n (op : ℕ → ℕ → ℤ) → (∀ x y → E₁.binOp o w x y ≡ just (mod2 w (op x y)))
           → Alike (both (needs a) (needs b) (Only (+ n))) σ τ → NN ask
           → ∀ m → atW (widthOf a) ask ≡ + m
           → (∀ {x x′ y y′} → On n x x′ → On n y y′ → On m (mod2 w (op x y)) (mod2 w (op x′ y′)))
           → Out (Bin o a b) ask
    bin-on o ask n op is al nn m em f h =
      let (x , ea , h1)   = bind-inv (E₁.eval a) h
          (y , eb , h2)   = bind-inv (E₁.eval b) h1
          (x′ , ea′ , px) = on {a} n ga (λ i → al (in-++ˡ _ i)) ea
          (y′ , eb′ , py) = on {b} n gb (λ i → al (in-++ʳ (needs a (Only (+ n))) i)) eb
      in mod2 w (op x′ y′)
       , trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₂.binOp o w x y) ea′ eb′) (trans (sym (binOp-eq o w x′ y′)) (is x′ y′))
       , subst (λ v → AskOn ask v (mod2 w (op x′ y′))) (just-injective (trans (sym (is x y)) h2))
           (asked (widthOf a) ask {op x y} {op x′ y′} m nn em (f px py))

    -- the same, its second operand a constant
    bin-k : ∀ o ask n k (op : ℕ → ℤ) → (E₁.eval b ≡ just k) → (E₂.eval b ≡ just k) → (∀ x → E₁.binOp o w x k ≡ just (mod2 w (op x)))
          → Alike (needs a (Only (+ n))) σ τ → NN ask → ∀ m → atW (widthOf a) ask ≡ + m
          → (∀ {x x′} → On n x x′ → On m (mod2 w (op x)) (mod2 w (op x′))) → Out (Bin o a b) ask
    bin-k o ask n k op eb eb₂ is al nn m em f h =
      let (x , ea , h1)   = bind-inv (E₁.eval a) h
          h2              = trans (sym (cong (λ q → q >>= λ y → E₁.binOp o w x y) eb)) h1
          (x′ , ea′ , px) = on {a} n ga al ea
      in mod2 w (op x′)
       , trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₂.binOp o w x y) ea′ eb₂) (trans (sym (binOp-eq o w x′ k)) (is x′))
       , subst (λ v → AskOn ask v (mod2 w (op x′))) (just-injective (trans (sym (is x)) h2))
           (asked (widthOf a) ask {op x} {op x′} m nn em (f px))

    -- the sum, the difference, the product: below the highest bit asked
    bin-below : ∀ o ask (op : ℕ → ℕ → ℤ) → (∀ x y → E₁.binOp o w x y ≡ just (mod2 w (op x y)))
              → Alike (both (needs a) (needs b) (Only (belowI (atW (widthOf a) ask)))) σ τ → NN ask
              → (∀ m n → m ℕ.< 2 ^ n → ∀ {x x′ y y′} → On (2 ^ n ∸ 1) x x′ → On (2 ^ n ∸ 1) y y′ → On m (mod2 w (op x y)) (mod2 w (op x′ y′)))
              → Out (Bin o a b) ask
    bin-below o ask op is al nn f =
      let (m , em) = atW-nat (widthOf a) ask nn
      in bin-on o ask (2 ^ bitLen m ∸ 1) op is
           (subst (λ z → Alike (both (needs a) (needs b) (Only z)) σ τ) (trans (cong belowI em) (belowI-ok m)) al) nn m em
           (λ p q → f m (bitLen m) (bitLen-< (mach F σ) m) p q)

    andG : ∀ ask k → constAt b ≡ k → NN ask → Alike (andNeed k (needs a) (needs b) (atW (widthOf a) ask)) σ τ → Out (Bin And a b) ask
    andG ask HM.Nothing e nn al =
      let (m , em) = atW-nat (widthOf a) ask nn
      in bin-on And ask m (λ x y → + andN x y) (λ _ _ → refl) (subst (λ z → Alike (both (needs a) (needs b) (Only z)) σ τ) em al) nn m em (on-and w m)
    andG ask (HM.Just _) e nn al with const-ok b _ e
    ... | k , refl , eb , eb₂ =
      let (m , em) = atW-nat (widthOf a) ask nn
      in bin-k And ask (andN m k) k (λ x → + andN x k) eb eb₂ (λ _ → refl) (subst (λ z → Alike (needs a (Only (andI z (+ k)))) σ τ) em al) nn m em (on-andk w m k)

    orG : ∀ ask k → constAt b ≡ k → NN ask → Alike (orNeed k (needs a) (needs b) (atW (widthOf a) ask)) σ τ → Out (Bin Or a b) ask
    orG ask HM.Nothing e nn al =
      let (m , em) = atW-nat (widthOf a) ask nn
      in bin-on Or ask m (λ x y → + Anamorph.Word.orN x y) (λ _ _ → refl) (subst (λ z → Alike (both (needs a) (needs b) (Only z)) σ τ) em al) nn m em (on-or w m)
    orG ask (HM.Just _) e nn al with const-ok b _ e
    ... | k , refl , eb , eb₂ =
      let (m , em) = atW-nat (widthOf a) ask nn
      in bin-k Or ask (less m k) k (λ x → + Anamorph.Word.orN x k) eb eb₂ (λ _ → refl)
           (subst (λ z → Alike (needs a (Only (Anamorph.Prim.xorI z (andI z (+ k))))) σ τ) em al) nn m em (on-ork w m k)

    bin-ok : ∀ o → Good (Bin o a b)
    bin-ok And ask nn al = andG ask (constAt b) refl nn al
    bin-ok Or  ask nn al = orG ask (constAt b) refl nn al
    bin-ok Xor ask nn al =
      let (m , em) = atW-nat (widthOf a) ask nn
      in bin-on Xor ask m (λ x y → + Anamorph.Word.xorN x y) (λ _ _ → refl) (subst (λ z → Alike (both (needs a) (needs b) (Only z)) σ τ) em al) nn m em (on-xor w m)
    bin-ok Add ask nn al = bin-below Add ask (λ x y → + x ℤ.+ + y) (λ _ _ → refl) al nn (λ m n lt p q → on-add w m n lt p q)
    bin-ok Sub ask nn al = bin-below Sub ask (λ x y → + x ℤ.- + y) (λ _ _ → refl) al nn (λ m n lt p q → on-minus w m n lt p q)
    bin-ok Mul ask nn al = bin-below Mul ask (λ x y → + x ℤ.* + y) (λ _ _ → refl) al nn (λ m n lt p q → on-mul w m n lt p q)
    bin-ok UDiv   ask nn al h = as-is ask {Bin UDiv a b} (bin-every UDiv al h)
    bin-ok UMod   ask nn al h = as-is ask {Bin UMod a b} (bin-every UMod al h)
    bin-ok SDiv   ask nn al h = as-is ask {Bin SDiv a b} (bin-every SDiv al h)
    bin-ok SMod   ask nn al h = as-is ask {Bin SMod a b} (bin-every SMod al h)
    bin-ok UMulHi ask nn al h = as-is ask {Bin UMulHi a b} (bin-every UMulHi al h)
    bin-ok SMulHi ask nn al h = as-is ask {Bin SMulHi a b} (bin-every SMulHi al h)
    bin-ok (Fp o) ask nn al h = as-is ask {Bin (Fp o) a b} (bin-every (Fp o) al h)

  -- -------------------------------------------------------------------------
  -- Shifts

  shOp-eq : ∀ o w x y → E₁.shOp o w x y ≡ E₂.shOp o w x y
  shOp-eq Shl w x y = refl
  shOp-eq Shr w x y = refl
  shOp-eq Sar w x y = refl

  module _ (a b : Expr) (ga : Good a) (gb : Good b) where
    private
      w = bits (widthOf a)

    sh-at : ∀ o {x y} → E₂.eval a ≡ just x → E₂.eval b ≡ just y → E₂.eval (Shift o a b) ≡ just (E₁.shOp o w x y)
    sh-at o {x} {y} ea eb = trans (cong₂ (λ p q → p >>= λ x → map (E₂.shOp o w x) q) ea eb) (cong just (sym (shOp-eq o w x y)))

    sh-inv : ∀ o {v} → E₁.eval (Shift o a b) ≡ just v
           → Σ ℕ (λ x → Σ ℕ (λ y → (E₁.eval a ≡ just x) × (E₁.eval b ≡ just y) × (E₁.shOp o w x y ≡ v)))
    sh-inv o h =
      let (x , ea , h1) = bind-inv (E₁.eval a) h
          (y , eb , h2) = map-inv (E₁.eval b) h1
      in x , y , ea , eb , h2

    sh-every : ∀ o → Alike (both (needs a) (needs b) Every) σ τ → ∀ ask → Out (Shift o a b) ask
    sh-every o al ask h with sh-inv o h
    ... | x , y , ea , eb , refl =
      as-is ask {Shift o a b} (sh-at o (ev {a} ga (λ i → al (in-++ˡ _ i)) ea) (ev {b} gb (λ i → al (in-++ʳ (needs a Every) i)) eb))

    -- (by a constant: the operand alone is asked)
    sh-k : ∀ o k → E₁.eval b ≡ just k → E₂.eval b ≡ just k → Alike (needs a Every) σ τ → ∀ ask → Out (Shift o a b) ask
    sh-k o k eb eb₂ al ask h with sh-inv o h
    ... | x , y , ea , eb′ , refl with trans (sym eb) eb′
    ...   | refl = as-is ask {Shift o a b} (sh-at o (ev {a} ga al ea) eb₂)

    if-T : ∀ {A : Set} {c : Bool} {x y : A} → c ≡ True → (if c then x else y) ≡ x
    if-T refl = refl

    shl-k : ∀ ask k → E₁.eval b ≡ just k → E₂.eval b ≡ just k → NN ask → ∀ c → (k <ᵇ w) ≡ c
          → Alike (shlNeed c (+ k) (needs a) (atW (widthOf a) ask)) σ τ → Out (Shift Shl a b) ask
    shl-k ask k eb eb₂ nn False _ al = sh-k Shl k eb eb₂ al ask
    shl-k ask k eb eb₂ nn True  c al h with sh-inv Shl h
    ... | x , y , ea , eb′ , hv with trans (sym eb) eb′
    ...   | refl =
      let (m , em)        = atW-nat (widthOf a) ask nn
          (x′ , ea′ , px) = on {a} (shiftRℕ m k) ga (subst (λ z → Alike (needs a (Only z)) σ τ) (trans (cong (λ z → Anamorph.Prim.divI z (pow2 (+ k))) em) (divI-pow2 (+ m) k)) al) ea
      in _ , trans (sh-at Shl ea′ eb₂) (cong just (if-T c))
       , subst (λ v → AskOn ask v (mod2 w (+ (x′ ℕ.* 2 ^ k)))) (trans (sym (if-T c)) hv)
           (asked (widthOf a) ask {+ (x ℕ.* 2 ^ k)} {+ (x′ ℕ.* 2 ^ k)} m nn em (on-shl w m k px))

    shr-k : ∀ ask k → E₁.eval b ≡ just k → E₂.eval b ≡ just k → NN ask → ∀ c → (k <ᵇ w) ≡ c
          → Alike (shrNeed c (+ k) (needs a) ask) σ τ → Out (Shift Shr a b) ask
    shr-k ask          k eb eb₂ nn False _ al = sh-k Shr k eb eb₂ al ask
    shr-k Every        k eb eb₂ nn True  _ al = sh-k Shr k eb eb₂ al Every
    shr-k (Only (+ m)) k eb eb₂ nn True  c al h with sh-inv Shr h
    ... | x , y , ea , eb′ , hv with trans (sym eb) eb′
    ...   | refl =
      let (x′ , ea′ , px) = on {a} (m ℕ.* 2 ^ k) ga (subst (λ z → Alike (needs a (Only z)) σ τ) (sym (ℤP.pos-* m (2 ^ k))) al) ea
      in _ , trans (sh-at Shr ea′ eb₂) (cong just (if-T c))
       , subst (λ v → On m v (shiftRℕ x′ k)) (trans (sym (if-T c)) hv) (on-shr m k px)

    lt-w : ∀ k → ltI (+ k) (bitsI (widthOf a)) ≡ (k <ᵇ w)
    lt-w k = cong (ltI (+ k)) (bitsI-ok (widthOf a))

    shift-by : ∀ o ask c → constAt b ≡ c → NN ask → Alike (shNeed o (widthOf a) c (needs a) (needs b) ask) σ τ → Out (Shift o a b) ask
    shift-by Shl ask HM.Nothing  _ nn al = sh-every Shl al ask
    shift-by Shr ask HM.Nothing  _ nn al = sh-every Shr al ask
    shift-by Sar ask HM.Nothing  _ nn al = sh-every Sar al ask
    shift-by Sar ask (HM.Just _) _ nn al = sh-every Sar al ask
    shift-by Shl ask (HM.Just _) e nn al with const-ok b _ e
    ... | k , refl , eb , eb₂ = shl-k ask k eb eb₂ nn (k <ᵇ w) refl (subst (λ c → Alike (shlNeed c (+ k) (needs a) (atW (widthOf a) ask)) σ τ) (lt-w k) al)
    shift-by Shr ask (HM.Just _) e nn al with const-ok b _ e
    ... | k , refl , eb , eb₂ = shr-k ask k eb eb₂ nn (k <ᵇ w) refl (subst (λ c → Alike (shrNeed c (+ k) (needs a) ask) σ τ) (lt-w k) al)

  -- -------------------------------------------------------------------------
  -- One operand

  neg-low : ∀ n {x x′} → On (2 ^ n ∸ 1) x x′ → mod2 n (ℤ.- + x) ≡ mod2 n (ℤ.- + x′)
  neg-low n {x} {x′} p = trans (sym (at x)) (trans (cong (λ v → mod2 n (+ 0 ℤ.- + v)) (low-≡ n p)) (at x′))
    where at : ∀ z → mod2 n (+ 0 ℤ.- + mod2 n (+ z)) ≡ mod2 n (ℤ.- + z)
          at z = trans (mod2--ʳ n (+ 0) (+ z)) (cong (mod2 n) (ℤP.+-identityˡ (ℤ.- + z)))

  module _ (a : Expr) (ga : Good a) where
    private
      w = bits (widthOf a)

    un-every : ∀ o → Alike (needs a Every) σ τ → ∀ ask → Out (Un o a) ask
    un-every o al ask h =
      let (x , ea , h1) = bind-inv (E₁.eval a) h
      in as-is ask {Un o a} (trans (cong (λ p → p >>= E₂.unOp o w) (ev {a} ga al ea)) (trans (sym (unOp-eq o w x)) h1))

    un-below : ∀ o ask (op : ℕ → ℤ) → (∀ x → E₁.unOp o w x ≡ just (mod2 w (op x))) → Alike (needs a (Only (belowI (atW (widthOf a) ask)))) σ τ → NN ask
             → (∀ n {x x′} → On (2 ^ n ∸ 1) x x′ → mod2 n (op x) ≡ mod2 n (op x′)) → Out (Un o a) ask
    un-below o ask op is al nn f h =
      let (m , em)        = atW-nat (widthOf a) ask nn
          (x , ea , h1)   = bind-inv (E₁.eval a) h
          (x′ , ea′ , px) = on {a} (2 ^ bitLen m ∸ 1) ga (subst (λ z → Alike (needs a (Only z)) σ τ) (trans (cong belowI em) (belowI-ok m)) al) ea
      in mod2 w (op x′) , trans (cong (λ p → p >>= E₂.unOp o w) ea′) (trans (sym (unOp-eq o w x′)) (is x′))
       , subst (λ v → AskOn ask v (mod2 w (op x′))) (just-injective (trans (sym (is x)) h1))
           (asked (widthOf a) ask {op x} {op x′} m nn em (on-low w m (bitLen m) {op x} {op x′} (bitLen-< (mach F σ) m) (f (bitLen m) px)))

    un-ok : ∀ o → Good (Un o a)
    un-ok Neg      ask nn al = un-below Neg ask (λ x → ℤ.- + x) (λ _ → refl) al nn neg-low
    un-ok Inv      ask nn al = un-below Inv ask (λ x → ℤ.- + x ℤ.- + 1) (λ _ → refl) al nn
      (λ n {x} {x′} p → trans (sym (mod2--ˡ n (ℤ.- + x) (+ 1))) (trans (cong (λ v → mod2 n (+ v ℤ.- + 1)) (neg-low n p)) (mod2--ˡ n (ℤ.- + x′) (+ 1))))
    un-ok Popcnt   ask nn al = un-every Popcnt al ask
    un-ok Ctz      ask nn al = un-every Ctz al ask
    un-ok Clz      ask nn al = un-every Clz al ask
    un-ok Sat32    ask nn al = un-every Sat32 al ask
    un-ok (FpTo o) ask nn al = un-every (FpTo o) al ask

  -- (the mask a register or a truncation asks for)
  cut-ok : ∀ w {ask m} → atW w ask ≡ + m → andI (atW w ask) (maskW w) ≡ + andN m (2 ^ bits w ∸ 1)
  cut-ok w em = cong₂ andI em (maskW-ok w)

  -- -------------------------------------------------------------------------
  -- Any expression

  bool-eq : ∀ b → E₁.bool b ≡ E₂.bool b
  bool-eq True  = refl
  bool-eq False = refl

  needs-ok : ∀ e → Good e
  needs-ok (Const w k) ask nn al h = as-is ask {Const w k} h
  needs-ok (RegE (MkReg n w)) ask nn al refl =
    let (m , em) = atW-nat w ask nn
        at : ∀ z → mod2 (bits w) (+ mod2 64 z) ≡ mod2 (bits w) z
        at z = mod2-low (≤64 w) z
    in _ , refl , asked w ask {regs σ n} {regs τ n} m nn em
         (subst₂ (On m) (at (regs σ n)) (at (regs τ n))
           (on-trunc (bits w) m (subst (λ z → On ∣ z ∣ (mod2 64 (regs σ n)) (mod2 64 (regs τ n))) (cut-ok w {ask} em) (al in-here))))
  needs-ok (MemE w a) ask nn al h =
    let (x , ea , hv) = map-inv (E₁.eval a) h
    in as-is ask {MemE w a} (trans (cong (map (λ x → mod2 (bits w) (E₂.load (bits w) x))) (ev {a} (needs-ok a) al ea))
         (cong just (trans (cong (mod2 (bits w)) (sym (load-eq F σ τ hm (bits w) x))) hv)))
  needs-ok (Bin o a b) = bin-ok a b (needs-ok a) (needs-ok b) o
  needs-ok (Shift o a b) ask nn al = shift-by a b (needs-ok a) (needs-ok b) o ask (constAt b) refl nn al
  needs-ok (Rel o a b) ask nn al h =
    let (x , ea , h1) = bind-inv (E₁.eval a) h
        (y , eb , h2) = bind-inv (E₁.eval b) h1
        (r , er , h3) = map-inv (E₁.relOp o (bits (widthOf a)) x y) h2
        ea₂ = ev {a} (needs-ok a) (λ i → al (in-++ˡ _ i)) ea
        eb₂ = ev {b} (needs-ok b) (λ i → al (in-++ʳ (needs a Every) i)) eb
    in as-is ask {Rel o a b}
         (trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E₂.bool (E₂.relOp o (bits (widthOf a)) x y)) ea₂ eb₂)
           (trans (cong (map E₂.bool) (trans (sym (relOp-eq o (bits (widthOf a)) x y)) er)) (cong just (trans (sym (bool-eq r)) h3))))
  needs-ok (Logic LAnd a b) ask nn al h =
    let (x , ea , h1) = bind-inv (E₁.eval a) h
        ea₂ = ev {a} (needs-ok a) (λ i → al (in-++ˡ _ i)) ea
    in as-is ask {Logic LAnd a b} (trans (cong (λ p → p >>= λ x → if E₂.nonzero x then map (λ y → E₂.bool (E₂.nonzero y)) (E₂.eval b) else just 0) ea₂) (by (E₁.nonzero x) h1))
    where
      by : ∀ c {v} → (if c then map (λ y → E₁.bool (E₁.nonzero y)) (E₁.eval b) else just 0) ≡ just v
         → (if c then map (λ y → E₂.bool (E₂.nonzero y)) (E₂.eval b) else just 0) ≡ just v
      by False h = h
      by True  h = let (y , eb , hv) = map-inv (E₁.eval b) h
                   in trans (cong (map (λ y → E₂.bool (E₂.nonzero y))) (ev {b} (needs-ok b) (λ i → al (in-++ʳ (needs a Every) i)) eb))
                        (cong just (trans (sym (bool-eq (E₁.nonzero y))) hv))
  needs-ok (Logic LOr a b) ask nn al h =
    let (x , ea , h1) = bind-inv (E₁.eval a) h
        ea₂ = ev {a} (needs-ok a) (λ i → al (in-++ˡ _ i)) ea
    in as-is ask {Logic LOr a b} (trans (cong (λ p → p >>= λ x → if E₂.nonzero x then just 1 else map (λ y → E₂.bool (E₂.nonzero y)) (E₂.eval b)) ea₂) (by (E₁.nonzero x) h1))
    where
      by : ∀ c {v} → (if c then just 1 else map (λ y → E₁.bool (E₁.nonzero y)) (E₁.eval b)) ≡ just v
         → (if c then just 1 else map (λ y → E₂.bool (E₂.nonzero y)) (E₂.eval b)) ≡ just v
      by True  h = h
      by False h = let (y , eb , hv) = map-inv (E₁.eval b) h
                   in trans (cong (map (λ y → E₂.bool (E₂.nonzero y))) (ev {b} (needs-ok b) (λ i → al (in-++ʳ (needs a Every) i)) eb))
                        (cong just (trans (sym (bool-eq (E₁.nonzero y))) hv))
  needs-ok (Not a) ask nn al h =
    let (x , ea , hv) = map-inv (E₁.eval a) h
    in as-is ask {Not a} (trans (cong (map (λ x → E₂.bool (x ≡ᵇ 0))) (ev {a} (needs-ok a) al ea)) (cong just (trans (sym (bool-eq (x ≡ᵇ 0))) hv)))
  needs-ok (Un o a) = un-ok a (needs-ok a) o
  needs-ok (ZExt _ a) ask nn al = needs-ok a ask nn al
  needs-ok (SExt w a) ask nn al h =
    let (x , ea , hv) = map-inv (E₁.eval a) h
    in as-is ask {SExt w a} (trans (cong (map (sext (bits (widthOf a)) (bits w))) (ev {a} (needs-ok a) al ea)) (cong just hv))
  needs-ok (Trunc w a) ask nn al h =
    let (m , em)        = atW-nat w ask nn
        (x , ea , hv)   = map-inv (E₁.eval a) h
        (x′ , ea′ , px) = on {a} (andN m (2 ^ bits w ∸ 1)) (needs-ok a) (subst (λ z → Alike (needs a (Only z)) σ τ) (cut-ok w {ask} em) al) ea
    in _ , cong (map (trunc (bits (widthOf a)) (bits w))) ea′
     , subst (λ v → AskOn ask v (mod2 (bits w) (+ x′))) hv (asked w ask {+ x} {+ x′} m nn em (on-trunc (bits w) m px))
  needs-ok (Sel c a b) ask nn al h =
    let (x , ec , h1) = bind-inv (E₁.eval c) h
        ec₂ = ev {c} (needs-ok c) (λ i → al (in-++ˡ _ i)) ec
        (v′ , hv , p) = by (E₁.nonzero x) h1
    in v′ , trans (cong (λ q → q >>= λ v → if E₂.nonzero v then E₂.eval a else E₂.eval b) ec₂) hv , p
    where
      alR : Alike (both (needs a) (needs b) ask) σ τ
      alR i = al (in-++ʳ (needs c Every) i)
      by : ∀ d {v} → (if d then E₁.eval a else E₁.eval b) ≡ just v → Σ ℕ (λ v′ → ((if d then E₂.eval a else E₂.eval b) ≡ just v′) × AskOn ask v v′)
      by True  h = needs-ok a ask nn (λ i → alR (in-++ˡ _ i)) h
      by False h = needs-ok b ask nn (λ i → alR (in-++ʳ (needs a ask) i)) h
