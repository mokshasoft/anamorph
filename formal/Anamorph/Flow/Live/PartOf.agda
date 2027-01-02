-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- partOf: of an expression made bit by bit (a
-- register, a constant, and, or, xor, complement), the part at offset o
-- and width w is an expression of width w whose value is those bits of the
-- expression's value, where the part lies within it.
module Anamorph.Flow.Live.PartOf where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Bool.Base using (T)
import Data.Bool.Base
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _<_; _≤_; _^_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.DivMod using (_/_; n/1≡n)
open import Data.Nat.Properties as NP using (m^n>0; ≡ᵇ⇒≡; ≤-trans; <-≤-trans; m≤m+n; m≤n+m; ≤-refl; +-monoʳ-≤; +-identityʳ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Haskell.Prim using (if_then_else_)
open import Haskell.Prim.Bool using (_&&_; _||_; not)
open import Haskell.Prim.Foldable using (null; length)
open import Haskell.Prim.Eq using (_==_)
open import Haskell.Prim.List using () renaming (map to map′)
open import Anamorph.IR.Stmt using (Stmt)
open import Anamorph.Prim.Names using (NameSet)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (Machine; module Meaning)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.IR.Range using (widthOf-sound; range; bind-just)
open import Anamorph.IR.Simplify using (cnst; resize)
open import Anamorph.IR.Simplify.Typing using (cnst-t; resize-t; eqW-sound; ifT)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Sem
open import Anamorph.Prim using (eqI; divI; pow2)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Word using (and; inv; mod2; modulus; or; shiftRℕ; shr; slice; xor)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Slice

import Anamorph.IR.Simplify.Value.Width as VW

-- ---------------------------------------------------------------------------
-- Small facts

F≢T : false ≡ true → ⊥
F≢T ()

&&-T : ∀ {a b : Bool} → (a && b) ≡ true → a ≡ true × b ≡ true
&&-T {true} {true} _ = refl , refl

bits-pos : ∀ w → 1 ≤ bits w
bits-pos W1  = s≤s z≤n
bits-pos W8  = s≤s z≤n
bits-pos W16 = s≤s z≤n
bits-pos W32 = s≤s z≤n
bits-pos W64 = s≤s z≤n

bits-64 : ∀ w → bits w ≤ 64
bits-64 W1  = m≤m+n 1 63
bits-64 W8  = m≤m+n 8 56
bits-64 W16 = m≤m+n 16 48
bits-64 W32 = m≤m+n 32 32
bits-64 W64 = ≤-refl

-- An offset within a word: below its width, and below 2^8.
off-< : ∀ o w W → o + bits w ≤ bits W → o < bits W
off-< o w W le = <-≤-trans (NP.m<m+n o (bits-pos w)) le

off-256 : ∀ o W → o < bits W → o < 2 ^ 8
off-256 o W lt = <-≤-trans lt (≤-trans (bits-64 W) (m≤m+n 64 192))

eqI-sound : ∀ a b → eqI a b ≡ true → a ≡ b
eqI-sound (+ m)     (+ n)     h = cong +_ (≡ᵇ⇒≡ m n (subst T (sym h) _))
eqI-sound -[1+ m ]  -[1+ n ]  h = cong -[1+_] (≡ᵇ⇒≡ m n (subst T (sym h) _))
eqI-sound (+ m)     -[1+ n ]  ()
eqI-sound -[1+ m ]  (+ n)     ()

-- What lookupOff finds is a part at that offset.
lookupOff-if : ∀ o k p ps q (b : Bool) → eqI o k ≡ b
             → (lookupOff o ps ≡ HM.Just q → In (o HT., q) ps)
             → (if b then HM.Just p else lookupOff o ps) ≡ HM.Just q → In (o HT., q) ((k HT., p) ∷ ps)
lookupOff-if o k p ps q true  e ih refl = subst (λ z → In (o HT., p) ((z HT., p) ∷ ps)) (eqI-sound o k e) in-here
lookupOff-if o k p ps q false e ih h    = in-there (ih h)

lookupOff-in : ∀ o ps q → lookupOff o ps ≡ HM.Just q → In (o HT., q) ps
lookupOff-in o []                 q ()
lookupOff-in o ((k HT., p) ∷ ps) q h = lookupOff-if o k p ps q (eqI o k) refl (lookupOff-in o ps q) h

divI-lt : ∀ n d → (h : 0 < d) → divI (+ n) (+ d) ≡ + ((n / d) ⦃ ℕ.>-nonZero h ⦄)
divI-lt n (suc m) h = refl

-- A constant's bits from o: those of the constant divided by 2^o.
divI-pow : ∀ n o → divI (+ n) (pow2 (+ o)) ≡ + shiftRℕ n o
divI-pow n o = divI-lt n (2 ^ o) (m^n>0 2 o)

-- ---------------------------------------------------------------------------
-- Its width

bin-bw : ∀ op a b → bitwise (Bin op a b) ≡ true → bitwise a ≡ true × bitwise b ≡ true
bin-bw op a b h = &&-T {bitwise a} {bitwise b} (proj₂ (&&-T {isLogic op} {bitwise a && bitwise b} h))

partRest-t : ∀ {u} w o e → e ∶ u → partRest w o e ∶ w
partRest-t w o e te = resize-t w _ (ifT (eqI o (+ 0)) (λ _ → te) (tShift te (cnst-t W8 o)))

partReg-t : ∀ cfg w o r m → partReg cfg w o r m ∶ w
partReg-t cfg w o r (HM.Just p) = ifT (eqW (regW p) w) (λ h → subst (RegE p ∶_) (eqW-sound (regW p) w h) tReg) (partRest-t w o (RegE r) tReg)
partReg-t cfg w o r HM.Nothing  = partRest-t w o (RegE r) tReg

partOf-t : ∀ cfg {W} e w o → bitwise e ≡ true → e ∶ W → partOf cfg w o e ∶ w
partOf-t cfg (Const _ k)  w o h (tConst _) = cnst-t w (divI k (pow2 o))
partOf-t cfg (RegE r)     w o h tReg = partReg-t cfg w o r (lookupOff o (partsAt cfg r))
partOf-t cfg (Bin op a b) w o h (tBin ta tb) =
  tBin (partOf-t cfg a w o (proj₁ (bin-bw op a b h)) ta) (partOf-t cfg b w o (proj₂ (bin-bw op a b h)) tb)
partOf-t cfg (Un op a)    w o h (tUn ta) = tUn (partOf-t cfg a w o (proj₂ (&&-T {isInv op} {bitwise a} h)) ta)
partOf-t cfg (MemE _ _)    w o () _
partOf-t cfg (Shift _ _ _) w o () _
partOf-t cfg (Rel _ _ _)   w o () _
partOf-t cfg (Logic _ _ _) w o () _
partOf-t cfg (Not _)       w o () _
partOf-t cfg (ZExt _ _)    w o () _
partOf-t cfg (SExt _ _)    w o () _
partOf-t cfg (Trunc _ _)   w o () _
partOf-t cfg (Sel _ _ _)   w o () _
partOf-t cfg (Unk _ _)     w o () _

-- ---------------------------------------------------------------------------
-- Its value

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

shr-lt : ∀ W x k → (k ℕ.<ᵇ W) ≡ true → shr W x k ≡ shiftRℕ x k
shr-lt W x k h = cong (λ b → Data.Bool.Base.if b then shiftRℕ x k else 0) h

lt-ᵇ : ∀ {k W} → k < W → (k ℕ.<ᵇ W) ≡ true
lt-ᵇ {k} {W} lt = T-≡ (NP.<⇒<ᵇ lt)

module Value (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (σ : St) (FL : FloatLaws (mach F σ)) where
  open Meaning (mach F σ)
  open RegFile RF
  open VW (mach F σ) FL using (resize-ok)

  cnst-eval : ∀ w z → eval (cnst w z) ≡ just (mod2 (bits w) z)
  cnst-eval w z = cong just (trans (cong (mod2 (bits w)) (mod2I-okW w z)) (mod2-mod2 (bits w) z))

  shift-eval : ∀ {W} e k v → e ∶ W → eval e ≡ just v → suc k < bits W
             → eval (Shift Shr e (cnst W8 (+ suc k))) ≡ just (shiftRℕ v (suc k))
  shift-eval {W} e k v te ev lt =
    trans (cong₂ (λ p q → p >>= λ x → map (shOp Shr (bits (widthOf e)) x) q) ev
                 (trans (cnst-eval W8 (+ suc k)) (cong just (mod2-id 8 (off-256 (suc k) W lt)))))
          (cong just (shr-lt (bits (widthOf e)) v (suc k)
                        (lt-ᵇ (subst (λ u → suc k < bits u) (sym (widthOf-sound te)) lt))))

  rest-ok : ∀ {W} e w o v → e ∶ W → eval e ≡ just v → o + bits w ≤ bits W
          → eval (partRest w (+ o) e) ≡ just (slice o (bits w) v)
  rest-ok e w zero    v te ev le =
    trans (resize-ok w e te ev) (cong (λ z → just (mod2 (bits w) (+ z))) (sym (n/1≡n v)))
  rest-ok {W} e w (suc k) v te ev le =
    resize-ok w (Shift Shr e (cnst W8 (+ suc k))) (tShift te (cnst-t W8 (+ suc k))) (shift-eval e k v te ev (off-< (suc k) w W le))

  reg-just : ∀ r w o p (b : Bool) → eqW (regW p) w ≡ b → In (+ o HT., p) (partsAt cfg r)
           → o + bits w ≤ bits (regW r) → Ok (regs σ)
           → eval (if b then RegE p else partRest w (+ o) (RegE r)) ≡ just (slice o (bits w) (mod2 (bits (regW r)) (regs σ (regName r))))
  reg-just r w o p true  e i le ok =
    trans (cong just (part-read (regs σ) r o p ok i (subst (λ u → o + bits u ≤ bits (regW r)) (sym (eqW-sound (regW p) w e)) le)))
          (cong (λ u → just (slice o (bits u) (mod2 (bits (regW r)) (regs σ (regName r))))) (eqW-sound (regW p) w e))
  reg-just r w o p false e i le ok = rest-ok (RegE r) w o _ tReg refl le

  reg-ok : ∀ r w o m → lookupOff (+ o) (partsAt cfg r) ≡ m → o + bits w ≤ bits (regW r) → Ok (regs σ)
         → eval (partReg cfg w (+ o) r m) ≡ just (slice o (bits w) (mod2 (bits (regW r)) (regs σ (regName r))))
  reg-ok r w o (HM.Just p) l le ok = reg-just r w o p (eqW (regW p) w) refl (lookupOff-in (+ o) (partsAt cfg r) p l) le ok
  reg-ok r w o HM.Nothing  l le ok = rest-ok (RegE r) w o _ tReg refl le

  const-ok : ∀ W w o n → n < 2 ^ bits W
           → eval (partOf cfg w (+ o) (Const W (+ n))) ≡ just (slice o (bits w) (mod2 (bits W) (+ n)))
  const-ok W w o n lt =
    trans (cnst-eval w (divI (+ n) (pow2 (+ o))))
          (cong just (trans (cong (mod2 (bits w)) (divI-pow n o)) (cong (slice o (bits w)) (sym (mod2-id (bits W) lt)))))

  -- and, or, xor: the operation on the parts
  bin-gen : ∀ op (f : ℕ → ℕ → ℕ → ℕ) → (∀ W x y → binOp op W x y ≡ just (f W x y))
          → (∀ o w W x y → o + w ≤ W → slice o w (f W x y) ≡ f w (slice o w x) (slice o w y))
          → ∀ {W} a b w o x y → a ∶ W → partOf cfg w (+ o) a ∶ w → o + bits w ≤ bits W
          → eval (partOf cfg w (+ o) a) ≡ just (slice o (bits w) x) → eval (partOf cfg w (+ o) b) ≡ just (slice o (bits w) y)
          → eval (Bin op (partOf cfg w (+ o) a) (partOf cfg w (+ o) b)) ≡ just (slice o (bits w) (f (bits (widthOf a)) x y))
  bin-gen op f fop law {W} a b w o x y ta tpa le ea eb =
    trans (cong₂ (λ p q → p >>= λ x′ → q >>= λ y′ → binOp op (bits (widthOf (partOf cfg w (+ o) a))) x′ y′) ea eb)
      (trans (fop _ (slice o (bits w) x) (slice o (bits w) y))
        (cong just (trans (cong (λ u → f (bits u) (slice o (bits w) x) (slice o (bits w) y)) (widthOf-sound tpa))
                     (trans (sym (law o (bits w) (bits W) x y le))
                            (cong (λ u → slice o (bits w) (f (bits u) x y)) (sym (widthOf-sound ta)))))))

  -- The value of a Bin, taken apart.
  record BinV (op : BinOp) (a b : Expr) (v : ℕ) : Set where
    constructor binv
    field
      bx : ℕ
      by : ℕ
      bea : eval a ≡ just bx
      beb : eval b ≡ just by
      bop : binOp op (bits (widthOf a)) bx by ≡ just v

  bin-v″ : ∀ op a b v x → eval a ≡ just x → (∃[ y ] (eval b ≡ just y × binOp op (bits (widthOf a)) x y ≡ just v)) → BinV op a b v
  bin-v″ op a b v x ea (y , eb , r) = binv x y ea eb r

  bin-v′ : ∀ op a b v → (∃[ x ] (eval a ≡ just x × (eval b >>= λ y → binOp op (bits (widthOf a)) x y) ≡ just v)) → BinV op a b v
  bin-v′ op a b v (x , ea , r) = bin-v″ op a b v x ea (bind-just (eval b) _ r)

  bin-v : ∀ op a b v → eval (Bin op a b) ≡ just v → BinV op a b v
  bin-v op a b v h = bin-v′ op a b v (bind-just (eval a) _ h)

  mutual
    partOf-ok : ∀ {W} e w o v → bitwise e ≡ true → e ∶ W → o + bits w ≤ bits W → Ok (regs σ) → eval e ≡ just v
              → eval (partOf cfg w (+ o) e) ≡ just (slice o (bits w) v)
    partOf-ok (Const W (+ n)) w o _ h (tConst lt) le ok refl = const-ok W w o n lt
    partOf-ok (RegE r)        w o _ h tReg        le ok refl = reg-ok r w o (lookupOff (+ o) (partsAt cfg r)) refl le ok
    partOf-ok (Bin op a b)    w o v h (tBin ta tb) le ok ev = bin-case op a b w o v h ta tb le ok (bin-v op a b v ev)
    partOf-ok (Un op a)       w o v h (tUn ta)     le ok ev = un-case op a w o v h ta le ok (bind-just (eval a) _ ev)
    partOf-ok (MemE _ _)    w o v () _ _ _ _
    partOf-ok (Shift _ _ _) w o v () _ _ _ _
    partOf-ok (Rel _ _ _)   w o v () _ _ _ _
    partOf-ok (Logic _ _ _) w o v () _ _ _ _
    partOf-ok (Not _)       w o v () _ _ _ _
    partOf-ok (ZExt _ _)    w o v () _ _ _ _
    partOf-ok (SExt _ _)    w o v () _ _ _ _
    partOf-ok (Trunc _ _)   w o v () _ _ _ _
    partOf-ok (Sel _ _ _)   w o v () _ _ _ _
    partOf-ok (Unk _ _)     w o v () _ _ _ _

    bin-case : ∀ {W} op a b w o v → bitwise (Bin op a b) ≡ true → a ∶ W → b ∶ W → o + bits w ≤ bits W → Ok (regs σ)
             → BinV op a b v → eval (partOf cfg w (+ o) (Bin op a b)) ≡ just (slice o (bits w) v)
    bin-case And a b w o v h ta tb le ok (binv x y ea eb refl) =
      bin-gen And and (λ _ _ _ → refl) and-slice a b w o x y ta (partOf-t cfg a w (+ o) (proj₁ (bin-bw And a b h)) ta) le
        (partOf-ok a w o x (proj₁ (bin-bw And a b h)) ta le ok ea) (partOf-ok b w o y (proj₂ (bin-bw And a b h)) tb le ok eb)
    bin-case Or a b w o v h ta tb le ok (binv x y ea eb refl) =
      bin-gen Or or (λ _ _ _ → refl) or-slice a b w o x y ta (partOf-t cfg a w (+ o) (proj₁ (bin-bw Or a b h)) ta) le
        (partOf-ok a w o x (proj₁ (bin-bw Or a b h)) ta le ok ea) (partOf-ok b w o y (proj₂ (bin-bw Or a b h)) tb le ok eb)
    bin-case Xor a b w o v h ta tb le ok (binv x y ea eb refl) =
      bin-gen Xor xor (λ _ _ _ → refl) xor-slice a b w o x y ta (partOf-t cfg a w (+ o) (proj₁ (bin-bw Xor a b h)) ta) le
        (partOf-ok a w o x (proj₁ (bin-bw Xor a b h)) ta le ok ea) (partOf-ok b w o y (proj₂ (bin-bw Xor a b h)) tb le ok eb)
    bin-case Add    a b w o v () _ _ _ _ _
    bin-case Sub    a b w o v () _ _ _ _ _
    bin-case Mul    a b w o v () _ _ _ _ _
    bin-case UDiv   a b w o v () _ _ _ _ _
    bin-case UMod   a b w o v () _ _ _ _ _
    bin-case SDiv   a b w o v () _ _ _ _ _
    bin-case SMod   a b w o v () _ _ _ _ _
    bin-case UMulHi a b w o v () _ _ _ _ _
    bin-case SMulHi a b w o v () _ _ _ _ _
    bin-case (Fp _) a b w o v () _ _ _ _ _

    un-case : ∀ {W} op a w o v → bitwise (Un op a) ≡ true → a ∶ W → o + bits w ≤ bits W → Ok (regs σ)
            → (∃[ x ] (eval a ≡ just x × unOp op (bits (widthOf a)) x ≡ just v))
            → eval (partOf cfg w (+ o) (Un op a)) ≡ just (slice o (bits w) v)
    un-case {W} Inv a w o v h ta le ok (x , ea , refl) =
      trans (cong (λ p → p >>= unOp Inv (bits (widthOf (partOf cfg w (+ o) a)))) (partOf-ok a w o x h ta le ok ea))
        (cong just (trans (cong (λ u → inv (bits u) (slice o (bits w) x)) (widthOf-sound (partOf-t cfg a w (+ o) h ta)))
                     (trans (sym (inv-slice o (bits w) (bits W) x le (range (mach F σ) ta ea)))
                            (cong (λ u → slice o (bits w) (inv (bits u) x)) (sym (widthOf-sound ta))))))
    un-case Neg      a w o v () _ _ _ _
    un-case Popcnt   a w o v () _ _ _ _
    un-case Ctz      a w o v () _ _ _ _
    un-case Clz      a w o v () _ _ _ _
    un-case Sat32    a w o v () _ _ _ _
    un-case (FpTo _) a w o v () _ _ _ _

-- ---------------------------------------------------------------------------
-- What usedParts checked, where it wrote parts

record UsedFacts (cfg : LiveCfg) (r : Reg) (e : Expr) (L : NameSet) (ss : List Stmt) : Set where
  constructor used-facts
  field
    u-bw : bitwise e ≡ true
    u-ok : partsOK cfg r e L (neededParts cfg r L) ≡ true
    u-ss : ss ≡ map′ (partStmt cfg e) (neededParts cfg r L)

||-F : ∀ {a b : Bool} → (a || b) ≡ false → a ≡ false × b ≡ false
||-F {false} {false} _ = refl , refl

not-F : ∀ {a : Bool} → not a ≡ false → a ≡ true
not-F {true} _ = refl

used-by : ∀ cfg r e L ss (b : Bool)
        → (null (neededParts cfg r L) || length (neededParts cfg r L) == length (partsAt cfg r) || not (bitwise e)
           || not (partsOK cfg r e L (neededParts cfg r L))) ≡ b
        → (if b then HM.Nothing else HM.Just (map′ (partStmt cfg e) (neededParts cfg r L))) ≡ HM.Just ss
        → UsedFacts cfg r e L ss
used-by cfg r e L ss false c refl =
  used-facts (not-F (proj₁ (||-F {not (bitwise e)} (proj₂ (||-F {length (neededParts cfg r L) == length (partsAt cfg r)}
                                                     (proj₂ (||-F {null (neededParts cfg r L)} c)))))))
             (not-F (proj₂ (||-F {not (bitwise e)} (proj₂ (||-F {length (neededParts cfg r L) == length (partsAt cfg r)}
                                                     (proj₂ (||-F {null (neededParts cfg r L)} c)))))))
             refl

used-of : ∀ cfg r e L ss → usedParts cfg r e L ≡ HM.Just ss → UsedFacts cfg r e L ss
used-of cfg r e L ss h =
  used-by cfg r e L ss (null (neededParts cfg r L) || length (neededParts cfg r L) == length (partsAt cfg r) || not (bitwise e)
                        || not (partsOK cfg r e L (neededParts cfg r L))) refl h
