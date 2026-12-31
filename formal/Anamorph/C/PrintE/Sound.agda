-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right (plan 0.16, section 4, C6b): what
-- Anamorph.C.PrintE prints of a typed expression of width n is, where the
-- C variables hold the registers' values, a C expression with no undefined
-- behaviour whose number modulo 2^n is the IR's value, within the bound
-- the printer gives it. Built up piece by piece; first the literals.
module Anamorph.C.PrintE.Sound where


open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_; not)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _∸_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Data.Nat.Properties using (<⇒<ᵇ; ≤ᵇ⇒≤; ≤⇒≤ᵇ; ^-monoʳ-≤; <-≤-trans; ≮⇒≥; m<n⇒0<n∸m; ∸-monoʳ-≤; m+n∸m≡n; +-identityʳ; ≤-trans; ≤-reflexive; <⇒≤; ≤-refl; n≤1+n; ≤-antisym)
open import Data.Integer.Properties using (m-n≡m⊖n; ⊖-<)
open import Data.Empty using (⊥-elim)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; m/n≤m; m%n≤m; _%_)
open import Data.Integer.Properties using (+◃n≡+n)
open import Data.Integer.Base using (_◃_)
import Data.Sign.Base as Sign
open import Data.Nat.Properties using (≤-<-trans; <ᵇ⇒<)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Syntax using (CTy; Ty) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; prom; cast; common; result; CEnv; var; load; addr; module Sem; shvOf)
open import Anamorph.Word using (mod2; signed; modulus; andN; trunc; sext; inv; shiftRℕ; shiftRℤ; tdiv; tmod; sdivOf; sdiv; smod; bitLen; sat32; umulhi; smulhi)
open import Data.Nat.Base using (_/_)
open import Data.Nat.Properties using (m^n≢0; m^n>0)
import Data.Nat.Properties as ℕP
open import Anamorph.Word.BitLaws using (mod2-andN)
open import Anamorph.Word.Laws using (mod2-id; mod2-signed; signed-small; mod2-<; mod2-mod2ℤ)
open import Anamorph.C.PrintE.Sound.Arith using (n<2^n)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Halves using (shift-0)
open import Anamorph.Word.Arith using (mod2-mod2; mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.C.IntLaws using (num-conv; ∧-l; ∧-r; lt-T; le-T)
open import Anamorph.C.PrintE using (litTy; constP; wBits; cBits; P; MkP; pe; pt; pneg; pw; promote; regP; PCfg; MkPCfg; commonTy; exactP; cTyW)
open import Anamorph.C.Syntax using (EVar; EGlob; EPVar; EPAt; EPIx; EIx; ECast; EBin; EUn; ESel; COp; CAnd; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; CDiv; CMod; CE; CUop; CSat; CMulHi; CShv)
open import Anamorph.IR.Expr using (Reg; MkReg)
open import Anamorph.C.Syntax using (ELit; ELoad)
open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI.Model using (modI-pos; pow2-pos)
open import Anamorph.Prim using (modI; pow2; leI; eqI; bitLenI)

open import Anamorph.C.PrintE.Sound.Base

-- ---------------------------------------------------------------------------
-- What a printed expression means (int of suc j bits, the variables ρ)

-- (the bound a printed expression's number is within: not negative and
-- below 2^w, or a signed number of w bits)
Bound : Bool → ℤ → ℤ → Set
Bound b w z = fits (Ty b w) z ≡ true

module Meaning (j : ℕ) (ρ : CEnv) where
  module CS = Sem (suc j) ρ

  -- p prints a value v of n bits: its type is C's, it is defined, its
  -- number is v modulo 2^n, within its bound.
  record Ok (n v : ℕ) (p : P) : Set where
    constructor ok
    field
      okTy  : CS.tyOf (pe p) ≡ pt p
      okX   : ℕ
      okEv  : CS.eval (pe p) ≡ just okX
      okLow : mod2 n (num (pt p) okX) ≡ v
      okBnd : Bound (pneg p) (pw p) (num (pt p) okX)
      okSh  : Shape (pt p)
      okPos : Σ ℕ (λ k → pw p ≡ + k)
      okXlt : okX < 2 ^ ℤ.∣ tbits (pt p) ∣

  -- A literal of a value of w bits.
  lit-ok : ∀ w n → (h : n < 2 ^ bits w) →
           Ok (bits w) n (MkP (ELit (+ n) (litTy (+ suc j) (+ n))) (litTy (+ suc j) (+ n)) false (bitLenI (+ n)))
  lit-ok w n h = ok refl (conv (litTy (+ suc j) (+ n)) (+ n)) refl
                    (trans (cong (mod2 (bits w)) (litNum j n (below64 w n h))) (mod2-id (bits w) h))
                    (trans (cong (fits (Ty false (+ bitLen n))) (litNum j n (below64 w n h))) (ufitsB (bitLen n) n (bitLen-< n)))
                    (lit-sh j n) (bitLen n , refl) (mod2-< ℤ.∣ tbits (litTy (+ suc j) (+ n)) ∣ (+ n))

  -- So a typed constant (the IR's value of Const w (+ n) is n).
  const-ok : ∀ w n → (h : n < 2 ^ bits w) → Ok (bits w) n (constP (+ suc j) w (+ n))
  const-ok w n h = subst (λ z → Ok (bits w) n (MkP (ELit z (litTy (+ suc j) z)) (litTy (+ suc j) z) false (bitLenI z)))
                         (sym (modW w n h)) (lit-ok w n h)

  -- (the variable's pattern at its width is u)
  xeq : ∀ nm m u → var ρ nm ≡ u → u < 2 ^ suc m → mod2 (suc m) (+ var ρ nm) ≡ u
  xeq nm m u e h = trans (cong (λ v → mod2 (suc m) (+ v)) e) (mod2-id (suc m) h)

  -- A pattern V read as a type of suc m bits, whose low bits are u: read,
  -- promoted, it is the type's number of u.
  vnum : ∀ s m V u → mod2 (suc m) (+ V) ≡ u → u < 2 ^ suc m →
         num (prom (suc j) (Ty s (+ suc m))) (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ V)))
         ≡ num (Ty s (+ suc m)) u
  vnum s m V u x h =
    trans (promNum j s m (num (Ty s (+ suc m)) (mod2 (suc m) (+ V)))
                   (num-fits s m (mod2 (suc m) (+ V)) (subst (_< 2 ^ suc m) (sym x) h)))
          (cong (num (Ty s (+ suc m))) x)

  -- So what reads such a pattern (a variable, an object in memory),
  -- printed with a value fact and a bound.
  okSrc : ∀ (ce : CE) s m V u n u2 neg w2 → CS.tyOf ce ≡ prom (suc j) (Ty s (+ suc m)) →
          CS.eval ce ≡ just (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ V))) →
          mod2 (suc m) (+ V) ≡ u → u < 2 ^ suc m →
          mod2 n (num (Ty s (+ suc m)) u) ≡ u2 → Bound neg (+ w2) (num (Ty s (+ suc m)) u) →
          Ok n u2 (MkP ce (promote (+ suc j) (Ty s (+ suc m))) neg (+ w2))
  okSrc ce s m V u n u2 neg w2 ty ev x h low bnd =
    ok (trans ty (sym (promote-eq j s (suc m)))) (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ V))) ev
       (trans (cong (λ T → mod2 n (num T (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ V))))) (promote-eq j s (suc m)))
              (trans (cong (mod2 n) (vnum s m V u x h)) low))
       (trans (cong (λ T → fits (Ty neg (+ w2)) (num T (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ V))))) (promote-eq j s (suc m)))
              (trans (cong (fits (Ty neg (+ w2))) (vnum s m V u x h)) bnd))
       (promote-sh j s m) (w2 , refl)
       (subst (λ U → cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ V)) < 2 ^ ℤ.∣ tbits U ∣)
              (sym (promote-eq j s (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (Ty s (+ suc m))) ∣ (num (Ty s (+ suc m)) (mod2 (suc m) (+ V)))))

  okVar : ∀ nm s m u n u2 neg w2 → var ρ nm ≡ u → u < 2 ^ suc m →
          mod2 n (num (Ty s (+ suc m)) u) ≡ u2 → Bound neg (+ w2) (num (Ty s (+ suc m)) u) →
          Ok n u2 (MkP (EVar nm (Ty s (+ suc m))) (promote (+ suc j) (Ty s (+ suc m))) neg (+ w2))
  okVar nm s m u n u2 neg w2 e h = okSrc (EVar nm (Ty s (+ suc m))) s m (var ρ nm) u n u2 neg w2 refl refl (xeq nm m u e h) h

  -- An object in memory, by its name, whose low suc m bits are u: of its
  -- signed type (it reads negative), or its unsigned one.
  globS : ∀ nm m u → mod2 (suc m) (+ load ρ (suc m) (addr ρ nm)) ≡ u → u < 2 ^ suc m →
          Ok (suc m) u (MkP (EGlob nm (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m))
  globS nm m u x h =
    okSrc (EGlob nm (Ty true (+ suc m))) true m (load ρ (suc m) (addr ρ nm)) u (suc m) u true (suc m) refl refl x h
          (trans (mod2-signed {suc m} {suc m} ≤-refl u) (mod2-id (suc m) h)) (signed-fits m u h)

  globU : ∀ nm m u → mod2 (suc m) (+ load ρ (suc m) (addr ρ nm)) ≡ u → u < 2 ^ suc m →
          Ok (suc m) u (MkP (EGlob nm (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  globU nm m u x h =
    okSrc (EGlob nm (Ty false (+ suc m))) false m (load ρ (suc m) (addr ρ nm)) u (suc m) u false (suc m) refl refl x h
          (mod2-id (suc m) h) (ufitsB (suc m) u h)

  -- A load through a pointer variable at an offset, whose low suc m bits
  -- are u: read as what the variable points at, of its signed type (it
  -- reads negative) or its unsigned one.
  atV : ∀ b nm aw o s m u → mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ o))) ≡ u → u < 2 ^ suc m →
        Ok (suc m) u (HP.if b then MkP (EPAt nm aw o s (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                      else MkP (EPAt nm aw o s (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  atV true  nm aw o s m u x h =
    okSrc (EPAt nm aw o s (Ty true (+ suc m))) true m (load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ o))) u (suc m) u true (suc m) refl refl x h
          (trans (mod2-signed {suc m} {suc m} ≤-refl u) (mod2-id (suc m) h)) (signed-fits m u h)
  atV false nm aw o s m u x h =
    okSrc (EPAt nm aw o s (Ty false (+ suc m))) false m (load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ o))) u (suc m) u false (suc m) refl refl x h
          (mod2-id (suc m) h) (ufitsB (suc m) u h)

  -- An indexed load at a fixed address, the index evaluating to vi, whose
  -- low suc m bits are u: of the signed type or the unsigned one.
  ixV : ∀ b nm aw i sc o s m u vi → CS.eval i ≡ just vi →
        mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf i) vi))) ≡ u → u < 2 ^ suc m →
        Ok (suc m) u (HP.if b then MkP (EIx nm aw i sc o s (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                      else MkP (EIx nm aw i sc o s (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  ixV true  nm aw i sc o s m u vi ei x h =
    okSrc (EIx nm aw i sc o s (Ty true (+ suc m))) true m (load ρ (suc m) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf i) vi)))
          u (suc m) u true (suc m) refl
          (cong (λ z → z >>= λ v → just (cast (prom (suc j) (Ty true (+ suc m))) (Ty true (+ suc m))
                         (mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf i) v)))))) ei)
          x h (trans (mod2-signed {suc m} {suc m} ≤-refl u) (mod2-id (suc m) h)) (signed-fits m u h)
  ixV false nm aw i sc o s m u vi ei x h =
    okSrc (EIx nm aw i sc o s (Ty false (+ suc m))) false m (load ρ (suc m) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf i) vi)))
          u (suc m) u false (suc m) refl
          (cong (λ z → z >>= λ v → just (cast (prom (suc j) (Ty false (+ suc m))) (Ty false (+ suc m))
                         (mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf i) v)))))) ei)
          x h (mod2-id (suc m) h) (ufitsB (suc m) u h)

  -- A load through a pointer variable at an index evaluating to vi, whose
  -- low suc m bits are u: of the signed type or the unsigned one.
  pixV : ∀ b nm aw i sc m u vi → CS.eval i ≡ just vi →
        mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf i) vi))) ≡ u → u < 2 ^ suc m →
        Ok (suc m) u (HP.if b then MkP (EPIx nm aw i sc (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                      else MkP (EPIx nm aw i sc (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  pixV true  nm aw i sc m u vi ei x h =
    okSrc (EPIx nm aw i sc (Ty true (+ suc m))) true m (load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf i) vi)))
          u (suc m) u true (suc m) refl
          (cong (λ z → z >>= λ v → just (cast (prom (suc j) (Ty true (+ suc m))) (Ty true (+ suc m))
                         (mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf i) v)))))) ei)
          x h (trans (mod2-signed {suc m} {suc m} ≤-refl u) (mod2-id (suc m) h)) (signed-fits m u h)
  pixV false nm aw i sc m u vi ei x h =
    okSrc (EPIx nm aw i sc (Ty false (+ suc m))) false m (load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf i) vi)))
          u (suc m) u false (suc m) refl
          (cong (λ z → z >>= λ v → just (cast (prom (suc j) (Ty false (+ suc m))) (Ty false (+ suc m))
                         (mod2 (suc m) (+ load ρ (suc m) (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf i) v)))))) ei)
          x h (mod2-id (suc m) h) (ufitsB (suc m) u h)

  -- (literal orders)
  le : ∀ a b → T (a ℕ.≤ᵇ b) → a ℕ.≤ b
  le a b t = ≤ᵇ⇒≤ a b t

  -- A register, its variable holding its value u: by its sign and width.
  regB : ∀ b w nm u → var ρ nm ≡ u → u < 2 ^ bits w →
         Ok (bits w) u (regP (MkPCfg (+ suc j) (λ _ → b) (λ _ _ → HM.Nothing) (λ _ → false) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ → false) (λ _ → HM.Nothing) (λ x → x) (λ _ → HM.Nothing) (λ _ _ → HM.Nothing) (λ _ → + 0)) (MkReg nm w))
  regB true  W1  nm u e h = okVar nm true 7 u 1 u false 1 e (up h (le 1 8 tt))
                              (trans (cong (mod2 1) (signed-small 8 u (up h (le 1 7 tt)))) (mod2-id 1 h))
                              (trans (cong (fits (Ty false (+ 1))) (signed-small 8 u (up h (le 1 7 tt)))) (ufits W1 u h))
  regB true  W8  nm u e h = okVar nm true 7  u 8  u true 8  e h (trans (mod2-signed {8} {8} ≤-refl u) (mod2-id 8 h))  (signed-fits 7 u h)
  regB true  W16 nm u e h = okVar nm true 15 u 16 u true 16 e h (trans (mod2-signed {16} {16} ≤-refl u) (mod2-id 16 h)) (signed-fits 15 u h)
  regB true  W32 nm u e h = okVar nm true 31 u 32 u true 32 e h (trans (mod2-signed {32} {32} ≤-refl u) (mod2-id 32 h)) (signed-fits 31 u h)
  regB true  W64 nm u e h = okVar nm true 63 u 64 u true 64 e h (trans (mod2-signed {64} {64} ≤-refl u) (mod2-id 64 h)) (signed-fits 63 u h)
  regB false W1  nm u e h = okVar nm false 7  u 1  u false 1  e (up h (le 1 8 tt)) (mod2-id 1 h)  (ufits W1 u h)
  regB false W8  nm u e h = okVar nm false 7  u 8  u false 8  e h (mod2-id 8 h)  (ufits W8 u h)
  regB false W16 nm u e h = okVar nm false 15 u 16 u false 16 e h (mod2-id 16 h) (ufits W16 u h)
  regB false W32 nm u e h = okVar nm false 31 u 32 u false 32 e h (mod2-id 32 h) (ufits W32 u h)
  regB false W64 nm u e h = okVar nm false 63 u 64 u false 64 e h (mod2-id 64 h) (ufits W64 u h)

  -- A register whose variable is declared a pointer: the unsigned number
  -- of the address it holds.
  ptrV : ∀ nm m u n → var ρ nm ≡ u → u < 2 ^ suc m → u < 2 ^ n →
         Ok n u (MkP (EPVar nm (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ n))
  ptrV nm m u n e h hn =
    okSrc (EPVar nm (Ty false (+ suc m))) false m (var ρ nm) u n u false n refl refl (xeq nm m u e h) h
          (mod2-id n hn) (ufitsB n u hn)

  ptrB : ∀ b w nm u → var ρ nm ≡ u → u < 2 ^ bits w →
         Ok (bits w) u (regP (MkPCfg (+ suc j) (λ _ → b) (λ _ _ → HM.Nothing) (λ _ → true) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ → false) (λ _ → HM.Nothing) (λ x → x) (λ _ → HM.Nothing) (λ _ _ → HM.Nothing) (λ _ → + 0)) (MkReg nm w))
  ptrB b W1  nm u e h = ptrV nm 7  u 1  e (up h (le 1 8 tt)) h
  ptrB b W8  nm u e h = ptrV nm 7  u 8  e h h
  ptrB b W16 nm u e h = ptrV nm 15 u 16 e h h
  ptrB b W32 nm u e h = ptrV nm 31 u 32 e h h
  ptrB b W64 nm u e h = ptrV nm 63 u 64 e h h

  regC : ∀ pt b w nm u → var ρ nm ≡ u → u < 2 ^ bits w →
         Ok (bits w) u (regP (MkPCfg (+ suc j) (λ _ → b) (λ _ _ → HM.Nothing) (λ _ → pt) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ → false) (λ _ → HM.Nothing) (λ x → x) (λ _ → HM.Nothing) (λ _ _ → HM.Nothing) (λ _ → + 0)) (MkReg nm w))
  regC true  b w nm u e h = ptrB b w nm u e h
  regC false b w nm u e h = regB b w nm u e h

  -- So any register whose variable holds its value (int of suc j bits).
  reg-ok : ∀ sg sy pt sa sas si sis sm se st fl ib vw nm w u → var ρ nm ≡ u → u < 2 ^ bits w →
           Ok (bits w) u (regP (MkPCfg (+ suc j) sg sy pt sa sas si sis sm se st fl ib vw) (MkReg nm w))
  reg-ok sg sy pt sa sas si sis sm se st fl ib vw nm w u e h = regC (pt nm) (sg nm) w nm u e h

  -- (the value p prints is below 2^n)
  ok-< : ∀ {n v p} → Ok n v p → v < 2 ^ n
  ok-< {n} {v} {p} o = subst (_< 2 ^ n) (Ok.okLow o) (mod2-< n (num (pt p) (Ok.okX o)))

  -- (the unsigned type of suc m bits)
  tU : ℕ → CTy
  tU m = Ty false (+ suc m)

  -- (converting p's value to it gives the value)
  inner : ∀ m v p (o : Ok (suc m) v p) → cast (tU m) (CS.tyOf (pe p)) (Ok.okX o) ≡ v
  inner m v p o = trans (cong (λ T → conv (tU m) (num T (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

  castX : ∀ m p {v} → Ok (suc m) v p → ℕ
  castX m p o = cast (prom (suc j) (tU m)) (tU m) (cast (tU m) (CS.tyOf (pe p)) (Ok.okX o))

  numX : ∀ m v p (o : Ok (suc m) v p) → num (promote (+ suc j) (tU m)) (castX m p o) ≡ + v
  numX m v p o =
    trans (cong (λ T → num T (castX m p o)) (promote-eq j false (suc m)))
          (trans (cong (λ y → num (prom (suc j) (tU m)) (conv (prom (suc j) (tU m)) (+ y))) (inner m v p o))
                 (promNum j false m (+ v) (T-true (v ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ (ok-< o)))))

  -- Converted to the unsigned type of its width (suc m bits): the value
  -- itself, not negative and below 2^(suc m).
  castU-ok : ∀ m v p → Ok (suc m) v p →
             Ok (suc m) v (MkP (ECast (tU m) (pe p)) (promote (+ suc j) (tU m)) false (+ suc m))
  castU-ok m v p o =
    ok (sym (promote-eq j false (suc m))) (castX m p o)
       (cong (λ q → q >>= λ x → just (cast (prom (suc j) (tU m)) (tU m) (cast (tU m) (CS.tyOf (pe p)) x))) (Ok.okEv o))
       (trans (cong (mod2 (suc m)) (numX m v p o)) (mod2-id (suc m) (ok-< o)))
       (trans (cong (fits (Ty false (+ suc m))) (numX m v p o)) (T-true (v ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ (ok-< o))))
       (promote-sh j false m) (suc m , refl)
       (subst (λ U → castX m p o < 2 ^ ℤ.∣ tbits U ∣) (sym (promote-eq j false (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (tU m)) ∣ (num (tU m) (cast (tU m) (CS.tyOf (pe p)) (Ok.okX o)))))

  -- (an unsigned bound, as the number it gives)
  ubound : ∀ w z → fits (Ty false w) z ≡ true → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ ℤ.∣ w ∣))
  ubound w (+ k)     h = k , refl , lt-T k (2 ^ ℤ.∣ w ∣) h
  ubound w -[1+ k ]  ()

  -- (a bound of fewer bits)
  widenU : ∀ {a n} z → a ℕ.≤ n → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ a)) → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ n))
  widenU z le (k , e , lt) = k , e , up lt le

  -- (that number, below 2^n, is the value)
  uval : ∀ n v z → mod2 n z ≡ v → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ n)) → z ≡ + v
  uval n v z low (k , refl , lt) = cong +_ (trans (sym (mod2-id n lt)) low)

  -- Where p's bound is unsigned and within n bits, its number is its value.
  exact-keep : ∀ {n v p} (o : Ok n v p) → pneg p ≡ false → ℤ.∣ pw p ∣ ℕ.≤ n → num (pt p) (Ok.okX o) ≡ + v
  exact-keep {n} {v} {p} o e lw =
    uval n v (num (pt p) (Ok.okX o)) (Ok.okLow o)
         (widenU (num (pt p) (Ok.okX o)) lw
                 (ubound (pw p) (num (pt p) (Ok.okX o)) (subst (λ b → Bound b (pw p) (num (pt p) (Ok.okX o))) e (Ok.okBnd o))))

  -- An operator computed in the unsigned type T of W bits (not promoted,
  -- its own common type), its result g of the two converted numbers.
  module ModG (cop : COp) (W : ℕ)
              (pT : prom (suc j) (Ty false (+ W)) ≡ Ty false (+ W))
              (cT : common (Ty false (+ W)) (Ty false (+ W)) ≡ Ty false (+ W))
              (eb : ∀ A B → CS.evalBin cop A B ≡ CS.both cop A B)
              (tb : CS.tyBin cop (Ty false (+ W)) (Ty false (+ W)) ≡ Ty false (+ W))
              (g : ℤ → ℤ → ℕ)
              (ar : ∀ x y → CS.arith cop (Ty false (+ W)) x y ≡ just (g x y))
              (wS : Shape (Ty false (+ W))) where

    TW : CTy
    TW = Ty false (+ W)

    yOf : ∀ p {n v} → Ok n v p → ℕ
    yOf p o = cast TW (CS.tyOf (pe p)) (Ok.okX o)

    F : CTy → ℕ → ℕ → Maybe ℕ
    F U ya yb = CS.arith cop (common U U) (num (common U U) (cast (common U U) U (cast U TW ya)))
                                          (num (common U U) (cast (common U U) U (cast U TW yb)))

    H : CTy → ℕ → ℕ → Maybe ℕ
    H C ya yb = CS.arith cop C (num C (cast C TW (cast TW TW ya))) (num C (cast C TW (cast TW TW yb)))

    X : ℕ → ℕ → ℕ
    X ya yb = g (num TW (cast TW TW (cast TW TW ya))) (num TW (cast TW TW (cast TW TW yb)))

    ev : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) →
         CS.eval (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) ≡ just (X (yOf a oa) (yOf b ob))
    ev a b oa ob =
      trans (eb (ECast TW (pe a)) (ECast TW (pe b)))
      (trans (cong₂ (λ ma mb → (ma >>= λ x → just (cast (prom (suc j) TW) TW (cast TW (CS.tyOf (pe a)) x))) >>= λ x2 →
                               (mb >>= λ y → just (cast (prom (suc j) TW) TW (cast TW (CS.tyOf (pe b)) y))) >>= λ y2 →
                               CS.arith cop (common (prom (suc j) TW) (prom (suc j) TW))
                                 (num (common (prom (suc j) TW) (prom (suc j) TW)) (cast (common (prom (suc j) TW) (prom (suc j) TW)) (prom (suc j) TW) x2))
                                 (num (common (prom (suc j) TW) (prom (suc j) TW)) (cast (common (prom (suc j) TW) (prom (suc j) TW)) (prom (suc j) TW) y2)))
                    (Ok.okEv oa) (Ok.okEv ob))
      (trans (cong (λ U → F U (yOf a oa) (yOf b ob)) pT)
      (trans (cong (λ C → H C (yOf a oa) (yOf b ob)) cT)
             (ar _ _))))

    -- (the operand's number, before the conversions, and its value)
    zOf : ∀ p {n v} → Ok n v p → ℤ
    zOf p o = num (CS.tyOf (pe p)) (Ok.okX o)

    zLow : ∀ p {n v} (o : Ok n v p) → mod2 n (zOf p o) ≡ v
    zLow p {n} o = trans (cong (λ U → mod2 n (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

    -- (the conversions to T twice are once)
    collapse : ∀ z → mod2 W (+ mod2 W (+ mod2 W z)) ≡ mod2 W z
    collapse z = trans (mod2-mod2 W (+ mod2 W z)) (mod2-mod2 W z)

    -- (+, -, *: g converts op's result)
    ok-op : ∀ (op : ℤ → ℤ → ℤ)
              (L : ∀ n a b → mod2 n (op (+ mod2 n a) b) ≡ mod2 n (op a b))
              (R : ∀ n a b → mod2 n (op a (+ mod2 n b)) ≡ mod2 n (op a b)) →
            (∀ x y → g x y ≡ conv TW (op x y)) →
            ∀ n va vb a b → n ℕ.≤ W → (oa : Ok n va a) (ob : Ok n vb b) →
            Ok n (mod2 n (op (+ va) (+ vb))) (MkP (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) TW false (+ W))
    ok-op op L R gq n va vb a b le oa ob =
      ok (trans (cong (λ U → CS.tyBin cop U U) pT) tb) (X (yOf a oa) (yOf b ob)) (ev a b oa ob)
         (trans (cong (λ z → mod2 n (+ z)) (gq _ _))
         (trans (cong₂ (λ u w → mod2 n (+ mod2 W (op (+ u) (+ w)))) (collapse (zOf a oa)) (collapse (zOf b ob)))
         (trans (cut2 op L R le (zOf a oa) (zOf b ob))
                (cong₂ (λ u w → mod2 n (op (+ u) (+ w))) (zLow a oa) (zLow b ob)))))
         (subst (λ z → fits (Ty false (+ W)) (+ z) ≡ true) (sym (gq _ _))
                (T-true (mod2 W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob))))) ℕ.<ᵇ 2 ^ W)
                        (<⇒<ᵇ (mod2-< W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob)))))))))
         wS (W , refl)
         (subst (_< 2 ^ W) (sym (gq _ _)) (mod2-< W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob)))))))

    -- (four conversions are one)
    collapse4 : ∀ z → mod2 W (+ mod2 W (+ mod2 W (+ mod2 W z))) ≡ mod2 W z
    collapse4 z = trans (mod2-mod2 W (+ mod2 W (+ mod2 W z))) (collapse z)

    -- (&, |, ^: g the operator of the converted patterns)
    ok-bit : ∀ (bop : ℕ → ℕ → ℕ)
               (S : ∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y)))
               (Bd : ∀ x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W) →
             (∀ x y → g x y ≡ bop (conv TW x) (conv TW y)) →
             ∀ n va vb a b → n ℕ.≤ W → (oa : Ok n va a) (ob : Ok n vb b) →
             Ok n (mod2 n (+ bop va vb)) (MkP (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) TW false (+ W))
    ok-bit bop S Bd gq n va vb a b le oa ob =
      ok (trans (cong (λ U → CS.tyBin cop U U) pT) tb) (X (yOf a oa) (yOf b ob)) (ev a b oa ob)
         (trans (cong (λ z → mod2 n (+ z)) (gq _ _))
         (trans (cong₂ (λ u w → mod2 n (+ bop u w)) (collapse4 (zOf a oa)) (collapse4 (zOf b ob)))
         (trans (bitCut bop S le (zOf a oa) (zOf b ob))
                (cong₂ (λ u w → mod2 n (+ bop u w)) (zLow a oa) (zLow b ob)))))
         (subst (λ z → fits (Ty false (+ W)) (+ z) ≡ true) (sym (gq _ _))
                (T-true _ (<⇒<ᵇ (Bd _ _ (mod2-< W (+ cast TW TW (cast TW TW (yOf a oa)))) (mod2-< W (+ cast TW TW (cast TW TW (yOf b ob))))))))
         wS (W , refl)
         (subst (_< 2 ^ W) (sym (gq _ _)) (Bd _ _ (mod2-< W (+ cast TW TW (cast TW TW (yOf a oa)))) (mod2-< W (+ cast TW TW (cast TW TW (yOf b ob))))))

  -- ---------------------------------------------------------------------------
  -- One bit: the value & 1 (int of two bits or more)

  INT : CTy
  INT = Ty true (+ suc j)

  -- (& 1 in a type C of suc k bits: the low bit of the left operand)
  and1-gen : 1 ℕ.≤ j → ∀ c k U xa →
             andN (conv (Ty c (+ suc k)) (num (Ty c (+ suc k)) (cast (Ty c (+ suc k)) U xa)))
                  (conv (Ty c (+ suc k)) (num (Ty c (+ suc k)) (cast (Ty c (+ suc k)) INT (conv INT (+ 1)))))
             ≡ mod2 1 (num U xa)
  and1-gen j1 c k U xa =
    trans (cong₂ andN (conv-num c k (mod2 (suc k) (num U xa)) (mod2-< (suc k) (num U xa)))
                      (trans (conv-num c k (cast (Ty c (+ suc k)) INT (conv INT (+ 1))) (mod2-< (suc k) (num INT (conv INT (+ 1)))))
                             (trans (cong (λ y → mod2 (suc k) (num INT y)) (mod2-id (suc j) (one< j)))
                                    (trans (cong (mod2 (suc k)) (signed-small (suc j) 1 (up {1} {1} (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) j1)))
                                           (mod2-id (suc k) (one< k))))))
          (trans (sym (mod2-andN 1 (mod2 (suc k) (num U xa))))
                 (mod2-mod2ℤ {1} {suc k} (ℕ.s≤s ℕ.z≤n) (num U xa)))

  -- (the printer's common type with int is C's)
  ctyEq : ∀ A → Shape A → commonTy A INT ≡ common A INT
  ctyEq .(Ty s (+ suc m)) (s , m , refl) = commonTy-eq s (suc m) true (suc j)

  -- (the operand's type has a shape)
  shTA : ∀ {n v} a (o : Ok n v a) → Shape (CS.tyOf (pe a))
  shTA a o = subst Shape (sym (Ok.okTy o)) (Ok.okSh o)

  AND1 : P → P
  AND1 a = MkP (EBin CAnd (pe a) (ELit (+ 1) INT)) (commonTy (pt a) INT) false (+ 1)

  x1 : ∀ {v} a → Ok 1 v a → ℕ
  x1 a o = andN (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) (CS.tyOf (pe a)) (Ok.okX o))))
                (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) INT (conv INT (+ 1)))))

  x1-v : 1 ℕ.≤ j → ∀ v a (o : Ok 1 v a) → x1 a o ≡ v
  x1-v j1 v a o =
    trans (subst (λ C → andN (conv C (num C (cast C (CS.tyOf (pe a)) (Ok.okX o)))) (conv C (num C (cast C INT (conv INT (+ 1)))))
                         ≡ mod2 1 (num (CS.tyOf (pe a)) (Ok.okX o)))
                 (sym (proj₁ (proj₂ (proj₂ (common-int j (CS.tyOf (pe a)) (shTA a o))))))
                 (and1-gen j1 (proj₁ (common-int j (CS.tyOf (pe a)) (shTA a o))) (proj₁ (proj₂ (common-int j (CS.tyOf (pe a)) (shTA a o))))
                           (CS.tyOf (pe a)) (Ok.okX o)))
          (trans (cong (λ U → mod2 1 (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o))

  -- (the printed type, of a shape with two bits or more)
  ptEq : ∀ {n v} a (o : Ok n v a) →
         commonTy (pt a) INT ≡ Ty (proj₁ (common-int j (pt a) (Ok.okSh o))) (+ suc (proj₁ (proj₂ (common-int j (pt a) (Ok.okSh o)))))
  ptEq a o = trans (ctyEq (pt a) (Ok.okSh o)) (proj₁ (proj₂ (proj₂ (common-int j (pt a) (Ok.okSh o)))))

  numPT : 1 ℕ.≤ j → ∀ v a (o : Ok 1 v a) → num (commonTy (pt a) INT) (x1 a o) ≡ + x1 a o
  numPT j1 v a o =
    trans (cong (λ U → num U (x1 a o)) (ptEq a o))
          (num-small (proj₁ (common-int j (pt a) (Ok.okSh o))) (proj₁ (proj₂ (common-int j (pt a) (Ok.okSh o)))) (x1 a o)
                     (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o))
                     (≤-trans j1 (proj₂ (proj₂ (proj₂ (common-int j (pt a) (Ok.okSh o)))))))

  -- The value & 1: its one bit.
  and1-ok : 1 ℕ.≤ j → ∀ v a → (o : Ok 1 v a) → Ok 1 v (AND1 a)
  and1-ok j1 v a o =
    ok (trans (cong (λ U → common U INT) (Ok.okTy o)) (sym (ctyEq (pt a) (Ok.okSh o))))
       (x1 a o)
       (cong (λ m → m >>= λ x → just (andN (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) (CS.tyOf (pe a)) x)))
                                          (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) INT (conv INT (+ 1)))))))
             (Ok.okEv o))
       (trans (cong (mod2 1) (numPT j1 v a o)) (trans (mod2-id 1 (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o))) (x1-v j1 v a o)))
       (trans (cong (fits (Ty false (+ 1))) (numPT j1 v a o)) (T-true (x1 a o ℕ.<ᵇ 2) (<⇒<ᵇ (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o)))))
       (subst Shape (sym (ptEq a o)) (_ , _ , refl))
       (1 , refl)
       (subst (λ U → x1 a o < 2 ^ ℤ.∣ tbits U ∣) (sym (ptEq a o))
              (up {x1 a o} {1} {suc (proj₁ (proj₂ (common-int j (pt a) (Ok.okSh o))))} (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o)) (ℕ.s≤s ℕ.z≤n)))

  -- ---------------------------------------------------------------------------
  -- exactP: the value itself, not negative

  Exact : ℕ → ℕ → P → Set
  Exact n v q = Σ (Ok n v q) (λ o → num (pt q) (Ok.okX o) ≡ + v)

  andSplit : ∀ x y → (HP.not x HP.&& y) ≡ true → (x ≡ false) ⊗ (y ≡ true)
  andSplit false y e = refl , e

  andL : ∀ x y → (x HP.&& y) ≡ true → x ≡ true
  andL true y e = refl

  -- (the bound's width within m + 1 bits, from the printer's test)
  pwLe : ∀ {n v} m a (o : Ok n v a) → leI (pw a) (+ suc m) ≡ true → ℤ.∣ pw a ∣ ℕ.≤ suc m
  pwLe m a o y =
    subst (λ z → ℤ.∣ z ∣ ℕ.≤ suc m) (sym (proj₂ (Ok.okPos o)))
          (le-T (proj₁ (Ok.okPos o)) (suc m) (subst (λ z → leI z (+ suc m) ≡ true) (proj₂ (Ok.okPos o)) y))

  -- ---------------------------------------------------------------------------
  -- The value & (2^(m+1) - 1): its low m + 1 bits, exactly (the mask a
  -- literal of the type C gives it)

  MASKk : ℕ → ℤ → P → P
  MASKk m kz a = MkP (EBin CAnd (pe a) (ELit kz (litTy (+ suc j) kz))) (commonTy (pt a) (litTy (+ suc j) kz)) false (+ suc m)

  module Mask (m : ℕ) (v : ℕ) (a : P) (m64 : suc m < 64) (o : Ok (suc m) v a) where
    K : ℕ
    K = 2 ^ suc m ∸ 1
    L : CTy
    L = litTy (+ suc j) (+ K)
    A : CTy
    A = CS.tyOf (pe a)
    TT : CTy
    TT = common A L
    bT : ℕ
    bT = ℤ.∣ tbits TT ∣
    shA : Shape A
    shA = shTA a o
    shL : Shape L
    shL = lit-sh j K
    shT : Shape TT
    shT = common-sh A L shA shL
    kLt : K < 2 ^ suc m
    kLt = pred< (2 ^ suc m) (m^n>0 2 (suc m))
    k64 : K < 2 ^ 64
    k64 = up kLt (<⇒≤ m64)
    kT : fits TT (+ K) ≡ true
    kT = fitsR-sh A L shA shL K (litFits j K k64)
    kbT : K < 2 ^ bT
    kbT = fits-lt-sh TT shT K kT
    mle : suc m ℕ.≤ bT
    mle = pow-le (suc m) bT kbT
    za : ℤ
    za = num A (Ok.okX o)
    -- (the result)
    R0 : ℕ
    R0 = andN (conv TT (num TT (cast TT A (Ok.okX o)))) (conv TT (num TT (cast TT L (conv L (+ K)))))
    ev : CS.eval (EBin CAnd (pe a) (ELit (+ K) L)) ≡ just R0
    ev = cong (λ q → q >>= λ x → just (andN (conv TT (num TT (cast TT A x))) (conv TT (num TT (cast TT L (conv L (+ K))))))) (Ok.okEv o)
    lowA : mod2 (suc m) za ≡ v
    lowA = trans (cong (λ U → mod2 (suc m) (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)
    r-v : R0 ≡ v
    r-v = trans (cong₂ andN (conv-num-sh TT shT (cast TT A (Ok.okX o)) (mod2-< bT za))
                            (trans (conv-num-sh TT shT (cast TT L (conv L (+ K))) (mod2-< bT (num L (conv L (+ K)))))
                                   (trans (cong (mod2 bT) (litNum j K k64)) (mod2-id bT kbT))))
          (trans (sym (mod2-andN (suc m) (mod2 bT za)))
          (trans (mod2-mod2ℤ mle za) lowA))
    vK : v ℕ.≤ K
    vK = lt-pred v (2 ^ suc m) (ok-< o)
    vT : fits TT (+ v) ≡ true
    vT = fits-mono-sh TT shT K v kT vK
    vbT : v < 2 ^ bT
    vbT = fits-lt-sh TT shT v vT
    numV : num TT v ≡ + v
    numV = trans (cong (num TT) (sym (mod2-id bT vbT))) (num-conv-sh TT shT (+ v) vT)
    ptEq2 : commonTy (pt a) L ≡ TT
    ptEq2 = trans (cty2 (pt a) L (Ok.okSh o) shL) (cong (λ U → common U L) (sym (Ok.okTy o)))
    numR : num (commonTy (pt a) L) R0 ≡ + v
    numR = trans (cong₂ num ptEq2 r-v) numV
    mask-ok : Exact (suc m) v (MASKk m (+ K) a)
    mask-ok =
      ok (sym ptEq2) R0 ev
         (trans (cong (mod2 (suc m)) numR) (mod2-id (suc m) (ok-< o)))
         (trans (cong (fits (Ty false (+ suc m))) numR) (ufitsB (suc m) v (ok-< o)))
         (subst Shape (sym ptEq2) shT) (suc m , refl)
         (subst (λ U → R0 < 2 ^ ℤ.∣ tbits U ∣) (sym ptEq2) (subst (_< 2 ^ bT) (sym r-v) vbT))
      , numR

  exactSel : 1 ℕ.≤ j → ∀ m v a (o : Ok (suc m) v a) → ∀ b → (HP.not (pneg a) HP.&& leI (pw a) (+ suc m)) ≡ b →
             ∀ b2 → ((m ℕ.<ᵇ 63) HP.&& HP.not (cTyW (+ suc m))) ≡ b2 →
             Exact (suc m) v (HP.if b then a else (HP.if b2 then MASKk m (+ (2 ^ suc m) ℤ.- + 1) a
                                else MkP (ECast (tU m) (pe a)) (promote (+ suc j) (tU m)) false (+ suc m)))
  exactSel j1 m v a o true e b2 e2 =
    o , exact-keep o (proj₁ (andSplit (pneg a) (leI (pw a) (+ suc m)) e))
                     (pwLe m a o (proj₂ (andSplit (pneg a) (leI (pw a) (+ suc m)) e)))
  exactSel j1 m v a o false e true  e2 =
    subst (λ kz → Exact (suc m) v (MASKk m kz a)) (sym (mask-eq m)) (Mask.mask-ok m v a (ℕ.s≤s (lt-T m 63 (andL (m ℕ.<ᵇ 63) _ e2))) o)
  exactSel j1 m v a o false e false e2 = castU-ok m v a o , numX m v a o

  -- So exactP prints the value, exactly.
  exact-ok : 1 ℕ.≤ j → ∀ m v a → Ok (suc m) v a → Exact (suc m) v (exactP (+ suc j) (+ suc m) a)
  exact-ok j1 m v a o = exactSel j1 m v a o (HP.not (pneg a) HP.&& leI (pw a) (+ suc m)) refl ((m ℕ.<ᵇ 63) HP.&& HP.not (cTyW (+ suc m))) refl

  -- ---------------------------------------------------------------------------
  -- Comparisons: int, 0 or 1

  -- (C's CS.truth is the IR's bool)
  bool : Bool → ℕ
  bool true  = 1
  bool false = 0

  truth-bool : ∀ b → CS.truth b ≡ bool b
  truth-bool true  = refl
  truth-bool false = refl

  truth-< : ∀ b → CS.truth b < 2
  truth-< true  = ℕ.s≤s (ℕ.s≤s ℕ.z≤n)
  truth-< false = ℕ.s≤s ℕ.z≤n

  -- A comparison rel of the operands' numbers z1, z2 in their common type.
  cmp-ok : 1 ℕ.≤ j → ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
           (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
           (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
           (∀ A B → CS.tyBin cop A B ≡ INT) →
           ∀ p1 p2 x1 x2 → CS.eval (pe p1) ≡ just x1 → CS.eval (pe p2) ≡ just x2 → ∀ z1 z2 →
           num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p1)) x1) ≡ z1 →
           num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p2)) x2) ≡ z2 →
           Ok 1 (bool (rel z1 z2)) (MkP (EBin cop (pe p1) (pe p2)) INT false (+ 1))
  cmp-ok j1 cop rel arC eb tb p1 p2 x1 x2 ev1 ev2 z1 z2 c1 c2 =
    ok (tb (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.truth (rel z1 z2))
       (trans (eb (pe p1) (pe p2))
       (trans (cong₂ (λ m1 m2 → m1 >>= λ x → m2 >>= λ y →
                       CS.arith cop (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2)))
                         (num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p1)) x))
                         (num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p2)) y)))
                     ev1 ev2)
       (trans (arC _ _ _) (cong₂ (λ a b → just (CS.truth (rel a b))) c1 c2))))
       (trans (cong (mod2 1) (num-small true j (CS.truth (rel z1 z2)) (truth-< (rel z1 z2)) j1))
              (trans (mod2-id 1 (truth-< (rel z1 z2))) (truth-bool (rel z1 z2))))
       (trans (cong (fits (Ty false (+ 1))) (num-small true j (CS.truth (rel z1 z2)) (truth-< (rel z1 z2)) j1))
              (T-true (CS.truth (rel z1 z2) ℕ.<ᵇ 2) (<⇒<ᵇ (truth-< (rel z1 z2)))))
       (true , j , refl) (1 , refl)
       (up {CS.truth (rel z1 z2)} {1} {suc j} (truth-< (rel z1 z2)) (ℕ.s≤s ℕ.z≤n))

  -- (an exact operand's number, and its range, at its C type)
  exNum : ∀ {n v} q (x : Exact n v q) → num (CS.tyOf (pe q)) (Ok.okX (proj₁ x)) ≡ + v
  exNum q x = trans (cong (λ U → num U (Ok.okX (proj₁ x))) (Ok.okTy (proj₁ x))) (proj₂ x)

  okLt : ∀ {n v} q (o : Ok n v q) → Ok.okX o < 2 ^ ℤ.∣ tbits (CS.tyOf (pe q)) ∣
  okLt q o = subst (λ U → Ok.okX o < 2 ^ ℤ.∣ tbits U ∣) (sym (Ok.okTy o)) (Ok.okXlt o)

  -- Two exact operands compared: rel of their values.
  relU-ok : 1 ℕ.≤ j → ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
            (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
            (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
            (∀ A B → CS.tyBin cop A B ≡ INT) →
            ∀ {n} va vb ea eb → Exact n va ea → Exact n vb eb →
            Ok 1 (bool (rel (+ va) (+ vb))) (MkP (EBin cop (pe ea) (pe eb)) INT false (+ 1))
  relU-ok j1 cop rel arC eb tb va vb ea eb2 xa xb =
    cmp-ok j1 cop rel arC eb tb ea eb2 (Ok.okX (proj₁ xa)) (Ok.okX (proj₁ xb)) (Ok.okEv (proj₁ xa)) (Ok.okEv (proj₁ xb)) (+ va) (+ vb)
      (opvalL (CS.tyOf (pe ea)) (CS.tyOf (pe eb2)) (shTA ea (proj₁ xa)) (shTA eb2 (proj₁ xb)) (Ok.okX (proj₁ xa)) va (exNum ea xa) (okLt ea (proj₁ xa)))
      (opvalR (CS.tyOf (pe ea)) (CS.tyOf (pe eb2)) (shTA ea (proj₁ xa)) (shTA eb2 (proj₁ xb)) (Ok.okX (proj₁ xb)) vb (exNum eb2 xb) (okLt eb2 (proj₁ xb)))

  -- ---------------------------------------------------------------------------
  -- signedP: the value as a signed number of its width

  tS : ℕ → CTy
  tS m = Ty true (+ suc m)

  innerS : ∀ m v p (o : Ok (suc m) v p) → cast (tS m) (CS.tyOf (pe p)) (Ok.okX o) ≡ v
  innerS m v p o = trans (cong (λ T → conv (tS m) (num T (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

  castXS : ∀ m p {v} → Ok (suc m) v p → ℕ
  castXS m p o = cast (prom (suc j) (tS m)) (tS m) (cast (tS m) (CS.tyOf (pe p)) (Ok.okX o))

  numXS : ∀ m v p (o : Ok (suc m) v p) → num (promote (+ suc j) (tS m)) (castXS m p o) ≡ signed (suc m) v
  numXS m v p o =
    trans (cong (λ T → num T (castXS m p o)) (promote-eq j true (suc m)))
          (trans (cong (λ y → num (prom (suc j) (tS m)) (conv (prom (suc j) (tS m)) (num (tS m) y))) (innerS m v p o))
                 (promNum j true m (signed (suc m) v) (signed-fits m v (ok-< o))))

  castS-ok : ∀ m v p → Ok (suc m) v p →
             Ok (suc m) v (MkP (ECast (tS m) (pe p)) (promote (+ suc j) (tS m)) true (+ suc m))
  castS-ok m v p o =
    ok (sym (promote-eq j true (suc m))) (castXS m p o)
       (cong (λ q → q >>= λ x → just (cast (prom (suc j) (tS m)) (tS m) (cast (tS m) (CS.tyOf (pe p)) x))) (Ok.okEv o))
       (trans (cong (mod2 (suc m)) (numXS m v p o)) (trans (mod2-signed {suc m} {suc m} ≤-refl v) (mod2-id (suc m) (ok-< o))))
       (trans (cong (fits (Ty true (+ suc m))) (numXS m v p o)) (signed-fits m v (ok-< o)))
       (promote-sh j true m) (suc m , refl)
       (subst (λ U → castXS m p o < 2 ^ ℤ.∣ tbits U ∣) (sym (promote-eq j true (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (tS m)) ∣ (num (tS m) (cast (tS m) (CS.tyOf (pe p)) (Ok.okX o)))))

  -- (an operand of a type's own common type keeps its number)
  sameVal : ∀ U → Shape U → ∀ x → x < 2 ^ ℤ.∣ tbits U ∣ → num (common U U) (cast (common U U) U x) ≡ num U x
  sameVal U sh x lt =
    trans (cong (λ C → num C (cast C U x)) (commonSame U sh))
          (num-conv-sh U sh (num U x) (fitsSh U sh x lt))

  -- Two values compared as signed numbers of their width (m + 1 bits).
  relS-ok : 1 ℕ.≤ j → ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
            (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
            (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
            (∀ A B → CS.tyBin cop A B ≡ INT) →
            ∀ m va vb a b → (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) →
            Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb))) (MkP (EBin cop (ECast (tS m) (pe a)) (ECast (tS m) (pe b))) INT false (+ 1))
  relS-ok j1 cop rel arC eb tb m va vb a b oa ob =
    cmp-ok j1 cop rel arC eb tb (MkP (ECast (tS m) (pe a)) (promote (+ suc j) (tS m)) true (+ suc m))
                                (MkP (ECast (tS m) (pe b)) (promote (+ suc j) (tS m)) true (+ suc m))
           (castXS m a oa) (castXS m b ob) (Ok.okEv (castS-ok m va a oa)) (Ok.okEv (castS-ok m vb b ob))
           (signed (suc m) va) (signed (suc m) vb)
           (trans (sameVal (prom (suc j) (tS m)) (promSh j true m (m ℕ.<ᵇ j)) (castXS m a oa) (okLt _ (castS-ok m va a oa)))
                  (trans (cong (λ U → num U (castXS m a oa)) (sym (promote-eq j true (suc m)))) (numXS m va a oa)))
           (trans (sameVal (prom (suc j) (tS m)) (promSh j true m (m ℕ.<ᵇ j)) (castXS m b ob) (okLt _ (castS-ok m vb b ob)))
                  (trans (cong (λ U → num U (castXS m b ob)) (sym (promote-eq j true (suc m)))) (numXS m vb b ob)))

  -- ---------------------------------------------------------------------------
  -- Truths: !, &&, ||

  -- (an exact operand's pattern is its value)
  exPat : ∀ {n v} q (x : Exact n v q) → Ok.okX (proj₁ x) ≡ v
  exPat q x = patv (pt q) (Ok.okSh (proj₁ x)) (Ok.okX (proj₁ x)) _ (Ok.okXlt (proj₁ x)) (proj₂ x)

  -- (an int that is 0 or 1)
  truthOk : 1 ℕ.≤ j → ∀ (e : CE) b → CS.tyOf e ≡ INT → CS.eval e ≡ just (CS.truth b) →
            Ok 1 (bool b) (MkP e INT false (+ 1))
  truthOk j1 e b ty ev =
    ok ty (CS.truth b) ev
       (trans (cong (mod2 1) (num-small true j (CS.truth b) (truth-< b) j1)) (trans (mod2-id 1 (truth-< b)) (truth-bool b)))
       (trans (cong (fits (Ty false (+ 1))) (num-small true j (CS.truth b) (truth-< b) j1))
              (T-true (CS.truth b ℕ.<ᵇ 2) (<⇒<ᵇ (truth-< b))))
       (true , j , refl) (1 , refl) (up {CS.truth b} {1} {suc j} (truth-< b) (ℕ.s≤s ℕ.z≤n))

  -- (an exact operand evaluates to its value)
  exEv : ∀ {n v} q (x : Exact n v q) → CS.eval (pe q) ≡ just v
  exEv q x = trans (Ok.okEv (proj₁ x)) (cong just (exPat q x))

  -- !: whether the value is 0.
  not-ok : 1 ℕ.≤ j → ∀ {n} v q → Exact n v q → Ok 1 (bool (v ℕ.≡ᵇ 0)) (MkP (EUn CNot (pe q)) INT false (+ 1))
  not-ok j1 v q x = truthOk j1 (EUn CNot (pe q)) (v ℕ.≡ᵇ 0) refl
                      (cong (λ m → m >>= λ y → just (CS.truth (y ℕ.≡ᵇ 0))) (exEv q x))

  -- (an exact value of at most 64 bits, converted to uint64_t: itself)
  bitCast : ∀ {w v} q (x : Exact w v q) → w ℕ.≤ 64 → cast (Ty false (+ 64)) (CS.tyOf (pe q)) v ≡ v
  bitCast {w} {v} q x w64 =
    trans (cong (λ U → mod2 64 (num U v)) (Ok.okTy (proj₁ x)))
          (trans (cong (mod2 64) (trans (cong (num (pt q)) (sym (exPat q x))) (proj₂ x)))
                 (mod2-id 64 (<-≤-trans (subst (λ u → u ℕ.< 2 ^ w) (Ok.okLow (proj₁ x)) (mod2-< w (num (pt q) (Ok.okX (proj₁ x)))))
                                        (^-monoʳ-≤ 2 w64))))

  -- A count over the w bits of an exact value (fwdec.h's fw_clz, fw_ctz,
  -- fw_popcnt): the count itself, at most w.
  bit-ok : ∀ (f : ℤ → CUop) (g : ℕ → ℕ → ℕ) → (∀ w x → g w x ℕ.≤ w) →
           (∀ n e → CS.tyOf (EUn (f n) e) ≡ Ty false (+ 64)) →
           (∀ n e → CS.eval (EUn (f n) e) ≡ (CS.eval e >>= λ x → just (g ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf e) x)))) →
           ∀ n w v q → ℤ.∣ n ∣ ≡ w → w ℕ.≤ 64 → (x : Exact w v q) →
           Ok w (g w v) (MkP (EUn (f n) (pe q)) (Ty false (+ 64)) false (+ 7))
  bit-ok f g gle tyE evE n w v q nw w64 x =
    ok (tyE n (pe q)) (g w v)
       (trans (evE n (pe q)) (trans (cong (λ m → m >>= λ y → just (g ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf (pe q)) y))) (exEv q x))
              (cong just (cong₂ g nw (bitCast q x w64)))))
       (mod2-id w (≤-<-trans (gle w v) (n<2^n w)))
       (T-true (g w v ℕ.<ᵇ 2 ^ 7) (<⇒<ᵇ (≤-<-trans (≤-trans (gle w v) w64) (≤ᵇ⇒≤ 65 128 tt))))
       (false , 63 , refl)
       (7 , refl)
       (≤-<-trans (≤-trans (gle w v) w64) (n<2^n 64))

  -- The nearest int32_t to the signed number of w bits, its low w bits
  -- (fwdec.h's fw_sat32): of the exact value.
  sat-ok : ∀ n w v q → ℤ.∣ n ∣ ≡ w → w ℕ.≤ 64 → (x : Exact w v q) →
           Ok w (sat32 w v) (MkP (EUn (CSat n) (pe q)) (Ty false (+ 64)) false (+ w))
  sat-< : ∀ w v → sat32 w v < 2 ^ w
  sat-< w v = mod2-< w ((ℤ.- + 2147483648) ℤ.⊔ ((+ 2147483647) ℤ.⊓ signed w v))

  sat-ok n w v q nw w64 x =
    ok refl (sat32 w v)
       (trans (cong (λ m → m >>= λ y → just (sat32 ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf (pe q)) y))) (exEv q x))
              (cong just (cong₂ sat32 nw (bitCast q x w64))))
       (mod2-id w (sat-< w v))
       (T-true (sat32 w v ℕ.<ᵇ 2 ^ w) (<⇒<ᵇ (sat-< w v)))
       (false , 63 , refl)
       (w , refl)
       (<-≤-trans (sat-< w v) (^-monoʳ-≤ 2 w64))

  -- (the high half of a product: of w bits)
  hiOf : Bool → ℕ → ℕ → ℕ → ℕ
  hiOf s = if s then smulhi else umulhi

  hi-< : ∀ s w x y → hiOf s w x y < 2 ^ w
  hi-< true  w x y = mod2-< w (shiftRℤ (signed w x ℤ.* signed w y) w)
  hi-< false w x y = mod2-< w (shiftRℤ (+ x ℤ.* + y) w)

  -- The high half of the 2w-bit product of two numbers of w bits
  -- (fwdec.h's fw_umulhi, fw_smulhi): of the exact values.
  hi-ok : ∀ s n w va vb qa qb → ℤ.∣ n ∣ ≡ w → w ℕ.≤ 64 → (xa : Exact w va qa) → (xb : Exact w vb qb) →
          Ok w (hiOf s w va vb) (MkP (EBin (CMulHi s n) (pe qa) (pe qb)) (Ty false (+ 64)) false (+ w))
  hi-ok s n w va vb qa qb nw w64 xa xb =
    ok refl (hiOf s w va vb)
       (trans (cong (λ m → m >>= λ x → CS.eval (pe qb) >>= λ y →
                       just (hiOf s ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf (pe qa)) x) (cast (Ty false (+ 64)) (CS.tyOf (pe qb)) y))) (exEv qa xa))
              (trans (cong (λ m → m >>= λ y → just (hiOf s ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf (pe qa)) va) (cast (Ty false (+ 64)) (CS.tyOf (pe qb)) y))) (exEv qb xb))
                     (cong just (trans (cong₂ (hiOf s ℤ.∣ n ∣) (bitCast qa xa w64) (bitCast qb xb w64)) (cong (λ k → hiOf s k va vb) nw)))))
       (mod2-id w (hi-< s w va vb))
       (T-true (hiOf s w va vb ℕ.<ᵇ 2 ^ w) (<⇒<ᵇ (hi-< s w va vb)))
       (false , 63 , refl)
       (w , refl)
       (<-≤-trans (hi-< s w va vb) (^-monoʳ-≤ 2 w64))

  -- A shift of a value of w bits by a count of wc bits (fwdec.h's fw_shl,
  -- fw_shr, fw_sar): of the exact values, its low w bits.
  shv-ok : ∀ k n w wc va vc qa qc → ℤ.∣ n ∣ ≡ w → w ℕ.≤ 64 → wc ℕ.≤ 64 → (xa : Exact w va qa) → (xc : Exact wc vc qc) →
           Ok w (mod2 w (+ shvOf k w va vc)) (MkP (EBin (CShv k n) (pe qa) (pe qc)) (Ty false (+ 64)) false (+ w))
  shv-ok k n w wc va vc qa qc nw w64 wc64 xa xc =
    ok refl (mod2 w (+ shvOf k w va vc))
       (trans (cong (λ m → m >>= λ x → CS.eval (pe qc) >>= λ y →
                       just (mod2 ℤ.∣ n ∣ (+ shvOf k ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf (pe qa)) x) (cast (Ty false (+ 64)) (CS.tyOf (pe qc)) y)))) (exEv qa xa))
              (trans (cong (λ m → m >>= λ y → just (mod2 ℤ.∣ n ∣ (+ shvOf k ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf (pe qa)) va) (cast (Ty false (+ 64)) (CS.tyOf (pe qc)) y)))) (exEv qc xc))
                     (cong just (trans (cong₂ (λ X Y → mod2 ℤ.∣ n ∣ (+ shvOf k ℤ.∣ n ∣ X Y)) (bitCast qa xa w64) (bitCast qc xc wc64))
                                       (cong (λ K → mod2 K (+ shvOf k K va vc)) nw)))))
       (mod2-id w (mod2-< w (+ shvOf k w va vc)))
       (T-true (mod2 w (+ shvOf k w va vc) ℕ.<ᵇ 2 ^ w) (<⇒<ᵇ (mod2-< w (+ shvOf k w va vc))))
       (false , 63 , refl)
       (w , refl)
       (<-≤-trans (mod2-< w (+ shvOf k w va vc)) (^-monoʳ-≤ 2 w64))

  -- ---------------------------------------------------------------------------
  -- Widths: ZExt, Trunc, SExt

  -- (the same expression, read at another width)
  retarget : ∀ {n v q} (o : Ok n v q) → ∀ n2 v2 → mod2 n2 (num (pt q) (Ok.okX o)) ≡ v2 → Ok n2 v2 q
  retarget o n2 v2 e = ok (Ok.okTy o) (Ok.okX o) (Ok.okEv o) e (Ok.okBnd o) (Ok.okSh o) (Ok.okPos o) (Ok.okXlt o)

  -- A truncation prints nothing: the low bits of the same value.
  trunc-ok : ∀ {n v q} → Ok n v q → ∀ n2 → n2 ℕ.≤ n → Ok n2 (trunc n n2 v) q
  trunc-ok {n} {v} {q} o n2 le =
    retarget o n2 (trunc n n2 v)
      (trans (sym (mod2-mod2ℤ le (num (pt q) (Ok.okX o)))) (cong (λ z → mod2 n2 (+ z)) (Ok.okLow o)))

  -- A zero extension: the value itself, exactly.
  zext-ok : ∀ {n v q} → (x : Exact n v q) → ∀ n2 → n ℕ.≤ n2 → Ok n2 v q
  zext-ok {n} {v} {q} x n2 le =
    retarget (proj₁ x) n2 v (trans (cong (mod2 n2) (proj₂ x)) (mod2-id n2 (up (ok-< (proj₁ x)) le)))

  -- A sign extension: signedP's number, at the wider width.
  sext-ok : ∀ m v p → (o : Ok (suc m) v p) → ∀ n2 →
            Ok n2 (sext (suc m) n2 v) (MkP (ECast (tS m) (pe p)) (promote (+ suc j) (tS m)) true (+ suc m))
  sext-ok m v p o n2 = retarget (castS-ok m v p o) n2 (sext (suc m) n2 v) (cong (mod2 n2) (numXS m v p o))

  -- ---------------------------------------------------------------------------
  -- Sel: c ? a : b, in a's and b's common type

  ctyEq2 : ∀ A B → Shape A → Shape B → commonTy A B ≡ common A B
  ctyEq2 .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) = commonTy-eq s (suc m) t (suc k)

  selC : P → P → CTy
  selC qa qb = common (CS.tyOf (pe qa)) (CS.tyOf (pe qb))

  T≡ : ∀ b → b ≡ true → T b
  T≡ true refl = tt

  -- ---------------------------------------------------------------------------
  -- Unary operators in the unsigned type of W bits: -x, ~x

  module ModU (W : ℕ) (pT : prom (suc j) (Ty false (+ W)) ≡ Ty false (+ W)) (wS : Shape (Ty false (+ W))) where

    TU : CTy
    TU = Ty false (+ W)

    yU : ∀ p {n v} → Ok n v p → ℕ
    yU p o = cast TU (CS.tyOf (pe p)) (Ok.okX o)

    zU : ∀ p {n v} → Ok n v p → ℤ
    zU p o = num (CS.tyOf (pe p)) (Ok.okX o)

    zLowU : ∀ p {n v} (o : Ok n v p) → mod2 n (zU p o) ≡ v
    zLowU p {n} o = trans (cong (λ U → mod2 n (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

    evC : ∀ p {n v} (o : Ok n v p) → CS.eval (ECast TU (pe p)) ≡ just (cast (prom (suc j) TU) TU (yU p o))
    evC p o = cong (λ m → m >>= λ x → just (cast (prom (suc j) TU) TU (cast TU (CS.tyOf (pe p)) x))) (Ok.okEv o)

    unOk : ∀ (op : ℤ → ℤ) → (∀ n a → mod2 n (op (+ mod2 n a)) ≡ mod2 n (op a)) →
           ∀ (e : CE) n v p → n ℕ.≤ W → (o : Ok n v p) → CS.tyOf e ≡ TU →
           CS.eval e ≡ just (mod2 W (op (+ mod2 W (+ yU p o)))) → Ok n (mod2 n (op (+ v))) (MkP e TU false (+ W))
    unOk op L1 e n v p le o ty ev =
      ok ty (mod2 W (op (+ mod2 W (+ yU p o)))) ev
         (trans (cut1 op L1 le (zU p o)) (cong (λ u → mod2 n (op (+ u))) (zLowU p o)))
         (T-true (mod2 W (op (+ mod2 W (+ yU p o))) ℕ.<ᵇ 2 ^ W) (<⇒<ᵇ (mod2-< W (op (+ mod2 W (+ yU p o))))))
         wS (W , refl) (mod2-< W (op (+ mod2 W (+ yU p o))))

    neg-ok : ∀ n v p → n ℕ.≤ W → (o : Ok n v p) → Ok n (mod2 n (ℤ.- (+ v))) (MkP (EUn CNeg (ECast TU (pe p))) TU false (+ W))
    neg-ok n v p le o =
      unOk ℤ.-_ neg1 (EUn CNeg (ECast TU (pe p))) n v p le o pT
           (trans (cong (λ m → m >>= λ x → result (prom (suc j) TU) (ℤ.- num (prom (suc j) TU) x)) (evC p o))
                  (cong (λ U → result U (ℤ.- num U (cast U TU (yU p o)))) pT))

    inv-ok : ∀ n v p → n ℕ.≤ W → (o : Ok n v p) → Ok n (mod2 n (ℤ.- (+ v) ℤ.- + 1)) (MkP (EUn CInv (ECast TU (pe p))) TU false (+ W))
    inv-ok n v p le o =
      unOk (λ x → ℤ.- x ℤ.- + 1) inv1 (EUn CInv (ECast TU (pe p))) n v p le o pT
           (trans (cong (λ m → m >>= λ x → just (inv ℤ.∣ tbits (prom (suc j) TU) ∣ x)) (evC p o))
                  (cong (λ U → just (inv ℤ.∣ tbits U ∣ (cast U TU (yU p o)))) pT))

    -- (a count as an int literal)
    cntNum : ∀ k → k < 2 ^ j → num INT (conv INT (+ k)) ≡ + k
    cntNum k h = trans (cong (num INT) (mod2-id (suc j) (<-≤-trans h (^-monoʳ-≤ 2 (n≤1+n j))))) (signed-small (suc j) k h)

    -- x << k, k below the operand's width n: by a count B whose value is k
    shl-okB : ∀ n v p k B y → n ℕ.≤ W → k < n → CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + k → (o : Ok n v p) →
              Ok n (mod2 n (+ v ℤ.* + (2 ^ k))) (MkP (EBin CShl (ECast TU (pe p)) B) TU false (+ W))
    shl-okB n v p k B y le kn eB nB o =
      unOk (λ a → a ℤ.* + (2 ^ k)) (λ n2 a → mod2-*ˡ n2 a (+ (2 ^ k))) (EBin CShl (ECast TU (pe p)) B) n v p le o pT
           (trans (cong (λ m → m >>= λ x → CS.eval B >>= λ y2 → CS.shiftL (prom (suc j) TU) (num (prom (suc j) TU) x) (num (CS.tyOf B) y2)) (evC p o))
           (trans (cong (λ mb → mb >>= λ y2 → CS.shiftL (prom (suc j) TU) (num (prom (suc j) TU) (cast (prom (suc j) TU) TU (yU p o))) (num (CS.tyOf B) y2)) eB)
           (trans (cong (CS.shiftL (prom (suc j) TU) (num (prom (suc j) TU) (cast (prom (suc j) TU) TU (yU p o)))) nB)
           (trans (cong (λ U → CS.shiftL U (num U (cast U TU (yU p o))) (+ k)) pT)
                  (cong (λ b → if b then nothing else just (mod2 W (+ mod2 W (+ yU p o) ℤ.* + (2 ^ k))))
                        (leF W k (<-≤-trans kn le)))))))

    -- (by a literal count)
    shl-ok : ∀ n v p k → n ℕ.≤ W → k < n → k < 2 ^ j → (o : Ok n v p) →
             Ok n (mod2 n (+ v ℤ.* + (2 ^ k))) (MkP (EBin CShl (ECast TU (pe p)) (ELit (+ k) INT)) TU false (+ W))
    shl-ok n v p k le kn kj o = shl-okB n v p k (ELit (+ k) INT) (conv INT (+ k)) le kn refl (cntNum k kj) o

    -- (an operand of that type already: not converted)
    shl-okS : ∀ n v p k → n ℕ.≤ W → k < n → k < 2 ^ j → (o : Ok n v p) → pt p ≡ TU →
              Ok n (mod2 n (+ v ℤ.* + (2 ^ k))) (MkP (EBin CShl (pe p) (ELit (+ k) INT)) TU false (+ W))
    shl-okS n v p k le kn kj o e =
      unOk (λ a → a ℤ.* + (2 ^ k)) (λ n2 a → mod2-*ˡ n2 a (+ (2 ^ k))) (EBin CShl (pe p) (ELit (+ k) INT)) n v p le o
           (trans (Ok.okTy o) e)
           (trans (cong (λ m → m >>= λ x → CS.shiftL (CS.tyOf (pe p)) (num (CS.tyOf (pe p)) x) (num INT (conv INT (+ k)))) (Ok.okEv o))
           (trans (cong (CS.shiftL (CS.tyOf (pe p)) (num (CS.tyOf (pe p)) (Ok.okX o))) (cntNum k kj))
           (trans (cong (λ U → CS.shiftL U (num U (Ok.okX o)) (+ k)) (trans (Ok.okTy o) e))
           (trans (cong (λ b → if b then nothing else just (mod2 W (+ Ok.okX o ℤ.* + (2 ^ k)))) (leF W k (<-≤-trans kn le)))
                  (cong (λ z → just (mod2 W (+ z ℤ.* + (2 ^ k))))
                        (sym (trans (cong (λ y → mod2 W (+ y)) (trans (cong (λ U → cast TU U (Ok.okX o)) (trans (Ok.okTy o) e))
                                                                           (mod2-id W (subst (λ U → Ok.okX o < 2 ^ ℤ.∣ tbits U ∣) e (Ok.okXlt o)))))
                                    (mod2-id W (subst (λ U → Ok.okX o < 2 ^ ℤ.∣ tbits U ∣) e (Ok.okXlt o))))))))))

    -- (an exact operand converted to the type of W bits is its value)
    yEx : ∀ {n v} q (x : Exact n v q) → n ℕ.≤ W → yU q (proj₁ x) ≡ v
    yEx q x le = trans (cong (λ U → mod2 W (num U (Ok.okX (proj₁ x)))) (Ok.okTy (proj₁ x)))
                       (trans (cong (mod2 W) (proj₂ x)) (mod2-id W (up (ok-< (proj₁ x)) le)))

    shrLe : ∀ v k → shiftRℕ v k ℕ.≤ v
    shrLe v k = m/n≤m v (2 ^ k) ⦃ m^n≢0 2 k ⦄

    shrX : ∀ q {n v} → Ok n v q → ℕ → ℕ
    shrX q o k = mod2 W (shiftRℤ (+ mod2 W (+ yU q o)) k)

    shrEq : ∀ {n v} q (x : Exact n v q) k → n ℕ.≤ W → shrX q (proj₁ x) k ≡ shiftRℕ v k
    shrEq {n} {v} q x k le =
      trans (cong (λ y → mod2 W (shiftRℤ (+ mod2 W (+ y)) k)) (yEx q x le))
     (trans (cong (λ y → mod2 W (shiftRℤ (+ y) k)) (mod2-id W (up (ok-< (proj₁ x)) le)))
            (mod2-id W (≤-<-trans (shrLe v k) (up (ok-< (proj₁ x)) le))))

    -- x >> k of an exact operand, k below its width n: below 2^n (by a
    -- count B whose value is k)
    shr-okB : ∀ n v q k B y → n ℕ.≤ W → k < n → CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + k → (x : Exact n v q) →
              Ok n (shiftRℕ v k) (MkP (EBin CShr (ECast TU (pe q)) B) TU false (+ n))
    shr-okB n v q k B y le kn eB nB x =
      ok pT (shrX q (proj₁ x) k)
         (trans (cong (λ m → m >>= λ y1 → CS.eval B >>= λ y2 → CS.shiftR (prom (suc j) TU) (num (prom (suc j) TU) y1) (num (CS.tyOf B) y2)) (evC q (proj₁ x)))
         (trans (cong (λ mb → mb >>= λ y2 → CS.shiftR (prom (suc j) TU) (num (prom (suc j) TU) (cast (prom (suc j) TU) TU (yU q (proj₁ x)))) (num (CS.tyOf B) y2)) eB)
         (trans (cong (CS.shiftR (prom (suc j) TU) (num (prom (suc j) TU) (cast (prom (suc j) TU) TU (yU q (proj₁ x))))) nB)
         (trans (cong (λ U → CS.shiftR U (num U (cast U TU (yU q (proj₁ x)))) (+ k)) pT)
                (cong (λ b → if b then nothing else just (shrX q (proj₁ x) k)) (leF W k (<-≤-trans kn le)))))))
         (trans (cong (λ z → mod2 n (+ z)) (shrEq q x k le)) (mod2-id n (≤-<-trans (shrLe v k) (ok-< (proj₁ x)))))
         (trans (cong (λ z → fits (Ty false (+ n)) (+ z)) (shrEq q x k le))
                (T-true (shiftRℕ v k ℕ.<ᵇ 2 ^ n) (<⇒<ᵇ (≤-<-trans (shrLe v k) (ok-< (proj₁ x))))))
         wS (n , refl) (mod2-< W (shiftRℤ (+ mod2 W (+ yU q (proj₁ x))) k))

    shr-ok : ∀ n v q k → n ℕ.≤ W → k < n → k < 2 ^ j → (x : Exact n v q) →
             Ok n (shiftRℕ v k) (MkP (EBin CShr (ECast TU (pe q)) (ELit (+ k) INT)) TU false (+ n))
    shr-ok n v q k le kn kj x = shr-okB n v q k (ELit (+ k) INT) (conv INT (+ k)) le kn refl (cntNum k kj) x

    -- (two exact operands in the type of W bits: their values)
    vEq : ∀ {n v} q (x : Exact n v q) → n ℕ.≤ W → mod2 W (+ mod2 W (+ yU q (proj₁ x))) ≡ v
    vEq q x le = trans (cong (λ y → mod2 W (+ mod2 W (+ y))) (yEx q x le))
                       (trans (cong (λ y → mod2 W (+ y)) (mod2-id W (up (ok-< (proj₁ x)) le))) (mod2-id W (up (ok-< (proj₁ x)) le)))

    evB : ∀ cop → (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
          ∀ {n va vb} qa qb (xa : Exact n va qa) (xb : Exact n vb qb) → n ℕ.≤ W →
          CS.eval (EBin cop (ECast TU (pe qa)) (ECast TU (pe qb))) ≡ CS.arith cop TU (+ va) (+ vb)
    evB cop eb qa qb xa xb le =
      trans (eb (ECast TU (pe qa)) (ECast TU (pe qb)))
      (trans (cong₂ (λ ma mb → ma >>= λ x → mb >>= λ y →
                       CS.arith cop (common (prom (suc j) TU) (prom (suc j) TU))
                         (num (common (prom (suc j) TU) (prom (suc j) TU)) (cast (common (prom (suc j) TU) (prom (suc j) TU)) (prom (suc j) TU) x))
                         (num (common (prom (suc j) TU) (prom (suc j) TU)) (cast (common (prom (suc j) TU) (prom (suc j) TU)) (prom (suc j) TU) y)))
                    (evC qa (proj₁ xa)) (evC qb (proj₁ xb)))
      (trans (cong (λ U → CS.arith cop (common U U) (num (common U U) (cast (common U U) U (cast U TU (yU qa (proj₁ xa)))))
                                                    (num (common U U) (cast (common U U) U (cast U TU (yU qb (proj₁ xb)))))) pT)
      (trans (cong (λ C → CS.arith cop C (num C (cast C TU (cast TU TU (yU qa (proj₁ xa))))) (num C (cast C TU (cast TU TU (yU qb (proj₁ xb))))))
                   (commonSame TU wS))
             (cong₂ (λ u w → CS.arith cop TU (+ u) (+ w)) (vEq qa xa le) (vEq qb xb le)))))

    divTy : ∀ cop → (∀ A B → CS.tyBin cop A B ≡ common A B) → ∀ qa qb →
            CS.tyOf (EBin cop (ECast TU (pe qa)) (ECast TU (pe qb))) ≡ TU
    divTy cop tb qa qb = trans (tb _ _) (trans (cong (λ U → common U U) pT) (commonSame TU wS))

    -- (an unsigned quotient or remainder: below 2^n, its own pattern)
    qOk : ∀ (e : CE) n q → n ℕ.≤ W → q < 2 ^ n → CS.tyOf e ≡ TU → CS.eval e ≡ just (mod2 W (+ q)) →
          Ok n q (MkP e TU false (+ n))
    qOk e n q le lt ty ev =
      ok ty (mod2 W (+ q)) ev
         (trans (cong (λ z → mod2 n (+ z)) (mod2-id W (up lt le))) (mod2-id n lt))
         (trans (cong (λ z → fits (Ty false (+ n)) (+ z)) (mod2-id W (up lt le))) (T-true (q ℕ.<ᵇ 2 ^ n) (<⇒<ᵇ lt)))
         wS (n , refl) (mod2-< W (+ q))

    div-ok : ∀ n va b qa qb → n ℕ.≤ W → (xa : Exact n va qa) (xb : Exact n (suc b) qb) →
             Ok n (va / suc b) (MkP (EBin CDiv (ECast TU (pe qa)) (ECast TU (pe qb))) TU false (+ n))
    div-ok n va b qa qb le xa xb =
      qOk _ n (va / suc b) le (≤-<-trans (m/n≤m va (suc b)) (ok-< (proj₁ xa))) (divTy CDiv (λ A B → refl) qa qb)
          (trans (evB CDiv (λ A B → refl) qa qb xa xb le) (cong (λ z → just (mod2 W z)) (+◃n≡+n (va / suc b))))

    mod-ok : ∀ n va b qa qb → n ℕ.≤ W → (xa : Exact n va qa) (xb : Exact n (suc b) qb) →
             Ok n (va % suc b) (MkP (EBin CMod (ECast TU (pe qa)) (ECast TU (pe qb))) TU false (+ n))
    mod-ok n va b qa qb le xa xb =
      qOk _ n (va % suc b) le (≤-<-trans (m%n≤m va (suc b)) (ok-< (proj₁ xa))) (divTy CMod (λ A B → refl) qa qb)
          (trans (evB CMod (λ A B → refl) qa qb xa xb le)
          (trans (cong (λ z → if fits TU z then just (conv TU (Sign.+ ◃ (va % suc b))) else nothing) (+◃n≡+n (va / suc b)))
          (trans (cong (λ t → if t then just (conv TU (Sign.+ ◃ (va % suc b))) else nothing)
                       (T-true (va / suc b ℕ.<ᵇ 2 ^ W) (<⇒<ᵇ (≤-<-trans (m/n≤m va (suc b)) (up (ok-< (proj₁ xa)) le)))))
                 (cong (λ z → just (mod2 W z)) (+◃n≡+n (va % suc b))))))

  -- ---------------------------------------------------------------------------
  -- What a printed expression is without running it: its type, shape and
  -- width (for the branch C does not evaluate: &&, ||, ?:)

  record Static (p : P) : Set where
    constructor st
    field
      stTy  : CS.tyOf (pe p) ≡ pt p
      stSh  : Shape (pt p)
      stPos : Σ ℕ (λ k → pw p ≡ + k)

  okSt : ∀ {n v p} → Ok n v p → Static p
  okSt o = st (Ok.okTy o) (Ok.okSh o) (Ok.okPos o)

  and1St : ∀ a → Static a → Static (AND1 a)
  and1St a sa = st (trans (cong (λ U → common U INT) (Static.stTy sa)) (sym (ctyEq (pt a) (Static.stSh sa))))
                   (subst Shape (sym (ctyEq (pt a) (Static.stSh sa))) (common-sh (pt a) INT (Static.stSh sa) (true , j , refl)))
                   (1 , refl)

  maskSt : ∀ m kz a → Static a → Static (MASKk m kz a)
  maskSt m kz a sa =
    st (trans (cong (λ U → common U (litTy (+ suc j) kz)) (Static.stTy sa)) (sym (cty2 (pt a) (litTy (+ suc j) kz) (Static.stSh sa) (litTySh kz))))
       (subst Shape (sym (cty2 (pt a) (litTy (+ suc j) kz) (Static.stSh sa) (litTySh kz))) (common-sh (pt a) (litTy (+ suc j) kz) (Static.stSh sa) (litTySh kz)))
       (suc m , refl)

  exactStSel : ∀ m a → Static a → ∀ b b2 →
               Static (HP.if b then a else (HP.if b2 then MASKk m (+ (2 ^ suc m) ℤ.- + 1) a
                         else MkP (ECast (tU m) (pe a)) (promote (+ suc j) (tU m)) false (+ suc m)))
  exactStSel m a sa true  b2    = sa
  exactStSel m a sa false true  = maskSt m _ a sa
  exactStSel m a sa false false = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  exactSt : ∀ m a → Static a → Static (exactP (+ suc j) (+ suc m) a)
  exactSt m a sa = exactStSel m a sa (HP.not (pneg a) HP.&& leI (pw a) (+ suc m)) ((m ℕ.<ᵇ 63) HP.&& HP.not (cTyW (+ suc m)))

  -- &&, ||: the right operand only when C evaluates it
  land-0 : 1 ℕ.≤ j → ∀ {n} qa qb → Exact n 0 qa → Ok 1 (bool false) (MkP (EBin CLAnd (pe qa) (pe qb)) INT false (+ 1))
  land-0 j1 qa qb xa = truthOk j1 (EBin CLAnd (pe qa) (pe qb)) false refl
    (cong (λ m → m >>= λ x → if x ℕ.≡ᵇ 0 then just 0 else (CS.eval (pe qb) >>= λ y → just (CS.truth (not (y ℕ.≡ᵇ 0))))) (exEv qa xa))

  land-s : 1 ℕ.≤ j → ∀ {n m} a vb qa qb → Exact n (suc a) qa → Exact m vb qb →
           Ok 1 (bool (not (vb ℕ.≡ᵇ 0))) (MkP (EBin CLAnd (pe qa) (pe qb)) INT false (+ 1))
  land-s j1 a vb qa qb xa xb = truthOk j1 (EBin CLAnd (pe qa) (pe qb)) (not (vb ℕ.≡ᵇ 0)) refl
    (cong₂ (λ m m2 → m >>= λ x → if x ℕ.≡ᵇ 0 then just 0 else (m2 >>= λ y → just (CS.truth (not (y ℕ.≡ᵇ 0))))) (exEv qa xa) (exEv qb xb))

  lor-s : 1 ℕ.≤ j → ∀ {n} a qa qb → Exact n (suc a) qa → Ok 1 (bool true) (MkP (EBin CLOr (pe qa) (pe qb)) INT false (+ 1))
  lor-s j1 a qa qb xa = truthOk j1 (EBin CLOr (pe qa) (pe qb)) true refl
    (cong (λ m → m >>= λ x → if x ℕ.≡ᵇ 0 then (CS.eval (pe qb) >>= λ y → just (CS.truth (not (y ℕ.≡ᵇ 0)))) else just 1) (exEv qa xa))

  lor-0 : 1 ℕ.≤ j → ∀ {n m} vb qa qb → Exact n 0 qa → Exact m vb qb →
          Ok 1 (bool (not (vb ℕ.≡ᵇ 0))) (MkP (EBin CLOr (pe qa) (pe qb)) INT false (+ 1))
  lor-0 j1 vb qa qb xa xb = truthOk j1 (EBin CLOr (pe qa) (pe qb)) (not (vb ℕ.≡ᵇ 0)) refl
    (cong₂ (λ m m2 → m >>= λ x → if x ℕ.≡ᵇ 0 then (m2 >>= λ y → just (CS.truth (not (y ℕ.≡ᵇ 0)))) else just 1) (exEv qa xa) (exEv qb xb))

  -- ?: the branch C evaluates; the other only for the common type
  shS : ∀ q → Static q → Shape (CS.tyOf (pe q))
  shS q sq = subst Shape (sym (Static.stTy sq)) (Static.stSh sq)

  ptCS : ∀ qa qb → Static qa → Static qb → commonTy (pt qa) (pt qb) ≡ selC qa qb
  ptCS qa qb sa sb = trans (ctyEq2 (pt qa) (pt qb) (Static.stSh sa) (Static.stSh sb)) (sym (cong₂ common (Static.stTy sa) (Static.stTy sb)))

  selOk : ∀ n v qc qa qb (sa : Static qa) (sb : Static qb) (y : ℕ) →
          CS.eval (ESel (pe qc) (pe qa) (pe qb)) ≡ just y →
          num (selC qa qb) y ≡ + v → v < 2 ^ n → y < 2 ^ ℤ.∣ tbits (selC qa qb) ∣ →
          Ok n v (MkP (ESel (pe qc) (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false (+ n))
  selOk n v qc qa qb sa sb y ev ny lt ylt =
    ok (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 (pt qa) (pt qb) (Static.stSh sa) (Static.stSh sb))))
       y ev
       (trans (cong (mod2 n) (trans (cong (λ U → num U y) (ptCS qa qb sa sb)) ny)) (mod2-id n lt))
       (trans (cong (fits (Ty false (+ n))) (trans (cong (λ U → num U y) (ptCS qa qb sa sb)) ny)) (T-true (v ℕ.<ᵇ 2 ^ n) (<⇒<ᵇ lt)))
       (subst Shape (sym (ctyEq2 (pt qa) (pt qb) (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       (n , refl)
       (subst (λ U → y < 2 ^ ℤ.∣ tbits U ∣) (sym (ptCS qa qb sa sb)) ylt)

  sel-a : ∀ {nc} n c va qc qa qb → Exact nc (suc c) qc → (xa : Exact n va qa) → Static qb →
          Ok n va (MkP (ESel (pe qc) (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false (+ n))
  sel-a n c va qc qa qb xc xa sb =
    selOk n va qc qa qb (okSt (proj₁ xa)) sb (cast (selC qa qb) (CS.tyOf (pe qa)) (Ok.okX (proj₁ xa)))
      (trans (cong (λ m → m >>= λ x → if x ℕ.≡ᵇ 0 then (CS.eval (pe qb) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qb)) y))
                                                 else (CS.eval (pe qa) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qa)) y))) (exEv qc xc))
             (cong (λ m → m >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qa)) y)) (Ok.okEv (proj₁ xa))))
      (opvalL (CS.tyOf (pe qa)) (CS.tyOf (pe qb)) (shTA qa (proj₁ xa)) (shS qb sb) (Ok.okX (proj₁ xa)) va (exNum qa xa) (okLt qa (proj₁ xa)))
      (ok-< (proj₁ xa))
      (mod2-< ℤ.∣ tbits (selC qa qb) ∣ (num (CS.tyOf (pe qa)) (Ok.okX (proj₁ xa))))

  sel-b : ∀ {nc} n vb qc qa qb → Exact nc 0 qc → Static qa → (xb : Exact n vb qb) →
          Ok n vb (MkP (ESel (pe qc) (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false (+ n))
  sel-b n vb qc qa qb xc sa xb =
    selOk n vb qc qa qb sa (okSt (proj₁ xb)) (cast (selC qa qb) (CS.tyOf (pe qb)) (Ok.okX (proj₁ xb)))
      (trans (cong (λ m → m >>= λ x → if x ℕ.≡ᵇ 0 then (CS.eval (pe qb) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qb)) y))
                                                 else (CS.eval (pe qa) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qa)) y))) (exEv qc xc))
             (cong (λ m → m >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qb)) y)) (Ok.okEv (proj₁ xb))))
      (opvalR (CS.tyOf (pe qa)) (CS.tyOf (pe qb)) (shS qa sa) (shTA qb (proj₁ xb)) (Ok.okX (proj₁ xb)) vb (exNum qb xb) (okLt qb (proj₁ xb)))
      (ok-< (proj₁ xb))
      (mod2-< ℤ.∣ tbits (selC qa qb) ∣ (num (CS.tyOf (pe qb)) (Ok.okX (proj₁ xb))))

  -- A conditional of branches that are not negative, as they are: its
  -- bound any W above the value.
  selOkW : ∀ n v u qc qa qb (W : ℤ) (sa : Static qa) (sb : Static qb) (y : ℕ) →
           CS.eval (ESel (pe qc) (pe qa) (pe qb)) ≡ just y →
           num (selC qa qb) y ≡ + u → mod2 n (+ u) ≡ v → Bound false W (+ u) → Σ ℕ (λ k → W ≡ + k) →
           y < 2 ^ ℤ.∣ tbits (selC qa qb) ∣ →
           Ok n v (MkP (ESel (pe qc) (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false W)
  selOkW n v u qc qa qb W sa sb y ev ny mv bw pw ylt =
    ok (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 (pt qa) (pt qb) (Static.stSh sa) (Static.stSh sb))))
       y ev
       (trans (cong (mod2 n) (trans (cong (λ U → num U y) (ptCS qa qb sa sb)) ny)) mv)
       (trans (cong (fits (Ty false W)) (trans (cong (λ U → num U y) (ptCS qa qb sa sb)) ny)) bw)
       (subst Shape (sym (ctyEq2 (pt qa) (pt qb) (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       pw
       (subst (λ U → y < 2 ^ ℤ.∣ tbits U ∣) (sym (ptCS qa qb sa sb)) ylt)

  selL-a : ∀ {nc} n c va u qc qa qb W → Exact nc (suc c) qc → (oa : Ok n va qa) → Static qb →
           num (pt qa) (Ok.okX oa) ≡ + u → Bound false W (+ u) → Σ ℕ (λ k → W ≡ + k) →
           Ok n va (MkP (ESel (pe qc) (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false W)
  selL-a n c va u qc qa qb W xc oa sb nu bw pw =
    selOkW n va u qc qa qb W (okSt oa) sb (cast (selC qa qb) (CS.tyOf (pe qa)) (Ok.okX oa))
      (trans (cong (λ m → m >>= λ x → if x ℕ.≡ᵇ 0 then (CS.eval (pe qb) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qb)) y))
                                                 else (CS.eval (pe qa) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qa)) y))) (exEv qc xc))
             (cong (λ m → m >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qa)) y)) (Ok.okEv oa)))
      (opvalL (CS.tyOf (pe qa)) (CS.tyOf (pe qb)) (shTA qa oa) (shS qb sb) (Ok.okX oa) u
              (trans (cong (λ T → num T (Ok.okX oa)) (Ok.okTy oa)) nu) (okLt qa oa))
      (trans (cong (mod2 n) (sym nu)) (Ok.okLow oa))
      bw pw
      (mod2-< ℤ.∣ tbits (selC qa qb) ∣ (num (CS.tyOf (pe qa)) (Ok.okX oa)))

  selL-b : ∀ {nc} n vb u qc qa qb W → Exact nc 0 qc → Static qa → (ob : Ok n vb qb) →
           num (pt qb) (Ok.okX ob) ≡ + u → Bound false W (+ u) → Σ ℕ (λ k → W ≡ + k) →
           Ok n vb (MkP (ESel (pe qc) (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false W)
  selL-b n vb u qc qa qb W xc sa ob nu bw pw =
    selOkW n vb u qc qa qb W sa (okSt ob) (cast (selC qa qb) (CS.tyOf (pe qb)) (Ok.okX ob))
      (trans (cong (λ m → m >>= λ x → if x ℕ.≡ᵇ 0 then (CS.eval (pe qb) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qb)) y))
                                                 else (CS.eval (pe qa) >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qa)) y))) (exEv qc xc))
             (cong (λ m → m >>= λ y → just (cast (selC qa qb) (CS.tyOf (pe qb)) y)) (Ok.okEv ob)))
      (opvalR (CS.tyOf (pe qa)) (CS.tyOf (pe qb)) (shS qa sa) (shTA qb ob) (Ok.okX ob) u
              (trans (cong (λ T → num T (Ok.okX ob)) (Ok.okTy ob)) nu) (okLt qb ob))
      (trans (cong (mod2 n) (sym nu)) (Ok.okLow ob))
      bw pw
      (mod2-< ℤ.∣ tbits (selC qa qb) ∣ (num (CS.tyOf (pe qb)) (Ok.okX ob)))

  -- (a count as an int literal)
  cntN : ∀ k → k < 2 ^ j → num INT (conv INT (+ k)) ≡ + k
  cntN k h = trans (cong (num INT) (mod2-id (suc j) (<-≤-trans h (^-monoʳ-≤ 2 (n≤1+n j))))) (signed-small (suc j) k h)

  -- x >> k of the value as a signed number of its width m + 1 (C's >> of a
  -- negative number: the implementations' arithmetic shift, as the model's);
  -- bounded by its promoted type's width
  sarCoreB : ∀ m w2 v p k B y → prom (suc j) (tS m) ≡ Ty true (+ suc w2) → suc m ℕ.≤ suc w2 → k < suc m →
             CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + k → (o : Ok (suc m) v p) →
             Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k))
                (MkP (EBin CShr (ECast (tS m) (pe p)) B) (Ty true (+ suc w2)) true (+ suc w2))
  sarCoreB m w2 v p k B y Tq le km eB nB o =
    ok Tq (mod2 (suc w2) (shiftRℤ (signed (suc m) v) k))
       (trans (cong (λ mm → mm >>= λ x → CS.eval B >>= λ y2 → CS.shiftR (prom (suc j) (tS m)) (num (prom (suc j) (tS m)) x) (num (CS.tyOf B) y2))
                    (Ok.okEv (castS-ok m v p o)))
       (trans (cong (λ mb → mb >>= λ y2 → CS.shiftR (prom (suc j) (tS m)) (num (prom (suc j) (tS m)) (castXS m p o)) (num (CS.tyOf B) y2)) eB)
       (trans (cong (CS.shiftR (prom (suc j) (tS m)) (num (prom (suc j) (tS m)) (castXS m p o))) nB)
       (trans (cong (λ z → CS.shiftR (prom (suc j) (tS m)) z (+ k))
                    (trans (cong (λ U → num U (castXS m p o)) (sym (promote-eq j true (suc m)))) (numXS m v p o)))
       (trans (cong (λ U → CS.shiftR U (signed (suc m) v) (+ k)) Tq)
              (cong (λ b → if b then nothing else just (mod2 (suc w2) (shiftRℤ (signed (suc m) v) k)))
                    (leF (suc w2) k (<-≤-trans km le))))))))
       (trans (mod2-signed le (mod2 (suc w2) (shiftRℤ (signed (suc m) v) k))) (mod2-mod2ℤ le (shiftRℤ (signed (suc m) v) k)))
       (signed-fits w2 (mod2 (suc w2) (shiftRℤ (signed (suc m) v) k)) (mod2-< (suc w2) (shiftRℤ (signed (suc m) v) k)))
       (true , w2 , refl) (suc w2 , refl) (mod2-< (suc w2) (shiftRℤ (signed (suc m) v) k))

  sarCore : ∀ m w2 v p k → prom (suc j) (tS m) ≡ Ty true (+ suc w2) → suc m ℕ.≤ suc w2 → k < suc m → k < 2 ^ j →
            (o : Ok (suc m) v p) →
            Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k))
               (MkP (EBin CShr (ECast (tS m) (pe p)) (ELit (+ k) INT)) (Ty true (+ suc w2)) true (+ suc w2))
  sarCore m w2 v p k Tq le km kj o = sarCoreB m w2 v p k (ELit (+ k) INT) (conv INT (+ k)) Tq le km refl (cntN k kj) o

  SarPB : ℕ → P → CE → P
  SarPB m p B = MkP (EBin CShr (ECast (tS m) (pe p)) B) (promote (+ suc j) (tS m)) true (tbits (promote (+ suc j) (tS m)))

  SarP : ℕ → P → ℕ → P
  SarP m p k = SarPB m p (ELit (+ k) INT)

  sarSelB : ∀ m v p k B y → k < suc m → CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + k → (o : Ok (suc m) v p) →
            ∀ b → (m ℕ.<ᵇ j) ≡ b → Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k)) (SarPB m p B)
  sarSelB m v p k B y km eB nB o true e =
    subst (Ok (suc m) _) (cong (λ U → MkP (EBin CShr (ECast (tS m) (pe p)) B) U true (tbits U))
                               (sym (trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) e))))
          (sarCoreB m j v p k B y (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) e) (ℕ.s≤s (<⇒≤ (<ᵇ⇒< m j (T≡ _ e)))) km eB nB o)
  sarSelB m v p k B y km eB nB o false e =
    subst (Ok (suc m) _) (cong (λ U → MkP (EBin CShr (ECast (tS m) (pe p)) B) U true (tbits U))
                               (sym (trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) e))))
          (sarCoreB m m v p k B y (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) e) ≤-refl km eB nB o)

  sar-okB : ∀ m v p k B y → k < suc m → CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + k → (o : Ok (suc m) v p) →
            Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k)) (SarPB m p B)
  sar-okB m v p k B y km eB nB o = sarSelB m v p k B y km eB nB o (m ℕ.<ᵇ j) refl

  sar-ok : ∀ m v p k → k < suc m → k < 2 ^ j → (o : Ok (suc m) v p) →
           Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k)) (SarP m p k)
  sar-ok m v p k km kj o = sar-okB m v p k (ELit (+ k) INT) (conv INT (+ k)) km refl (cntN k kj) o

  -- ---------------------------------------------------------------------------
  -- A load of m + 1 bits at an exact address: C's memory read there, in the
  -- unsigned type of the width (the environment's load is the machine's:
  -- the premise, as for the registers)

  loadX : ℕ → ℕ → ℕ
  loadX m r = cast (prom (suc j) (tU m)) (tU m) r

  numL : ∀ m r → r < 2 ^ suc m → num (promote (+ suc j) (tU m)) (loadX m r) ≡ + r
  numL m r lt = trans (cong (λ U → num U (loadX m r)) (promote-eq j false (suc m)))
                      (promNum j false m (+ r) (T-true (r ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ lt)))

  rltOf : ∀ m va r → mod2 (suc m) (+ load ρ (suc m) va) ≡ r → r < 2 ^ suc m
  rltOf m va r e = subst (_< 2 ^ suc m) e (mod2-< (suc m) (+ load ρ (suc m) va))

  load-ok : ∀ m {na} va q r → (xa : Exact na va q) → mod2 (suc m) (+ load ρ (suc m) va) ≡ r →
            Ok (suc m) r (MkP (ELoad (tU m) (pe q)) (promote (+ suc j) (tU m)) false (+ suc m))
  load-ok m va q r xa e =
    ok (sym (promote-eq j false (suc m))) (loadX m r)
       (trans (cong (λ mm → mm >>= λ x → just (cast (prom (suc j) (tU m)) (tU m) (mod2 (suc m) (+ load ρ (suc m) x)))) (exEv q xa))
              (cong (λ y → just (loadX m y)) e))
       (trans (cong (mod2 (suc m)) (numL m r (rltOf m va r e))) (mod2-id (suc m) (rltOf m va r e)))
       (trans (cong (fits (Ty false (+ suc m))) (numL m r (rltOf m va r e))) (T-true (r ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ (rltOf m va r e))))
       (promote-sh j false m) (suc m , refl)
       (subst (λ U → loadX m r < 2 ^ ℤ.∣ tbits U ∣) (sym (promote-eq j false (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (tU m)) ∣ (num (tU m) r)))

  -- ---------------------------------------------------------------------------
  -- Signed division: of the values as signed numbers of their width m + 1,
  -- in the promoted type (C's / truncates, as the IR's sdiv)

  arithDiv : ∀ t w a b x → sdivOf tdiv w a b ≡ just x → CS.arith CDiv t a b ≡ result t (tdiv a b)
  arithDiv t w a (+ zero)    x ()
  arithDiv t w a (+ suc d)   x e = refl
  arithDiv t w a -[1+ d ]    x e = refl

  -- (an operand cast to the signed type of the width, read in the promoted
  -- type T: its signed value)
  sNum : ∀ m w2 v p (o : Ok (suc m) v p) → prom (suc j) (tS m) ≡ Ty true (+ suc w2) →
         num (Ty true (+ suc w2)) (cast (Ty true (+ suc w2)) (Ty true (+ suc w2)) (castXS m p o)) ≡ signed (suc m) v
  sNum m w2 v p o Tq =
    trans (num-conv-sh (Ty true (+ suc w2)) (true , w2 , refl) (num (Ty true (+ suc w2)) (castXS m p o))
             (fitsSh (Ty true (+ suc w2)) (true , w2 , refl) (castXS m p o)
                (subst (λ U → castXS m p o < 2 ^ ℤ.∣ tbits U ∣) (trans (promote-eq j true (suc m)) Tq) (Ok.okXlt (castS-ok m v p o)))))
          (trans (cong (λ U → num U (castXS m p o)) (sym (trans (promote-eq j true (suc m)) Tq))) (numXS m v p o))

  sdivCore : ∀ m w2 va vb pa pb x → prom (suc j) (tS m) ≡ Ty true (+ suc w2) →
             (oa : Ok (suc m) va pa) (ob : Ok (suc m) vb pb) →
             sdivOf tdiv (suc m) (signed (suc m) va) (signed (suc m) vb) ≡ just x →
             fits (Ty true (+ suc w2)) (tdiv (signed (suc m) va) (signed (suc m) vb)) ≡ true →
             mod2 (suc m) (tdiv (signed (suc m) va) (signed (suc m) vb)) ≡ x →
             Ok (suc m) x (MkP (EBin CDiv (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) (Ty true (+ suc w2)) true (+ suc w2))
  sdivCore m w2 va vb pa pb x Tq oa ob e fT ex =
    ok (trans (cong (λ U → common U U) Tq) (commonSame (Ty true (+ suc w2)) (true , w2 , refl)))
       (mod2 (suc w2) (tdiv (signed (suc m) va) (signed (suc m) vb)))
       (trans (cong₂ (λ ma mb → ma >>= λ x1 → mb >>= λ y1 →
                        CS.arith CDiv (common (prom (suc j) (tS m)) (prom (suc j) (tS m)))
                          (num (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (cast (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (prom (suc j) (tS m)) x1))
                          (num (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (cast (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (prom (suc j) (tS m)) y1)))
                     (Ok.okEv (castS-ok m va pa oa)) (Ok.okEv (castS-ok m vb pb ob)))
       (trans (cong (λ U → CS.arith CDiv (common U U) (num (common U U) (cast (common U U) U (castXS m pa oa)))
                                                      (num (common U U) (cast (common U U) U (castXS m pb ob)))) Tq)
       (trans (cong (λ C → CS.arith CDiv C (num C (cast C (Ty true (+ suc w2)) (castXS m pa oa))) (num C (cast C (Ty true (+ suc w2)) (castXS m pb ob))))
                    (commonSame (Ty true (+ suc w2)) (true , w2 , refl)))
       (trans (cong₂ (CS.arith CDiv (Ty true (+ suc w2))) (sNum m w2 va pa oa Tq) (sNum m w2 vb pb ob Tq))
       (trans (arithDiv (Ty true (+ suc w2)) (suc m) (signed (suc m) va) (signed (suc m) vb) x e)
              (cong (λ b → if b then just (conv (Ty true (+ suc w2)) (tdiv (signed (suc m) va) (signed (suc m) vb))) else nothing) fT))))))
       (trans (cong (mod2 (suc m)) (num-conv-sh (Ty true (+ suc w2)) (true , w2 , refl) _ fT)) ex)
       (trans (cong (fits (Ty true (+ suc w2))) (num-conv-sh (Ty true (+ suc w2)) (true , w2 , refl) _ fT)) fT)
       (true , w2 , refl) (suc w2 , refl) (mod2-< (suc w2) (tdiv (signed (suc m) va) (signed (suc m) vb)))

  SDivP : ℕ → P → P → P
  SDivP m pa pb = MkP (EBin CDiv (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) (promote (+ suc j) (tS m)) true (tbits (promote (+ suc j) (tS m)))

  sdivSel : ∀ m va vb pa pb x → (oa : Ok (suc m) va pa) (ob : Ok (suc m) vb pb) → sdiv (suc m) va vb ≡ just x →
            ∀ b → (m ℕ.<ᵇ j) ≡ b → Ok (suc m) x (SDivP m pa pb)
  sdivSel m va vb pa pb x oa ob e true eb =
    subst (Ok (suc m) x) (cong (λ U → MkP (EBin CDiv (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) U true (tbits U))
                               (sym (trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb))))
          (sdivCore m j va vb pa pb x (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb) oa ob e
                    (widen j true m _ (<ᵇ⇒< m j (T≡ _ eb)) (proj₁ (sdivFits m (signed (suc m) va) (signed (suc m) vb) x (signed-fits m va (ok-< oa)) e)))
                    (proj₂ (sdivFits m (signed (suc m) va) (signed (suc m) vb) x (signed-fits m va (ok-< oa)) e)))
  sdivSel m va vb pa pb x oa ob e false eb =
    subst (Ok (suc m) x) (cong (λ U → MkP (EBin CDiv (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) U true (tbits U))
                               (sym (trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb))))
          (sdivCore m m va vb pa pb x (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb) oa ob e
                    (proj₁ (sdivFits m (signed (suc m) va) (signed (suc m) vb) x (signed-fits m va (ok-< oa)) e))
                    (proj₂ (sdivFits m (signed (suc m) va) (signed (suc m) vb) x (signed-fits m va (ok-< oa)) e)))

  sdiv-ok : ∀ m va vb pa pb x → (oa : Ok (suc m) va pa) (ob : Ok (suc m) vb pb) → sdiv (suc m) va vb ≡ just x →
            Ok (suc m) x (SDivP m pa pb)
  sdiv-ok m va vb pa pb x oa ob e = sdivSel m va vb pa pb x oa ob e (m ℕ.<ᵇ j) refl

  -- ---------------------------------------------------------------------------
  -- The signed remainder, as the quotient (C's % is defined where / is)

  arithMod : ∀ t w a b x → sdivOf tmod w a b ≡ just x →
             CS.arith CMod t a b ≡ (if fits t (tdiv a b) then just (conv t (tmod a b)) else nothing)
  arithMod t w a (+ zero)    x ()
  arithMod t w a (+ suc d)   x e = refl
  arithMod t w a -[1+ d ]    x e = refl

  SModP : ℕ → P → P → P
  SModP m pa pb = MkP (EBin CMod (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) (promote (+ suc j) (tS m)) true (tbits (promote (+ suc j) (tS m)))

  smodCore : ∀ m w2 va vb pa pb x → prom (suc j) (tS m) ≡ Ty true (+ suc w2) →
             (oa : Ok (suc m) va pa) (ob : Ok (suc m) vb pb) →
             sdivOf tmod (suc m) (signed (suc m) va) (signed (suc m) vb) ≡ just x →
             fits (Ty true (+ suc w2)) (tdiv (signed (suc m) va) (signed (suc m) vb)) ≡ true →
             fits (Ty true (+ suc w2)) (tmod (signed (suc m) va) (signed (suc m) vb)) ≡ true →
             mod2 (suc m) (tmod (signed (suc m) va) (signed (suc m) vb)) ≡ x →
             Ok (suc m) x (MkP (EBin CMod (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) (Ty true (+ suc w2)) true (+ suc w2))
  smodCore m w2 va vb pa pb x Tq oa ob e fTd fT ex =
    ok (trans (cong (λ U → common U U) Tq) (commonSame (Ty true (+ suc w2)) (true , w2 , refl)))
       (mod2 (suc w2) (tmod (signed (suc m) va) (signed (suc m) vb)))
       (trans (cong₂ (λ ma mb → ma >>= λ x1 → mb >>= λ y1 →
                        CS.arith CMod (common (prom (suc j) (tS m)) (prom (suc j) (tS m)))
                          (num (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (cast (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (prom (suc j) (tS m)) x1))
                          (num (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (cast (common (prom (suc j) (tS m)) (prom (suc j) (tS m))) (prom (suc j) (tS m)) y1)))
                     (Ok.okEv (castS-ok m va pa oa)) (Ok.okEv (castS-ok m vb pb ob)))
       (trans (cong (λ U → CS.arith CMod (common U U) (num (common U U) (cast (common U U) U (castXS m pa oa)))
                                                      (num (common U U) (cast (common U U) U (castXS m pb ob)))) Tq)
       (trans (cong (λ C → CS.arith CMod C (num C (cast C (Ty true (+ suc w2)) (castXS m pa oa))) (num C (cast C (Ty true (+ suc w2)) (castXS m pb ob))))
                    (commonSame (Ty true (+ suc w2)) (true , w2 , refl)))
       (trans (cong₂ (CS.arith CMod (Ty true (+ suc w2))) (sNum m w2 va pa oa Tq) (sNum m w2 vb pb ob Tq))
       (trans (arithMod (Ty true (+ suc w2)) (suc m) (signed (suc m) va) (signed (suc m) vb) x e)
              (cong (λ b → if b then just (conv (Ty true (+ suc w2)) (tmod (signed (suc m) va) (signed (suc m) vb))) else nothing) fTd))))))
       (trans (cong (mod2 (suc m)) (num-conv-sh (Ty true (+ suc w2)) (true , w2 , refl) _ fT)) ex)
       (trans (cong (fits (Ty true (+ suc w2))) (num-conv-sh (Ty true (+ suc w2)) (true , w2 , refl) _ fT)) fT)
       (true , w2 , refl) (suc w2 , refl) (mod2-< (suc w2) (tmod (signed (suc m) va) (signed (suc m) vb)))

  smodSel : ∀ m va vb pa pb x → (oa : Ok (suc m) va pa) (ob : Ok (suc m) vb pb) → smod (suc m) va vb ≡ just x →
            ∀ b → (m ℕ.<ᵇ j) ≡ b → Ok (suc m) x (SModP m pa pb)
  smodSel m va vb pa pb x oa ob e true eb =
    subst (Ok (suc m) x) (cong (λ U → MkP (EBin CMod (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) U true (tbits U))
                               (sym (trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb))))
          (smodCore m j va vb pa pb x (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb) oa ob e
                    (widen j true m _ (<ᵇ⇒< m j (T≡ _ eb)) (proj₁ (sdivFits m (signed (suc m) va) (signed (suc m) vb) _ (signed-fits m va (ok-< oa)) (smodDiv (suc m) (signed (suc m) va) (signed (suc m) vb) x e))))
                    (widen j true m _ (<ᵇ⇒< m j (T≡ _ eb)) (tmodFits m (signed (suc m) va) (signed (suc m) vb) (signed-fits m va (ok-< oa))))
                    (sdivVal tmod (suc m) (signed (suc m) va) (signed (suc m) vb) x e))
  smodSel m va vb pa pb x oa ob e false eb =
    subst (Ok (suc m) x) (cong (λ U → MkP (EBin CMod (ECast (tS m) (pe pa)) (ECast (tS m) (pe pb))) U true (tbits U))
                               (sym (trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb))))
          (smodCore m m va vb pa pb x (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) eb) oa ob e
                    (proj₁ (sdivFits m (signed (suc m) va) (signed (suc m) vb) _ (signed-fits m va (ok-< oa)) (smodDiv (suc m) (signed (suc m) va) (signed (suc m) vb) x e)))
                    (tmodFits m (signed (suc m) va) (signed (suc m) vb) (signed-fits m va (ok-< oa)))
                    (sdivVal tmod (suc m) (signed (suc m) va) (signed (suc m) vb) x e))

  smod-ok : ∀ m va vb pa pb x → (oa : Ok (suc m) va pa) (ob : Ok (suc m) vb pb) → smod (suc m) va vb ≡ just x →
            Ok (suc m) x (SModP m pa pb)
  smod-ok m va vb pa pb x oa ob e = smodSel m va vb pa pb x oa ob e (m ℕ.<ᵇ j) refl
