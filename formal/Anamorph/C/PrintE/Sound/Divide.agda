-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- ARM's division, printed by a helper of fwdec.h (fw_udiv, fw_sdiv): the
-- choice the IR has around the quotient (PrintE's divZ) has the helper's
-- value (DivE), and the helper's text has it too (DivC).
module Anamorph.C.PrintE.Sound.Divide where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (⊤)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _^_; _≡ᵇ_; _/_)
open import Data.Nat.Properties using (<⇒<ᵇ; ≤-<-trans)
open import Data.Nat.DivMod using (m/n≤m)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (mod2; sub; udiv; sdiv; sdivOf; isMin; tdiv; signed)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)
open import Anamorph.IR.Expr
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Range using (bind-just)
open import Anamorph.C.Syntax using (CTy; Ty; COp; CUdz; CSdz; EBin)
open import Anamorph.C.Int using (CEnv; cast; udz; sdz)
open import Anamorph.C.PrintE using (P; MkP; PCfg; pe; prD; intOp; hasV; isDz; isUDiv; isSDiv; dzP; divS; divZ)
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (T-true)
open import Anamorph.C.PrintE.Sound.TopBase using (hbind)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
import Anamorph.IR.Simplify.Value.Base as Value
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM

just-inj′ : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj′ refl = refl

-- A quotient that has a value is the numbers' quotient.
sdivOf-v : ∀ f w p q {v} → sdivOf f w p q ≡ just v → v ≡ mod2 w (f p q)
sdivOf-v f w p (+ zero)     ()
sdivOf-v f w p (+ suc n)    refl = refl
sdivOf-v f w p -[1+ zero ]  h = at (isMin w p) h
  where
    at : ∀ (t : Bool) {v} → (if t then nothing else just (mod2 w (f p -[1+ zero ]))) ≡ just v → v ≡ mod2 w (f p -[1+ zero ])
    at false refl = refl
    at true  ()
sdivOf-v f w p -[1+ suc n ] refl = refl

udz-< : ∀ x y → x < 2 ^ 32 → udz x y < 2 ^ 32
udz-< x zero    lt = ℕ.s≤s ℕ.z≤n
udz-< x (suc y) lt = ≤-<-trans (m/n≤m x (suc y)) lt

sdz-< : ∀ x y → sdz x y < 2 ^ 32
sdz-< x y = at (y ≡ᵇ 0) (y ≡ᵇ 4294967295)
  where
    at : ∀ (s t : Bool) → (if s then 0 else if t then mod2 32 (+ 0 ℤ.- + x) else mod2 32 (tdiv (signed 32 x) (signed 32 y))) < 2 ^ 32
    at true  _     = ℕ.s≤s ℕ.z≤n
    at false true  = mod2-< 32 (+ 0 ℤ.- + x)
    at false false = mod2-< 32 (tdiv (signed 32 x) (signed 32 y))

module DivE (M : Machine) where
  open IMeaning M

  Has : Expr → Set
  Has e = Σ ℕ (λ v → eval e ≡ just v)

  bin-has : ∀ o a b → intOp o ≡ true → Has a → Has b → Has (Bin o a b)
  bin-has o a b io (x , ea) (y , eb) = subst (λ m → Σ ℕ (λ v → m ≡ just v)) (sym (trans (cong (λ m → m >>= λ x′ → eval b >>= λ y′ → binOp o (bits (widthOf a)) x′ y′) ea) (cong (λ m → m >>= λ y′ → binOp o (bits (widthOf a)) x y′) eb))) (op o io)
    where
      op : ∀ o → intOp o ≡ true → Σ ℕ (λ v → binOp o (bits (widthOf a)) x y ≡ just v)
      op Add _ = _ , refl
      op Sub _ = _ , refl
      op Mul _ = _ , refl
      op And _ = _ , refl
      op Or  _ = _ , refl
      op Xor _ = _ , refl
      op UDiv ()
      op UMod ()
      op SDiv ()
      op SMod ()
      op UMulHi ()
      op SMulHi ()
      op (Fp _) ()

  map-has : ∀ (f : ℕ → ℕ) {m : Maybe ℕ} → Σ ℕ (λ v → m ≡ just v) → Σ ℕ (λ v → map f m ≡ just v)
  map-has f (x , refl) = f x , refl

  hasV-ok : ∀ e → hasV e ≡ true → Has e
  hasV-ok (Const _ _)   _ = _ , refl
  hasV-ok (RegE _)      _ = _ , refl
  hasV-ok (MemE w a)    h = map-has _ (hasV-ok a h)
  hasV-ok (Bin o a b)   h =
    let h2 = &&-r (intOp o) (hasV a HP.&& hasV b) h
    in bin-has o a b (&&-l (intOp o) _ h) (hasV-ok a (&&-l (hasV a) _ h2)) (hasV-ok b (&&-r (hasV a) _ h2))
  hasV-ok (Shift o a b) h = sh (hasV-ok a (&&-l (hasV a) _ h)) (hasV-ok b (&&-r (hasV a) _ h))
    where
      sh : Has a → Has b → Has (Shift o a b)
      sh (x , ea) hb = subst (λ m → Σ ℕ (λ v → m ≡ just v)) (sym (cong (λ m → m >>= λ x′ → map (shOp o (bits (widthOf a)) x′) (eval b)) ea)) (map-has _ hb)
  hasV-ok (ZExt _ a)    h = hasV-ok a h
  hasV-ok (SExt w a)    h = map-has _ (hasV-ok a h)
  hasV-ok (Trunc w a)   h = map-has _ (hasV-ok a h)
  hasV-ok (Rel _ _ _)   ()
  hasV-ok (Logic _ _ _) ()
  hasV-ok (Not _)       ()
  hasV-ok (Un _ _)      ()
  hasV-ok (Sel _ _ _)   ()
  hasV-ok (Unk _ _)     ()

  -- The test of the divisor against a constant.
  test : ∀ x q k {vq} → eval x ≡ eval (Rel Eq q (Const W32 k)) → eval q ≡ just vq → eval x ≡ just (bool (vq ≡ᵇ mod2 32 k))
  test x q k ex eq = trans ex (cong (λ m → m >>= λ a → just (mod2 32 k) >>= λ b → map bool (relOp Eq (bits (widthOf q)) a b)) eq)

  tested : ∀ x q k {vc} → eval x ≡ eval (Rel Eq q (Const W32 k)) → eval x ≡ just vc → Has q
  tested x q k ex ev = let (vq , eq , _) = bind-just (eval q) _ (trans (sym ex) ev) in vq , eq

  pick : ∀ x a b {vc v} → eval x ≡ just vc → eval (Sel x a b) ≡ just v → (if nonzero vc then eval a else eval b) ≡ just v
  pick x a b ex he = trans (sym (cong (λ m → m >>= λ c → if nonzero c then eval a else eval b) ex)) he

  quot : ∀ o p q {vp vq v} → widthOf p ≡ W32 → eval p ≡ just vp → eval q ≡ just vq → eval (Bin o p q) ≡ just v → binOp o 32 vp vq ≡ just v
  quot o p q {vp} {vq} wp ep eq he =
    trans (sym (cong (λ m → m >>= λ y → binOp o 32 vp y) eq))
      (trans (sym (trans (cong (λ m → m >>= λ x → eval q >>= λ y → binOp o (bits (widthOf p)) x y) ep)
                         (cong (λ u → eval q >>= λ y → binOp o (bits u) vp y) wp))) he)

  udz-ir : ∀ x a p q {vp v} → eval x ≡ eval (Rel Eq q (Const W32 (+ 0))) → eval a ≡ just 0 → widthOf p ≡ W32 → eval p ≡ just vp → vp < 2 ^ 32
         → eval (Sel x a (Bin UDiv p q)) ≡ just v → Σ ℕ (λ vq → eval q ≡ just vq ⊗ v ≡ udz vp vq)
  udz-ir x a p q {vp} {v} ex ea wp ep lt he =
    let (vc , evx , _) = bind-just (eval x) _ he
        (vq , eq) = tested x q (+ 0) ex evx
    in vq , eq , at vq eq (pick x a (Bin UDiv p q) (test x q (+ 0) ex eq) he)
    where
      at : ∀ vq → eval q ≡ just vq → (if nonzero (bool (vq ≡ᵇ 0)) then eval a else eval (Bin UDiv p q)) ≡ just v → v ≡ udz vp vq
      at zero    eq h = just-inj′ (trans (sym h) ea)
      at (suc n) eq h = trans (sym (just-inj′ (quot UDiv p q wp ep eq h))) (mod2-id 32 (udz-< vp (suc n) lt))

  sdz-ir : ∀ x a y m p q {vp v} → eval x ≡ eval (Rel Eq q (Const W32 (+ 0))) → eval a ≡ just 0
         → eval y ≡ eval (Rel Eq q (Const W32 (+ 4294967295))) → eval m ≡ eval (Bin Sub (Const W32 (+ 0)) p) → widthOf p ≡ W32 → eval p ≡ just vp
         → eval (Sel x a (Sel y m (Bin SDiv p q))) ≡ just v → Σ ℕ (λ vq → eval q ≡ just vq ⊗ v ≡ sdz vp vq)
  sdz-ir x a y m p q {vp} {v} ex ea ey em wp ep he =
    let (vc , evx , _) = bind-just (eval x) _ he
        (vq , eq) = tested x q (+ 0) ex evx
    in vq , eq , at vq eq (pick x a (Sel y m (Bin SDiv p q)) (test x q (+ 0) ex eq) he)
    where
      inner : ∀ vq → eval q ≡ just vq → ∀ t → (if nonzero (bool t) then eval m else eval (Bin SDiv p q)) ≡ just v
            → v ≡ (if t then mod2 32 (+ 0 ℤ.- + vp) else mod2 32 (tdiv (signed 32 vp) (signed 32 vq)))
      inner vq eq true  h = just-inj′ (trans (sym h) (trans em (cong (λ k → k >>= λ b → just (sub 32 0 b)) ep)))
      inner vq eq false h = sdivOf-v tdiv 32 (signed 32 vp) (signed 32 vq) (quot SDiv p q wp ep eq h)
      at : ∀ vq → eval q ≡ just vq → (if nonzero (bool (vq ≡ᵇ 0)) then eval a else eval (Sel y m (Bin SDiv p q))) ≡ just v → v ≡ sdz vp vq
      at zero    eq h = just-inj′ (trans (sym h) ea)
      at (suc n) eq h = inner (suc n) eq (suc n ≡ᵇ 4294967295) (pick y m (Bin SDiv p q) (test y q (+ 4294967295) ey eq) h)

module DivC (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ

  T32 : CTy
  T32 = Ty false (+ 32)

  dz-ok : ∀ (o : COp) (f : ℕ → ℕ → ℕ) → (∀ a b → CS.tyOf (EBin o a b) ≡ T32)
        → (∀ a b → CS.eval (EBin o a b) ≡ (CS.eval a >>= λ x → CS.eval b >>= λ y → just (f (cast T32 (CS.tyOf a) x) (cast T32 (CS.tyOf b) y))))
        → ∀ va vb qa qb → f va vb < 2 ^ 32 → Ok 32 va qa → Ok 32 vb qb → Ok 32 (f va vb) (MkP (EBin o (pe qa) (pe qb)) T32 false (+ 32))
  dz-ok o f ty ev va vb qa qb lt oa ob =
    ok (ty (pe qa) (pe qb)) (f va vb)
       (trans (ev (pe qa) (pe qb))
         (trans (cong (λ m → m >>= λ x → CS.eval (pe qb) >>= λ y → just (f (cast T32 (CS.tyOf (pe qa)) x) (cast T32 (CS.tyOf (pe qb)) y))) (Ok.okEv oa))
           (trans (cong (λ m → m >>= λ y → just (f (cast T32 (CS.tyOf (pe qa)) (Ok.okX oa)) (cast T32 (CS.tyOf (pe qb)) y))) (Ok.okEv ob))
                  (cong just (cong₂ f (inner 31 va qa oa) (inner 31 vb qb ob))))))
       (mod2-id 32 lt)
       (T-true (f va vb ℕ.<ᵇ 2 ^ 32) (<⇒<ᵇ lt))
       (false , 31 , refl)
       (32 , refl)
       lt

  udz-ok : ∀ va vb qa qb → va < 2 ^ 32 → Ok 32 va qa → Ok 32 vb qb → Ok 32 (udz va vb) (MkP (EBin CUdz (pe qa) (pe qb)) T32 false (+ 32))
  udz-ok va vb qa qb lt = dz-ok CUdz udz (λ _ _ → refl) (λ _ _ → refl) va vb qa qb (udz-< va vb lt)

  sdz-ok : ∀ va vb qa qb → Ok 32 va qa → Ok 32 vb qb → Ok 32 (sdz va vb) (MkP (EBin CSdz (pe qa) (pe qb)) T32 false (+ 32))
  sdz-ok va vb qa qb = dz-ok CSdz sdz (λ _ _ → refl) (λ _ _ → refl) va vb qa qb (sdz-< va vb)

-- The printer's case: where divZ prints, the choice is of 32 bits, and the
-- text has its value.
ifJ : ∀ (t : Bool) {X : HM.Maybe P} {p} → (HP.if t then X else HM.Nothing) ≡ HM.Just p → (t ≡ true) ⊗ (X ≡ HM.Just p)
ifJ true  h = refl , h
ifJ false ()

hJust : ∀ {x y : P} → HM.Just x ≡ HM.Just y → x ≡ y
hJust refl = refl

uOp : ∀ o → isUDiv o ≡ true → o ≡ UDiv
uOp UDiv   _ = refl
uOp Add    ()
uOp Sub    ()
uOp Mul    ()
uOp And    ()
uOp Or     ()
uOp Xor    ()
uOp UMod   ()
uOp SDiv   ()
uOp SMod   ()
uOp UMulHi ()
uOp SMulHi ()
uOp (Fp _) ()

sOp : ∀ o → isSDiv o ≡ true → o ≡ SDiv
sOp SDiv   _ = refl
sOp Add    ()
sOp Sub    ()
sOp Mul    ()
sOp And    ()
sOp Or     ()
sOp Xor    ()
sOp UMod   ()
sOp UDiv   ()
sOp SMod   ()
sOp UMulHi ()
sOp SMulHi ()
sOp (Fp _) ()

module DivP (M : Machine) (j : ℕ) (ρ : CEnv) (c : PCfg) where
  open IMeaning M using (eval)
  open Meaning j ρ
  open DivE M
  open DivC j ρ
  open Value M using (eqE-ok)

  -- (an operand of 32 bits, printed)
  IH32 : Expr → Set
  IH32 e = ∀ x p → eval e ≡ just x → prD c (+ 32) e ≡ HM.Just p → Ok 32 x p

  OpsIH : Expr → Set
  OpsIH (Bin o p q) = widthOf p ≡ W32 → IH32 p ⊗ IH32 q
  OpsIH _           = ⊤

  DivIH : Expr → Set
  DivIH (Bin o p q) = OpsIH (Bin o p q)
  DivIH (Sel y m d) = OpsIH d
  DivIH _           = ⊤

  dzP-st : ∀ o mp mq {p} → (∀ a b → CS.tyOf (EBin o a b) ≡ T32) → dzP o mp mq ≡ HM.Just p → Static p
  dzP-st o mp mq ty h =
    let (pp , _ , h1) = hbind mp _ h
        (pq , _ , h2) = hbind mq _ h1
    in subst Static (hJust h2) (st (ty (pe pp) (pe pq)) (false , 31 , refl) (32 , refl))

  divS-st : ∀ x a y m d {p} → divS c x a y m d ≡ HM.Just p → Static p
  divS-st x a y m (Bin o p q) h = dzP-st CSdz (prD c (+ 32) p) (prD c (+ 32) q) (λ _ _ → refl)
    (proj₂ (ifJ (isSDiv o HP.&& isDz x a p q HP.&& eqE y (Rel Eq q (Const W32 (+ 4294967295))) HP.&& eqE m (Bin Sub (Const W32 (+ 0)) p)) h))
  divS-st x a y m (Const _ _)   ()
  divS-st x a y m (RegE _)      ()
  divS-st x a y m (MemE _ _)    ()
  divS-st x a y m (Shift _ _ _) ()
  divS-st x a y m (Rel _ _ _)   ()
  divS-st x a y m (Logic _ _ _) ()
  divS-st x a y m (Not _)       ()
  divS-st x a y m (Un _ _)      ()
  divS-st x a y m (ZExt _ _)    ()
  divS-st x a y m (SExt _ _)    ()
  divS-st x a y m (Trunc _ _)   ()
  divS-st x a y m (Sel _ _ _)   ()
  divS-st x a y m (Unk _ _)     ()

  divZ-st : ∀ x a b {p} → divZ c x a b ≡ HM.Just p → Static p
  divZ-st x a (Bin o p q) h = dzP-st CUdz (prD c (+ 32) p) (prD c (+ 32) q) (λ _ _ → refl) (proj₂ (ifJ (isUDiv o HP.&& isDz x a p q) h))
  divZ-st x a (Sel y m d) h = divS-st x a y m d h
  divZ-st x a (Const _ _)   ()
  divZ-st x a (RegE _)      ()
  divZ-st x a (MemE _ _)    ()
  divZ-st x a (Shift _ _ _) ()
  divZ-st x a (Rel _ _ _)   ()
  divZ-st x a (Logic _ _ _) ()
  divZ-st x a (Not _)       ()
  divZ-st x a (Un _ _)      ()
  divZ-st x a (ZExt _ _)    ()
  divZ-st x a (SExt _ _)    ()
  divZ-st x a (Trunc _ _)   ()
  divZ-st x a (Unk _ _)     ()

  -- (the conditions of both, as values)
  dz-c : ∀ x a p q → isDz x a p q ≡ true →
         (eval x ≡ eval (Rel Eq q (Const W32 (+ 0)))) ⊗ ((eval a ≡ just 0) ⊗ (Has p ⊗ (widthOf p ≡ W32)))
  dz-c x a p q h =
    let h1 = &&-r (eqE x (Rel Eq q (Const W32 (+ 0)))) _ h
        h2 = &&-r (eqE a (Const W32 (+ 0))) _ h1
    in proj₁ (eqE-ok x _ (&&-l (eqE x (Rel Eq q (Const W32 (+ 0)))) _ h)) , proj₁ (eqE-ok a _ (&&-l (eqE a (Const W32 (+ 0))) _ h1))
       , hasV-ok p (&&-l (hasV p) _ h2) , eqW-sound (widthOf p) W32 (&&-r (hasV p) _ h2)

  udz-c : ∀ x a p q {v r} → isDz x a p q ≡ true → (widthOf p ≡ W32 → IH32 p ⊗ IH32 q) → eval (Sel x a (Bin UDiv p q)) ≡ just v →
          dzP CUdz (prD c (+ 32) p) (prD c (+ 32) q) ≡ HM.Just r → (widthOf p ≡ W32) ⊗ Ok 32 v r
  udz-c x a p q {v} {r} k ih he h =
    let (ex , ea , (vp , ep) , wp) = dz-c x a p q k
        (pp , epp , h1) = hbind (prD c (+ 32) p) _ h
        (pq , epq , h2) = hbind (prD c (+ 32) q) _ h1
        op = proj₁ (ih wp) vp pp ep epp
        (vq , eq , ev) = udz-ir x a p q ex ea wp ep (ok-< op) he
        oq = proj₂ (ih wp) vq pq eq epq
    in wp , subst (λ u → Ok 32 u r) (sym ev) (subst (Ok 32 (udz vp vq)) (hJust h2) (udz-ok vp vq pp pq (ok-< op) op oq))

  sdz-c : ∀ x a y m p q {v r} → isDz x a p q ≡ true → eqE y (Rel Eq q (Const W32 (+ 4294967295))) ≡ true → eqE m (Bin Sub (Const W32 (+ 0)) p) ≡ true →
          (widthOf p ≡ W32 → IH32 p ⊗ IH32 q) → eval (Sel x a (Sel y m (Bin SDiv p q))) ≡ just v →
          dzP CSdz (prD c (+ 32) p) (prD c (+ 32) q) ≡ HM.Just r → (widthOf m ≡ W32) ⊗ Ok 32 v r
  sdz-c x a y m p q {v} {r} k ky km ih he h =
    let (ex , ea , (vp , ep) , wp) = dz-c x a p q k
        (em , wm) = eqE-ok m (Bin Sub (Const W32 (+ 0)) p) km
        (pp , epp , h1) = hbind (prD c (+ 32) p) _ h
        (pq , epq , h2) = hbind (prD c (+ 32) q) _ h1
        (vq , eq , ev) = sdz-ir x a y m p q ex ea (proj₁ (eqE-ok y _ ky)) em wp ep he
    in wm , subst (λ u → Ok 32 u r) (sym ev)
              (subst (Ok 32 (sdz vp vq)) (hJust h2) (sdz-ok vp vq pp pq (proj₁ (ih wp) vp pp ep epp) (proj₂ (ih wp) vq pq eq epq)))

  divS-ok : ∀ x a y m d {v r} → OpsIH d → eval (Sel x a (Sel y m d)) ≡ just v → divS c x a y m d ≡ HM.Just r → (widthOf m ≡ W32) ⊗ Ok 32 v r
  divS-ok x a y m (Bin o p q) ih he h =
    let (k , h1) = ifJ _ h
        k1 = &&-r (isSDiv o) _ k
        k2 = &&-r (isDz x a p q) _ k1
    in sdz-c x a y m p q (&&-l (isDz x a p q) _ k1) (&&-l (eqE y (Rel Eq q (Const W32 (+ 4294967295)))) _ k2) (&&-r (eqE y (Rel Eq q (Const W32 (+ 4294967295)))) _ k2)
             ih (subst (λ u → eval (Sel x a (Sel y m (Bin u p q))) ≡ _) (sOp o (&&-l (isSDiv o) _ k)) he) h1
  divS-ok x a y m (Const _ _)   _ _ ()
  divS-ok x a y m (RegE _)      _ _ ()
  divS-ok x a y m (MemE _ _)    _ _ ()
  divS-ok x a y m (Shift _ _ _) _ _ ()
  divS-ok x a y m (Rel _ _ _)   _ _ ()
  divS-ok x a y m (Logic _ _ _) _ _ ()
  divS-ok x a y m (Not _)       _ _ ()
  divS-ok x a y m (Un _ _)      _ _ ()
  divS-ok x a y m (ZExt _ _)    _ _ ()
  divS-ok x a y m (SExt _ _)    _ _ ()
  divS-ok x a y m (Trunc _ _)   _ _ ()
  divS-ok x a y m (Sel _ _ _)   _ _ ()
  divS-ok x a y m (Unk _ _)     _ _ ()

  divZ-ok : ∀ x a b {v r} → DivIH b → eval (Sel x a b) ≡ just v → divZ c x a b ≡ HM.Just r → (widthOf b ≡ W32) ⊗ Ok 32 v r
  divZ-ok x a (Bin o p q) ih he h =
    let (k , h1) = ifJ _ h
    in udz-c x a p q (&&-r (isUDiv o) _ k) ih (subst (λ u → eval (Sel x a (Bin u p q)) ≡ _) (uOp o (&&-l (isUDiv o) _ k)) he) h1
  divZ-ok x a (Sel y m d) ih he h = divS-ok x a y m d ih he h
  divZ-ok x a (Const _ _)   _ _ ()
  divZ-ok x a (RegE _)      _ _ ()
  divZ-ok x a (MemE _ _)    _ _ ()
  divZ-ok x a (Shift _ _ _) _ _ ()
  divZ-ok x a (Rel _ _ _)   _ _ ()
  divZ-ok x a (Logic _ _ _) _ _ ()
  divZ-ok x a (Not _)       _ _ ()
  divZ-ok x a (Un _ _)      _ _ ()
  divZ-ok x a (ZExt _ _)    _ _ ()
  divZ-ok x a (SExt _ _)    _ _ ()
  divZ-ok x a (Trunc _ _)   _ _ ()
  divZ-ok x a (Unk _ _)     _ _ ()
