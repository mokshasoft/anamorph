-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- What the port's printer prints has its type, shape and width without
-- running it (plan 0.16, section 4, C6b): Static (Anamorph.C.PrintE.Sound)
-- of +, -, *, &, |, ^ at a demand, of widened operands, and of x >> k.
-- C does not evaluate the branch ?: does not take, so its typing comes
-- from here.
module Anamorph.C.PrintE.Sound.Static where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.C.Syntax using (CTy; Ty; CE; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CShr; CInv; CNeg; EBin; ECast; ELit; EVar; ELoad; EGlob; EPVar; EPAt; EUnk; EPIx; EIx; EUn; ESel; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (common; prom; CEnv)
open import Anamorph.Prim using (addI; maxI; minI; subI; bitLenI; leI; ltI; eqI; pow2; modI)
open import Anamorph.IR.Expr using (W; W32; W64; BinOp; Add; Sub; Mul; And; Or; Xor; UDiv; UMod; SDiv; SMod; UMulHi; SMulHi; Fp)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; natP; wideAt; modP; wideTy; castWP; widenP; widenTo; fix64; inW; inW2; wideOk; isLitE; litKeep; litOf; sameTy; u64; constP; litTy; swP; w1P; sgn1P; wAnd; addP; subP; mulP; andP; orP; arithP; maskNoop; nonnegP; capT; commonTy; negLit; bigLit; onesLit; invP; negP)
import Anamorph.C.PrintE as PE
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; cty2; common-sh; litTySh; promote-eq; promote-sh)
open import Anamorph.C.PrintE.Sound.Forms using (ptW; sameEq)
open import Anamorph.C.PrintE.Sound.Ops using (subN)
open import Anamorph.C.PrintE.Sound.BitCases using (gtF)
open import Anamorph.C.PrintE.Sound.Widen using (handR)
open import Anamorph.C.PrintE using (promote)
import Data.Nat.Properties as ℕP

-- ---------------------------------------------------------------------------
-- Widths not negative

NN : ℤ → Set
NN z = Σ ℕ (λ k → z ≡ + k)

nnAdd : ∀ {x y} → NN x → NN y → NN (addI x y)
nnAdd (a , refl) (b , refl) = a ℕ.+ b , refl

nnMaxS : ∀ a b c → (a ℕ.≤ᵇ b) ≡ c → NN (if c then + b else + a)
nnMaxS a b true  e = b , refl
nnMaxS a b false e = a , refl

nnMax : ∀ {x y} → NN x → NN y → NN (maxI x y)
nnMax (a , refl) (b , refl) = nnMaxS a b (a ℕ.≤ᵇ b) refl

nnMinS : ∀ a b c → (a ℕ.≤ᵇ b) ≡ c → NN (if c then + a else + b)
nnMinS a b true  e = a , refl
nnMinS a b false e = b , refl

nnMin : ∀ {x y} → NN x → NN y → NN (minI x y)
nnMin (a , refl) (b , refl) = nnMinS a b (a ℕ.≤ᵇ b) refl

nnIf : ∀ {x y} c → NN x → NN y → NN (HP.if c then x else y)
nnIf true  hx hy = hx
nnIf false hx hy = hy

nnBit : ∀ z → NN (bitLenI z)
nnBit (+ n)    = _ , refl
nnBit -[1+ _ ] = 0 , refl

nnSh : ∀ U → Shape U → NN (tbits U)
nnSh .(Ty s (+ suc m)) (s , m , refl) = suc m , refl

nnSw : ∀ p → NN (pw p) → NN (swP p)
nnSw p h = nnIf (pneg p) (nnMax (1 , refl) h) (nnAdd h (1 , refl))

module ST (j : ℕ) (ρ : CEnv)
          (pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32))
          (pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)) where
  open Meaning j ρ

  pos : ∀ {p} → Static p → NN (pw p)
  pos sp = Static.stPos sp

  -- ---------------------------------------------------------------------------
  -- Operators in the operands' common type

  natSt : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ a b neg w → Static a → Static b → NN w → Static (natP co a b neg w)
  natSt co tb a b neg w sa sb hw =
    st (trans (tb _ _) (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (cty2 (pt a) (pt b) (Static.stSh sa) (Static.stSh sb)))))
       (subst Shape (sym (cty2 (pt a) (pt b) (Static.stSh sa) (Static.stSh sb))) (common-sh (pt a) (pt b) (Static.stSh sa) (Static.stSh sb)))
       hw

  commonSh : ∀ a b → Static a → Static b → Shape (commonTy (pt a) (pt b))
  commonSh a b sa sb = subst Shape (sym (cty2 (pt a) (pt b) (Static.stSh sa) (Static.stSh sb))) (common-sh (pt a) (pt b) (Static.stSh sa) (Static.stSh sb))

  wideAtSt : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ a b → Static a → Static b → Static (wideAt co a b)
  wideAtSt co tb a b sa sb = natSt co tb a b false _ sa sb (nnSh _ (commonSh a b sa sb))

  -- (both operands converted to the wide type)
  modSel : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ (ea eb : CE) → ∀ c →
           Static (MkP (EBin co (ECast (HP.if c then Ty false (+ 32) else u64) ea) (ECast (HP.if c then Ty false (+ 32) else u64) eb))
                       (HP.if c then Ty false (+ 32) else u64) false (tbits (HP.if c then Ty false (+ 32) else u64)))
  modSel co tb ea eb true  = st (trans (tb _ _) (trans (cong (λ U → common U U) pT32) refl)) (false , 31 , refl) (32 , refl)
  modSel co tb ea eb false = st (trans (tb _ _) (trans (cong (λ U → common U U) pT64) refl)) (false , 63 , refl) (64 , refl)

  modPSt : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ n a b → Static (modP co n a b)
  modPSt co tb n a b = modSel co tb (pe a) (pe b) (leI n (+ 32))

  -- ---------------------------------------------------------------------------
  -- Widened operands

  castSt : ∀ w → prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w) → ∀ p → Static p → Static (castWP (+ suc w) p)
  castSt w pT p sp = st pT (false , w , refl) (nnIf (pneg p) (suc w , refl) (nnMin (suc w , refl) (pos sp)))

  litSel : ∀ w → prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w) → ∀ p k → Static p → ∀ c →
           Static (HP.if c then MkP (ELit k (Ty false (+ suc w))) (Ty false (+ suc w)) false (pw p) else castWP (+ suc w) p)
  litSel w pT p k sp true  = st refl (false , w , refl) (pos sp)
  litSel w pT p k sp false = castSt w pT p sp

  wUSt : ∀ w → prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w) → ∀ chk p → Static p → ∀ e →
         Static (HP.maybe (castWP (+ suc w) p)
                   (λ k → HP.if litKeep p k HP.&& (leI (pw p) (+ suc w) HP.&& chk) then MkP (ELit k (Ty false (+ suc w))) (Ty false (+ suc w)) false (pw p) else castWP (+ suc w) p)
                   (litOf e))
  wUSt w pT chk p sp (ELit k t)   = litSel w pT p k sp (litKeep p k HP.&& (leI (pw p) (+ suc w) HP.&& chk))
  wUSt w pT chk p sp (EVar _ _)   = castSt w pT p sp
  wUSt w pT chk p sp (ELoad _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EGlob _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EPVar _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EPAt _ _ _ _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EUnk _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EPIx _ _ _ _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EIx _ _ _ _ _ _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (ECast _ _)  = castSt w pT p sp
  wUSt w pT chk p sp (EBin _ _ _) = castSt w pT p sp
  wUSt w pT chk p sp (EUn _ _)    = castSt w pT p sp
  wUSt w pT chk p sp (ESel _ _ _) = castSt w pT p sp

  widenUSt : ∀ w → prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w) → ∀ chk p → Static p → Static (PE.widenU (+ suc w) chk p)
  widenUSt w pT chk p sp = wUSt w pT chk p sp (pe p)

  wPSel : ∀ p → Static p → ∀ c → Static (HP.if c then p else PE.widenU (+ 64) true p)
  wPSel p sp true  = sp
  wPSel p sp false = widenUSt 63 pT64 true p sp

  widenPSt : ∀ p → Static p → Static (widenP p)
  widenPSt p sp = wPSel p sp (sameTy (pt p) u64)

  wTSel2 : ∀ p → Static p → ∀ c → Static (HP.if c then p else PE.widenU (+ 32) (eqI (tbits (pt p)) (+ 32)) p)
  wTSel2 p sp true  = sp
  wTSel2 p sp false = widenUSt 31 pT32 (eqI (tbits (pt p)) (+ 32)) p sp

  wTSel : ∀ p → Static p → ∀ c →
          Static (HP.if c then widenP p
                  else (HP.if HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p)) then p else PE.widenU (+ 32) (eqI (tbits (pt p)) (+ 32)) p))
  wTSel p sp true  = widenPSt p sp
  wTSel p sp false = wTSel2 p sp (HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p)))

  widenToSt : ∀ nd p → Static p → Static (widenTo nd p)
  widenToSt nd p sp = wTSel p sp (ltI (+ 32) nd)

  f64Sel : ∀ nd p → Static p → ∀ c → Static (HP.if c then widenTo nd p else p)
  f64Sel nd p sp true  = widenToSt nd p sp
  f64Sel nd p sp false = sp

  fix64St : ∀ nd p → Static p → Static (fix64 nd p)
  fix64St nd p sp = f64Sel nd p sp (sgn (pt p) HP.&& eqI (tbits (pt p)) (+ 64))

  -- (inW: its four tries and the fallback)
  module InWS (co : COp) (tb : ∀ A B → CS.tyBin co A B ≡ common A B) (nd : ℤ) (a b : P) (sa : Static a) (sb : Static b) where
    wa : Static (widenTo nd a)
    wa = widenToSt nd a sa
    wb : Static (widenTo nd b)
    wb = widenToSt nd b sb
    s4 : ∀ c → Static (HP.if c then wideAt co (widenTo nd a) (widenTo nd b) else modP co nd a b)
    s4 true  = wideAtSt co tb _ _ wa wb
    s4 false = modPSt co tb nd a b
    s3 : ∀ c → Static (HP.if c then wideAt co (widenTo nd a) b
                       else (HP.if wideOk nd (widenTo nd a) (widenTo nd b) then wideAt co (widenTo nd a) (widenTo nd b) else modP co nd a b))
    s3 true  = wideAtSt co tb _ _ wa sb
    s3 false = s4 (wideOk nd (widenTo nd a) (widenTo nd b))
    s2 : ∀ c → Static (HP.if c then wideAt co a (widenTo nd b)
                       else (HP.if wideOk nd (widenTo nd a) b then wideAt co (widenTo nd a) b
                       else (HP.if wideOk nd (widenTo nd a) (widenTo nd b) then wideAt co (widenTo nd a) (widenTo nd b) else modP co nd a b)))
    s2 true  = wideAtSt co tb _ _ sa wb
    s2 false = s3 (wideOk nd (widenTo nd a) b)
    s1 : ∀ c → Static (HP.if c then wideAt co a b
                       else (HP.if isLitE (pe a) HP.&& wideOk nd a (widenTo nd b) then wideAt co a (widenTo nd b)
                       else (HP.if wideOk nd (widenTo nd a) b then wideAt co (widenTo nd a) b
                       else (HP.if wideOk nd (widenTo nd a) (widenTo nd b) then wideAt co (widenTo nd a) (widenTo nd b) else modP co nd a b))))
    s1 true  = wideAtSt co tb a b sa sb
    s1 false = s2 (isLitE (pe a) HP.&& wideOk nd a (widenTo nd b))

  inWSt : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ nd a b → Static a → Static b → Static (inW nd co a b)
  inWSt co tb nd a b sa sb = InWS.s1 co tb nd (fix64 nd a) (fix64 nd b) (fix64St nd a sa) (fix64St nd b sb) (wideOk nd (fix64 nd a) (fix64 nd b))

  -- ---------------------------------------------------------------------------
  -- The operators' choices

  sel2 : ∀ {x y : P} c → Static x → Static y → Static (HP.if c then x else y)
  sel2 true  sx sy = sx
  sel2 false sx sy = sy

  sel3 : ∀ {x y z : P} c1 c2 → Static x → Static y → Static z → Static (HP.if c1 then x else (HP.if c2 then y else z))
  sel3 true  c2    sx sy sz = sx
  sel3 false true  sx sy sz = sy
  sel3 false false sx sy sz = sz

  module OpS (nd : ℤ) (a b : P) (sa : Static a) (sb : Static b) where
    pa : NN (pw a)
    pa = pos sa
    pb : NN (pw b)
    pb = pos sb
    addSt : Static (addP nd a b)
    addSt = sel3 (nonnegP a b HP.&& leI (w1P a b) (capT (commonTy (pt a) (pt b))))
                 (sgn (commonTy (pt a) (pt b)) HP.&& leI (sgn1P a b) (tbits (commonTy (pt a) (pt b))))
                 (natSt CAdd (λ A B → refl) a b false (w1P a b) sa sb (nnAdd (nnMax pa pb) (1 , refl)))
                 (natSt CAdd (λ A B → refl) a b true (sgn1P a b) sa sb (nnAdd (nnMax (nnSw a pa) (nnSw b pb)) (1 , refl)))
                 (inWSt CAdd (λ A B → refl) nd a b sa sb)
    subSt : Static (subP nd a b)
    subSt = sel2 (sgn (commonTy (pt a) (pt b)) HP.&& leI (sgn1P a b) (tbits (commonTy (pt a) (pt b))))
                 (natSt CSub (λ A B → refl) a b true (sgn1P a b) sa sb (nnAdd (nnMax (nnSw a pa) (nnSw b pb)) (1 , refl)))
                 (inWSt CSub (λ A B → refl) nd a b sa sb)
    mulSt : Static (mulP nd a b)
    mulSt = sel3 (nonnegP a b HP.&& leI (addI (pw a) (pw b)) (capT (commonTy (pt a) (pt b))))
                 (sgn (commonTy (pt a) (pt b)) HP.&& leI (addI (swP a) (swP b)) (tbits (commonTy (pt a) (pt b))))
                 (natSt CMul (λ A B → refl) a b false (addI (pw a) (pw b)) sa sb (nnAdd pa pb))
                 (natSt CMul (λ A B → refl) a b true (addI (swP a) (swP b)) sa sb (nnAdd (nnSw a pa) (nnSw b pb)))
                 (inWSt CMul (λ A B → refl) nd a b sa sb)
    andSt : Static (andP nd a b)
    andSt = sel2 (HP.not (pneg a) HP.|| HP.not (pneg b))
                 (sel2 (maskNoop a b) sa (natSt CAnd (λ A B → refl) a b false (wAnd a b) sa sb (nnIf (pneg a) pb (nnIf (pneg b) pa (nnMin pa pb)))))
                 (sel2 (sgn (commonTy (pt a) (pt b)))
                       (natSt CAnd (λ A B → refl) a b true (maxI (swP a) (swP b)) sa sb (nnMax (nnSw a pa) (nnSw b pb)))
                       (inWSt CAnd (λ A B → refl) nd a b sa sb))
    orSt : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → Static (orP co nd a b)
    orSt co tb = sel3 (nonnegP a b) (sgn (commonTy (pt a) (pt b)))
                      (natSt co tb a b false (maxI (pw a) (pw b)) sa sb (nnMax pa pb))
                      (natSt co tb a b true (maxI (swP a) (swP b)) sa sb (nnMax (nnSw a pa) (nnSw b pb)))
                      (inWSt co tb nd a b sa sb)

  -- (a literal)
  constSt : ∀ w z → Static (constP (+ suc j) w z)
  constSt w z = st refl (litTySh {j} (modI z (pow2 (PE.wBits w)))) (nnBit (modI z (pow2 (PE.wBits w))))

  -- (~x and -x)
  invPSt : ∀ nd a → Static a → Static (invP nd a)
  invPSt nd a sa =
    sel2 (sgn (pt a)) (st (Static.stTy sa) (Static.stSh sa) (nnSw a (pos sa)))
         (st (Static.stTy (widenToSt nd a sa)) (Static.stSh (widenToSt nd a sa)) (nnSh _ (Static.stSh (widenToSt nd a sa))))

  negPSt : ∀ nd a → Static a → Static (negP nd a)
  negPSt nd a sa =
    sel2 (sgn (pt a) HP.&& ltI (swP a) (tbits (pt a))) (st (Static.stTy sa) (Static.stSh sa) (nnAdd (nnSw a (pos sa)) (1 , refl)))
         (st (Static.stTy (widenToSt nd a sa)) (Static.stSh (widenToSt nd a sa)) (nnSh _ (Static.stSh (widenToSt nd a sa))))

  -- (arithP: by the operator; Print.hs's x - k and ~x)
  arithSt : ∀ o co → PE.binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ n a b → Static a → Static b → Static (arithP (+ suc j) co n a b)
  arithSt Add co refl n a b sa sb = sel2 (bigLit n b) (OpS.subSt n a (negLit (+ suc j) n b) sa (constSt W64 (subI (pow2 n) (modI (HP.maybe (HP.Number.fromNat iNumberInteger 0) HP.id (litOf (pe b))) (pow2 n))))) (OpS.addSt n a b sa sb)
  arithSt Sub co refl n a b sa sb = OpS.subSt n a b sa sb
  arithSt Mul co refl n a b sa sb = OpS.mulSt n a b sa sb
  arithSt And co refl n a b sa sb = OpS.andSt n a b sa sb
  arithSt Or  co refl n a b sa sb = OpS.orSt n a b sa sb COr (λ A B → refl)
  arithSt Xor co refl n a b sa sb = sel2 (onesLit n b) (invPSt n a sa) (OpS.orSt n a b sa sb CXor (λ A B → refl))
  arithSt UDiv   co () n a b sa sb
  arithSt UMod   co () n a b sa sb
  arithSt SDiv   co () n a b sa sb
  arithSt SMod   co () n a b sa sb
  arithSt UMulHi co () n a b sa sb
  arithSt SMulHi co () n a b sa sb
  arithSt (Fp _) co () n a b sa sb

  -- (/ and % of exact operands, in their common type)
  divPSt : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ m a b → Static a → Static b → Static (PE.divP co (+ suc j) (+ suc m) a b)
  divPSt co tb m a b sa sb = natSt co tb _ _ false (+ suc m) (exactSt m a sa) (exactSt m b sb) (suc m , refl)

  -- ---------------------------------------------------------------------------
  -- x >> k (shrK) and x >> k signed (asSigned)

  shrSub : ∀ K a → Static a → leI (pw a) (+ K) ≡ false → NN (subI (pw a) (+ K))
  shrSub K a sa e =
    proj₁ (pos sa) ∸ K ,
    trans (cong (λ w → subI w (+ K)) (proj₂ (pos sa)))
          (subN (proj₁ (pos sa)) K (ℕP.<⇒≤ (gtF (proj₁ (pos sa)) K (subst (λ w → leI w (+ K) ≡ false) (proj₂ (pos sa)) e))))

  shrSel : ∀ K a → Static a → ∀ c → leI (pw a) (+ K) ≡ c →
           Static (HP.if c then constP (+ suc j) W32 (HP.Number.fromNat iNumberInteger 0)
                   else (HP.if ltI (+ K) (tbits (pt a)) then MkP (EBin CShr (pe a) (ELit (+ K) (PE.intT (+ suc j)))) (pt a) false (subI (pw a) (+ K))
                         else MkP (EBin CShr (pe (widenP a)) (ELit (+ K) (PE.intT (+ suc j)))) u64 false (subI (pw a) (+ K))))
  shrSel K a sa true  e = constSt W32 (HP.Number.fromNat iNumberInteger 0)
  shrSel K a sa false e =
    sel2 (ltI (+ K) (tbits (pt a))) (st (Static.stTy sa) (Static.stSh sa) (shrSub K a sa e))
         (st (trans (Static.stTy (widenPSt a sa)) (ptW a (Static.stSh sa))) (false , 63 , refl) (shrSub K a sa e))

  shrKSt : ∀ K a → Static a → Static (PE.shrK (+ suc j) (+ K) a)
  shrKSt K a sa = shrSel K a sa _ refl

  sarSel : ∀ m K a → Static a → ∀ c → (leI (swP a) (+ suc m) HP.&& sameTy (pt a) (promote (+ suc j) (Ty true (+ suc m)))) ≡ c →
           Static (MkP (EBin CShr (pe (HP.if c then a else MkP (ECast (Ty true (+ suc m)) (pe a)) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)))
                              (ELit (+ K) (PE.intT (+ suc j))))
                       (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sarSel m K a sa true  e =
    st (trans (Static.stTy sa) (sameEq (pt a) _ (Static.stSh sa) (promote-sh j true m) (handR (leI (swP a) (+ suc m)) _ e)))
       (promote-sh j true m) (nnSh _ (promote-sh j true m))
  sarSel m K a sa false e = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (nnSh _ (promote-sh j true m))

  sarSt : ∀ m K a → Static a →
          Static (MkP (EBin CShr (pe (PE.asSigned (+ suc j) (+ suc m) a)) (ELit (+ K) (PE.intT (+ suc j))))
                      (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sarSt m K a sa = sarSel m K a sa _ refl
