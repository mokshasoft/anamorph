-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- The rules of bin and sel keep every value:
-- Bin o a b ⊑ bin f o a b, of operands of one width, and
-- Sel c a b ⊑ sel f c a b. Each rule's rewrite is a lemma of
-- Value.BinSem; here each stands behind its guard. As in Typing: a lemma a
-- function, by its view; the fuel an argument, less where bin calls
-- itself.
open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)

module Anamorph.IR.Simplify.Value.Bin (M : Machine) (L : FloatLaws M) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (true; false) renaming (if_then_else_ to bif_then_else_)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans)

open import Haskell.Prim using (True; False)
open import Haskell.Prim.Bool using (_&&_; not)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
  using (Fuel; Done; More; bin; binAdd; binSub; binMul; binAnd; binOr; binXor; sel; notE;
         rZeroR; rZeroL; rOneR; rOneL; rMulZeroR; rMulZeroL; rMulMulR; rMulMulL; rAllOnes; rMask;
         rSubSelf; rSelf; rXorSelf; rUModL; rUModR; rSModL; rSModR; rAddConst; rAddAdd; rAddSub;
         rSubAdd; rSubSub; rAddShl; rAddMul; rAddMulOf; rSubShl; rAndAnd; rAndOr; rAndOrK; rOrAnds;
         rOrOrK; rOrAssocL; rOrAssocR; rAndAssocL; rAndAssocR; rAndSelL; rAndSelR; rOrSels; rOrSelsR;
         multiple; isK; isMask; stable; kOf; mayBits; ones; closed)
open import Anamorph.IR.Simplify.Views
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; kOf-t; bin-t; sel-t)
open import Anamorph.Prim using (eqI; andI; orI; ltI; pow2)
open import Anamorph.Word using (andN; orN)

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M
open import Anamorph.IR.Simplify.Value.BinSem M
open import Anamorph.IR.Simplify.Value.Logic M L using (notE-ok)

-- ---------------------------------------------------------------------------
-- The rules that call nothing

rZeroR-ok : ∀ o {w} a b n → a ∶ w → b ∶ w → RUnit o w 0 → Bin o a b ⊑ n → Bin o a b ⊑ rZeroR a b n
rZeroR-ok o a b n ta tb law k =
  if-elim (λ e → Bin o a b ⊑ e) (isK (+ 0) b) (λ g → unitR o 0 a b ta tb g law) (λ _ → k)

rZeroL-ok : ∀ o {w} a b n → a ∶ w → b ∶ w → LUnit o w 0 → Bin o a b ⊑ n → Bin o a b ⊑ rZeroL a b n
rZeroL-ok o a b n ta tb law k =
  if-elim (λ e → Bin o a b ⊑ e) (isK (+ 0) a) (λ g → unitL o 0 a b ta tb g law) (λ _ → k)

rOneR-ok : ∀ o {w} a b n → a ∶ w → b ∶ w → RUnit o w 1 → Bin o a b ⊑ n → Bin o a b ⊑ rOneR a b n
rOneR-ok o a b n ta tb law k =
  if-elim (λ e → Bin o a b ⊑ e) (isK (+ 1) b) (λ g → unitR o 1 a b ta tb g law) (λ _ → k)

rOneL-ok : ∀ o {w} a b n → a ∶ w → b ∶ w → LUnit o w 1 → Bin o a b ⊑ n → Bin o a b ⊑ rOneL a b n
rOneL-ok o a b n ta tb law k =
  if-elim (λ e → Bin o a b ⊑ e) (isK (+ 1) a) (λ g → unitL o 1 a b ta tb g law) (λ _ → k)

rMulZeroR-ok : ∀ {w} a b n → a ∶ w → b ∶ w → Bin Mul a b ⊑ n → Bin Mul a b ⊑ rMulZeroR a b n
rMulZeroR-ok {w} a b n ta tb k =
  if-elim (λ e → Bin Mul a b ⊑ e) (isK (+ 0) b && stable a)
    (λ g → zeroR Mul 0 a b ta tb (&&-l (isK (+ 0) b) (stable a) g) (mulR0 w)) (λ _ → k)

rMulZeroL-ok : ∀ {w} a b n → a ∶ w → b ∶ w → Bin Mul a b ⊑ n → Bin Mul a b ⊑ rMulZeroL a b n
rMulZeroL-ok {w} a b n ta tb k =
  if-elim (λ e → Bin Mul a b ⊑ e) (isK (+ 0) a && stable b)
    (λ g → zeroL Mul 0 a b ta tb (&&-l (isK (+ 0) a) (stable b) g) (mulL0 w)) (λ _ → k)

rSubSelf-ok : ∀ {w} a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rSubSelf a b n
rSubSelf-ok {w} a b n ta tb k =
  if-elim (λ e → Bin Sub a b ⊑ e) (eqE a b && stable a)
    (λ g → selfZ Sub a b ta (eqE-ok a b (&&-l (eqE a b) (stable a) g)) (subZ w)) (λ _ → k)

rSelf-ok : ∀ o {w} a b n → a ∶ w → b ∶ w → Idem o w → Bin o a b ⊑ n → Bin o a b ⊑ rSelf a b n
rSelf-ok o a b n ta tb law k =
  if-elim (λ e → Bin o a b ⊑ e) (eqE a b && stable a)
    (λ g → selfR o a b ta (eqE-ok a b (&&-l (eqE a b) (stable a) g)) law) (λ _ → k)

rXorSelf-ok : ∀ {w} a b n → a ∶ w → b ∶ w → Bin Xor a b ⊑ n → Bin Xor a b ⊑ rXorSelf a b n
rXorSelf-ok {w} a b n ta tb k =
  if-elim (λ e → Bin Xor a b ⊑ e) (eqE a b && stable a)
    (λ g → selfZ Xor a b ta (eqE-ok a b (&&-l (eqE a b) (stable a) g)) (xorZ w)) (λ _ → k)

rMulMulR-ok : ∀ {w a b n} → rMulMulR-V a b n → a ∶ w → b ∶ w → Bin Mul a b ⊑ n → Bin Mul a b ⊑ rMulMulR a b n
rMulMulR-ok {w} (rMulMulR-1 x _ _ _ _ _) (tBin tx (tConst {n = c} lc)) (tConst {n = k} lk) _ =
  nestR Mul Mul Mul x c k (+ c ℤ.* + k) tx lc lk (mulMulN w c k)
rMulMulR-ok (rMulMulR-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

rMulMulL-ok : ∀ {w a b n} → rMulMulL-V a b n → a ∶ w → b ∶ w → Bin Mul a b ⊑ n → Bin Mul a b ⊑ rMulMulL a b n
rMulMulL-ok (rMulMulL-1 _ _ x _ _ _) (tConst {n = k} lk) (tBin tx (tConst {n = c} lc)) _ = mulMulL x c k tx lc lk
rMulMulL-ok (rMulMulL-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

rAllOnes-ok : ∀ {w a b n} → rAllOnes-V a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAllOnes a b n
rAllOnes-ok {w} (rAllOnes-1 x _ _ _) ta (tConst {n = q} lq) k =
  if-elim (λ e → Bin And x (Const w (+ q)) ⊑ e) (eqI (+ q) (ones x)) (λ g → allOnes x q ta lq g) (λ _ → k)
rAllOnes-ok (rAllOnes-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

rMask-ok : ∀ {w a b n} → rMask-V a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rMask a b n
rMask-ok {w} (rMask-1 x _ _ _) ta (tConst {n = q} lq) k =
  if-elim (λ e → Bin And x (Const w (+ q)) ⊑ e) (eqI (andI (mayBits x) (+ q)) (mayBits x)) (λ g → mask1 x q ta lq g)
    (λ _ → if-elim (λ e → Bin And x (Const w (+ q)) ⊑ e) (eqI (andI (mayBits x) (+ q)) (+ 0) && stable x)
      (λ g → mask0 x q ta lq (&&-l (eqI (andI (mayBits x) (+ q)) (+ 0)) (stable x) g)) (λ _ → k))
rMask-ok (rMask-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

-- (the guard of the idioms: the same x, the same k)
idiomG : ∀ x x' k k' → (eqE x x' && eqI (+ k) (+ k')) ≡ True → eval x ≡ eval x' × k' ≡ k
idiomG x x' k k' g =
  proj₁ (eqE-ok x x' (&&-l (eqE x x') (eqI (+ k) (+ k')) g)) ,
  sym (+inj (eqI-ok (+ k) (+ k') (&&-r (eqE x x') (eqI (+ k) (+ k')) g)))

rUModL-ok : ∀ {w a b n} → rUModL-V a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rUModL a b n
rUModL-ok {w} (rUModL-1 x _ _ x' _ _ _) ta (tBin (tConst {n = k} lk) (tBin tx' (tConst {n = k'} lk'))) n =
  if-elim (λ e → Bin Sub x (Bin Mul (Const w (+ k)) (Bin UDiv x' (Const w (+ k')))) ⊑ e) (eqE x x' && eqI (+ k) (+ k'))
    (λ g → modL UDiv UMod x x' k k' ta tx' lk lk' (proj₁ (idiomG x x' k k' g)) (proj₂ (idiomG x x' k k' g)) (uIdiom w k))
    (λ _ → n)
rUModL-ok (rUModL-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

rUModR-ok : ∀ {w a b n} → rUModR-V a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rUModR a b n
rUModR-ok {w} (rUModR-1 x x' _ _ _ _ _) ta (tBin (tBin tx' (tConst {n = k'} lk')) (tConst {n = k} lk)) n =
  if-elim (λ e → Bin Sub x (Bin Mul (Bin UDiv x' (Const w (+ k'))) (Const w (+ k))) ⊑ e) (eqE x x' && eqI (+ k) (+ k'))
    (λ g → modR UDiv UMod x x' k k' ta tx' lk lk' (proj₁ (idiomG x x' k k' g)) (proj₂ (idiomG x x' k k' g)) (uIdiom w k))
    (λ _ → n)
rUModR-ok (rUModR-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

rSModL-ok : ∀ {w a b n} → rSModL-V a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rSModL a b n
rSModL-ok {w} (rSModL-1 x _ _ x' _ _ _) ta (tBin (tConst {n = k} lk) (tBin tx' (tConst {n = k'} lk'))) n =
  if-elim (λ e → Bin Sub x (Bin Mul (Const w (+ k)) (Bin SDiv x' (Const w (+ k')))) ⊑ e) (eqE x x' && eqI (+ k) (+ k'))
    (λ g → modL SDiv SMod x x' k k' ta tx' lk lk' (proj₁ (idiomG x x' k k' g)) (proj₂ (idiomG x x' k k' g)) (sIdiom w k))
    (λ _ → n)
rSModL-ok (rSModL-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

rSModR-ok : ∀ {w a b n} → rSModR-V a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rSModR a b n
rSModR-ok {w} (rSModR-1 x x' _ _ _ _ _) ta (tBin (tBin tx' (tConst {n = k'} lk')) (tConst {n = k} lk)) n =
  if-elim (λ e → Bin Sub x (Bin Mul (Bin SDiv x' (Const w (+ k'))) (Const w (+ k))) ⊑ e) (eqE x x' && eqI (+ k) (+ k'))
    (λ g → modR SDiv SMod x x' k k' ta tx' lk lk' (proj₁ (idiomG x x' k k' g)) (proj₂ (idiomG x x' k k' g)) (sIdiom w k))
    (λ _ → n)
rSModR-ok (rSModR-2 _ _ _ eq) _ _ k = ⊑-≡ eq k

-- ---------------------------------------------------------------------------
-- sel

ifCong : ∀ t {a a' b b' v} → a ⊑ a' → b ⊑ b' → (bif t then eval a else eval b) ≡ just v →
         (bif t then eval a' else eval b') ≡ just v
ifCong true  ka kb r = run ka r
ifCong false ka kb r = run kb r

selCong : ∀ c {a a' b b'} → a ⊑ a' → b ⊑ b' → Sel c a b ⊑ Sel c a' b'
selCong c {a} {a'} {b} {b'} ka kb =
  selVal c a b (λ n ec r → trans (selE c a' b' ec) (ifCong (nonzero n) {a} {a'} {b} {b'} ka kb r))

sel-ok′ : ∀ {w} f {c a b} → sel-V f c a b → c ∶ W1 → a ∶ w → b ∶ w → Sel c a b ⊑ sel f c a b
sel-ok′ f (sel-1 _ w2 _ a b) (tConst {n = kn} lk) ta tb =
  if-elim (λ e → Sel (Const w2 (+ kn)) a b ⊑ e) (eqI (+ kn) (+ 0)) (λ g → selK0 w2 kn a b lk g) (λ g → selK1 w2 kn a b lk g)
sel-ok′ f (sel-2 _ c a b eq) tc ta tb = ⊑-≡ eq
  (if-elim (λ e → Sel c a b ⊑ e) (eqE a b) (λ g → selSame c a b (proj₁ (eqE-ok a b g)))
    (λ _ → if-elim (λ e → Sel c a b ⊑ e) (eqW (widthOf a) W1 && isK (+ 1) a && isK (+ 0) b)
      (λ g → sel10 c a b tc (isK-E 1 ta (proj₂ (proj₁ (&&-3 (eqW (widthOf a) W1) (isK (+ 1) a) (isK (+ 0) b) g))))
                            (isK-E 0 tb (proj₂ (&&-3 (eqW (widthOf a) W1) (isK (+ 1) a) (isK (+ 0) b) g))))
      (λ _ → if-elim (λ e → Sel c a b ⊑ e) (eqW (widthOf a) W1 && isK (+ 0) a && isK (+ 1) b)
        (λ g → ⊑-trans (sel01 c a b tc (isK-E 0 ta (proj₂ (proj₁ (&&-3 (eqW (widthOf a) W1) (isK (+ 0) a) (isK (+ 1) b) g))))
                                       (isK-E 1 tb (proj₂ (&&-3 (eqW (widthOf a) W1) (isK (+ 0) a) (isK (+ 1) b) g))))
                       (notE-ok f c tc))
        (λ _ → ⊑-refl))))

sel-ok : ∀ {w} f c a b → c ∶ W1 → a ∶ w → b ∶ w → Sel c a b ⊑ sel f c a b
sel-ok f c a b tc ta tb = sel-ok′ f (sel-v f c a b) tc ta tb

-- ---------------------------------------------------------------------------
-- bin, and the rules that call it

mutual
  bin-ok : ∀ {w} f o a b → a ∶ w → b ∶ w → Bin o a b ⊑ bin f o a b
  bin-ok Done     o a b ta tb = ⊑-refl
  bin-ok (More f) o a b ta tb = binM-ok f (bin-v (More f) o a b) ta tb

  binM-ok : ∀ {w} f {o a b} → bin-V (More f) o a b → a ∶ w → b ∶ w → Bin o a b ⊑ bin (More f) o a b
  binM-ok f (bin-2 _ a b) ta tb = binAdd-ok f a b ta tb
  binM-ok f (bin-3 _ a b) ta tb = binSub-ok f a b ta tb
  binM-ok f (bin-4 _ a b) ta tb = binMul-ok f a b ta tb
  binM-ok f (bin-5 _ a b) ta tb = binAnd-ok f a b ta tb
  binM-ok f (bin-6 _ a b) ta tb = binOr-ok f a b ta tb
  binM-ok f (bin-7 _ a b) ta tb = binXor-ok f a b ta tb
  binM-ok f (bin-8 _ _ _ _ eq) ta tb = ⊑-≡ eq ⊑-refl

  binAdd-ok : ∀ {w} f a b → a ∶ w → b ∶ w → Bin Add a b ⊑ binAdd f a b
  binAdd-ok {w} f a b ta tb =
    rZeroR-ok Add a b _ ta tb (addR0 w) (rZeroL-ok Add a b _ ta tb (addL0 w) (rAddConst-ok f (rAddConst-v f a b _) ta tb
      (rAddAdd-ok f (rAddAdd-v f a b _) ta tb (rAddSub-ok f (rAddSub-v f a b _) ta tb
      (rAddShl-ok f (rAddShl-v f a b _) ta tb
      (rAddMulOf-ok f (rAddMulOf-v f (multiple a) (multiple b) _) ta tb
         (multiple-ok (multiple-v a) ta) (multiple-ok (multiple-v b) tb) ⊑-refl))))))

  binSub-ok : ∀ {w} f a b → a ∶ w → b ∶ w → Bin Sub a b ⊑ binSub f a b
  binSub-ok {w} f a b ta tb =
    rZeroR-ok Sub a b _ ta tb (subR0 w) (rSubAdd-ok f (rSubAdd-v f a b _) ta tb (rSubSub-ok f (rSubSub-v f a b _) ta tb
      (rSubSelf-ok a b _ ta tb (rUModL-ok (rUModL-v a b _) ta tb (rUModR-ok (rUModR-v a b _) ta tb
      (rSModL-ok (rSModL-v a b _) ta tb (rSModR-ok (rSModR-v a b _) ta tb
      (rSubShl-ok f (rSubShl-v f a b _) ta tb ⊑-refl))))))))

  binMul-ok : ∀ {w} f a b → a ∶ w → b ∶ w → Bin Mul a b ⊑ binMul f a b
  binMul-ok {w} f a b ta tb =
    rOneR-ok Mul a b _ ta tb (mulR1 w) (rOneL-ok Mul a b _ ta tb (mulL1 w) (rMulZeroR-ok a b _ ta tb
      (rMulZeroL-ok a b _ ta tb (rMulMulR-ok (rMulMulR-v a b _) ta tb (rMulMulL-ok (rMulMulL-v a b _) ta tb ⊑-refl)))))

  binAnd-ok : ∀ {w} f a b → a ∶ w → b ∶ w → Bin And a b ⊑ binAnd f a b
  binAnd-ok {w} f a b ta tb =
    rAllOnes-ok (rAllOnes-v a b _) ta tb (rAndAnd-ok f (rAndAnd-v f a b _) ta tb
      (rMask-ok (rMask-v a b _) ta tb (rAndOr-ok f (rAndOr-v f a b _) ta tb
      (rAndOrK-ok f (rAndOrK-v f a b _) ta tb (rAndAssocL-ok f (rAndAssocL-v f a b _) ta tb
      (rAndAssocR-ok f (rAndAssocR-v f a b _) ta tb (rAndSelL-ok f (rAndSelL-v f a b _) ta tb
      (rAndSelR-ok f (rAndSelR-v f a b _) ta tb (rSelf-ok And a b _ ta tb (andIdem w) ⊑-refl)))))))))

  binOr-ok : ∀ {w} f a b → a ∶ w → b ∶ w → Bin Or a b ⊑ binOr f a b
  binOr-ok {w} f a b ta tb =
    rZeroR-ok Or a b _ ta tb (orR0 w) (rZeroL-ok Or a b _ ta tb (orL0 w) (rOrAnds-ok f (rOrAnds-v f a b _) ta tb
      (rOrOrK-ok f (rOrOrK-v f a b _) ta tb (rOrAssocL-ok f (rOrAssocL-v f a b _) ta tb
      (rOrAssocR-ok f (rOrAssocR-v f a b _) ta tb (rOrSels-ok f (rOrSels-v f a b _) ta tb
      (rOrSelsR-ok f (rOrSelsR-v f a b _) ta tb (rSelf-ok Or a b _ ta tb (orIdem w) ⊑-refl))))))))

  binXor-ok : ∀ {w} f a b → a ∶ w → b ∶ w → Bin Xor a b ⊑ binXor f a b
  binXor-ok {w} f a b ta tb =
    rZeroR-ok Xor a b _ ta tb (xorR0 w) (rZeroL-ok Xor a b _ ta tb (xorL0 w) (rXorSelf-ok a b _ ta tb ⊑-refl))

  rAddConst-ok : ∀ {w} f {a b n} → rAddConst-V f a b n → a ∶ w → b ∶ w → Bin Add a b ⊑ n → Bin Add a b ⊑ rAddConst f a b n
  rAddConst-ok {w} f (rAddConst-1 _ _ _ y _) (tConst {n = p} lp) tb k =
    if-elim (λ e → Bin Add (Const w (+ p)) y ⊑ e) (not (closed y))
      (λ _ → ⊑-trans (addConst p y tb lp) (bin-ok f Add y (kOf y (+ p)) tb (kOf-t (+ p) tb))) (λ _ → k)
  rAddConst-ok f (rAddConst-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAddAdd-ok : ∀ {w} f {a b n} → rAddAdd-V f a b n → a ∶ w → b ∶ w → Bin Add a b ⊑ n → Bin Add a b ⊑ rAddAdd f a b n
  rAddAdd-ok {w} f (rAddAdd-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (nestR Add Add Add x p q (+ p ℤ.+ + q) tx lp lq (addAddN w p q))
            (bin-ok f Add x (kOf x (+ p ℤ.+ + q)) tx (kOf-t (+ p ℤ.+ + q) tx))
  rAddAdd-ok f (rAddAdd-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAddSub-ok : ∀ {w} f {a b n} → rAddSub-V f a b n → a ∶ w → b ∶ w → Bin Add a b ⊑ n → Bin Add a b ⊑ rAddSub f a b n
  rAddSub-ok {w} f (rAddSub-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (nestR Add Sub Add x p q (+ q ℤ.- + p) tx lp lq (addSubN w p q))
            (bin-ok f Add x (kOf x (+ q ℤ.- + p)) tx (kOf-t (+ q ℤ.- + p) tx))
  rAddSub-ok f (rAddSub-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rSubAdd-ok : ∀ {w} f {a b n} → rSubAdd-V f a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rSubAdd f a b n
  rSubAdd-ok {w} f (rSubAdd-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (nestR Sub Add Add x p q (+ p ℤ.- + q) tx lp lq (subAddN w p q))
            (bin-ok f Add x (kOf x (+ p ℤ.- + q)) tx (kOf-t (+ p ℤ.- + q) tx))
  rSubAdd-ok f (rSubAdd-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rSubSub-ok : ∀ {w} f {a b n} → rSubSub-V f a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rSubSub f a b n
  rSubSub-ok {w} f (rSubSub-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (nestR Sub Sub Sub x p q (+ p ℤ.+ + q) tx lp lq (subSubN w p q))
            (bin-ok f Sub x (kOf x (+ p ℤ.+ + q)) tx (kOf-t (+ p ℤ.+ + q) tx))
  rSubSub-ok f (rSubSub-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAddShl-ok : ∀ {w} f {a b n} → rAddShl-V f a b n → a ∶ w → b ∶ w → Bin Add a b ⊑ n → Bin Add a b ⊑ rAddShl f a b n
  rAddShl-ok {w} f (rAddShl-1 _ x x' _ _ _) ta (tShift tx' (tConst {w = u} {n = kn} lk)) k =
    if-elim (λ e → Bin Add x (Shift Shl x' (Const u (+ kn))) ⊑ e) (eqE x x' && ltI (+ 0) (+ kn) && ltI (+ kn) (+ 16))
      (λ g → ⊑-trans (addShl-ok x x' kn ta tx' lk (proj₁ (eqE-ok x x' (&&-l (eqE x x') (ltI (+ 0) (+ kn) && ltI (+ kn) (+ 16)) g))))
                     (bin-ok f Mul x (kOf x (pow2 (+ kn) ℤ.+ + 1)) ta (kOf-t (pow2 (+ kn) ℤ.+ + 1) ta)))
      (λ _ → k)
  rAddShl-ok f (rAddShl-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAddMulOf-ok : ∀ {w} f {a b m1 m2 n} → rAddMulOf-V f m1 m2 n → a ∶ w → b ∶ w → Mult w a m1 → Mult w b m2 →
                 Bin Add a b ⊑ n → Bin Add a b ⊑ rAddMulOf f m1 m2 n
  rAddMulOf-ok f {a} {b} (rAddMulOf-1 _ x c x' c' _) ta tb (mJ tx ka) (mJ tx' kb) k =
    if-elim (λ e → Bin Add a b ⊑ e) (eqE x x')
      (λ g → ⊑-trans (addMul-ok a b x x' c c' ta tx (proj₁ (eqE-ok x x' g)) ka kb)
                     (bin-ok f Mul x (kOf x (c ℤ.+ c')) tx (kOf-t (c ℤ.+ c') tx)))
      (λ _ → k)
  rAddMulOf-ok f (rAddMulOf-2 _ _ _ _ eq) _ _ _ _ k = ⊑-≡ eq k

  rSubShl-ok : ∀ {w} f {a b n} → rSubShl-V f a b n → a ∶ w → b ∶ w → Bin Sub a b ⊑ n → Bin Sub a b ⊑ rSubShl f a b n
  rSubShl-ok {w} f (rSubShl-1 _ x _ _ x' _) (tShift tx (tConst {w = u} {n = kn} lk)) tb k =
    if-elim (λ e → Bin Sub (Shift Shl x (Const u (+ kn))) x' ⊑ e) (eqE x x' && ltI (+ 0) (+ kn) && ltI (+ kn) (+ 16))
      (λ g → ⊑-trans (subShl-ok x kn x' tx lk (proj₁ (eqE-ok x x' (&&-l (eqE x x') (ltI (+ 0) (+ kn) && ltI (+ kn) (+ 16)) g))))
                     (bin-ok f Mul x (kOf x (pow2 (+ kn) ℤ.- + 1)) tx (kOf-t (pow2 (+ kn) ℤ.- + 1) tx)))
      (λ _ → k)
  rSubShl-ok f (rSubShl-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndAnd-ok : ∀ {w} f {a b n} → rAndAnd-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndAnd f a b n
  rAndAnd-ok {w} f (rAndAnd-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (nestR And And And x p q (+ andN p q) tx lp lq (andAndN w p q lp))
            (bin-ok f And x (kOf x (+ andN p q)) tx (kOf-t (+ andN p q) tx))
  rAndAnd-ok f (rAndAnd-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndOr-ok : ∀ {w} f {a b n} → rAndOr-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndOr f a b n
  rAndOr-ok {w} f (rAndOr-1 _ x y _ _ _) (tBin tx ty) (tConst {n = q} lq) k =
    if-elim (λ e → Bin And (Bin Or x y) (Const w (+ q)) ⊑ e) (eqI (andI (mayBits x) (+ q)) (+ 0) && stable x)
      (λ g → ⊑-trans (andOr1 x y q tx ty lq (&&-l (eqI (andI (mayBits x) (+ q)) (+ 0)) (stable x) g))
                     (bin-ok f And y (kOf y (+ q)) ty (kOf-t (+ q) ty)))
      (λ _ → if-elim (λ e → Bin And (Bin Or x y) (Const w (+ q)) ⊑ e) (eqI (andI (mayBits y) (+ q)) (+ 0) && stable y)
        (λ g → ⊑-trans (andOr2 x y q tx ty lq (&&-l (eqI (andI (mayBits y) (+ q)) (+ 0)) (stable y) g))
                       (bin-ok f And x (kOf x (+ q)) tx (kOf-t (+ q) tx)))
        (λ _ → k))
  rAndOr-ok f (rAndOr-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndOrK-ok : ∀ {w} f {a b n} → rAndOrK-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndOrK f a b n
  rAndOrK-ok {w} f (rAndOrK-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (andOrK x p q tx lp lq)
      (⊑-trans (binCongL Or (tBin {And} tx (kOf-t (+ q) tx)) (bin-t f And x (kOf x (+ q)) tx (kOf-t (+ q) tx))
                         (bin-ok f And x (kOf x (+ q)) tx (kOf-t (+ q) tx)))
        (bin-ok f Or (bin f And x (kOf x (+ q))) (kOf x (+ andN p q))
           (bin-t f And x (kOf x (+ q)) tx (kOf-t (+ q) tx)) (kOf-t (+ andN p q) tx)))
  rAndOrK-ok f (rAndOrK-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rOrAnds-ok : ∀ {w} f {a b n} → rOrAnds-V f a b n → a ∶ w → b ∶ w → Bin Or a b ⊑ n → Bin Or a b ⊑ rOrAnds f a b n
  rOrAnds-ok {w} f (rOrAnds-1 _ x _ _ x' _ _ _) (tBin tx (tConst {n = p} lp)) (tBin tx' (tConst {n = q} lq)) k =
    if-elim (λ e → Bin Or (Bin And x (Const w (+ p))) (Bin And x' (Const w (+ q))) ⊑ e) (eqE x x' && stable x)
      (λ g → ⊑-trans (orAnds x x' p q tx tx' lp lq (proj₁ (eqE-ok x x' (&&-l (eqE x x') (stable x) g))))
                     (bin-ok f And x (kOf x (+ orN p q)) tx (kOf-t (+ orN p q) tx)))
      (λ _ → k)
  rOrAnds-ok f (rOrAnds-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rOrOrK-ok : ∀ {w} f {a b n} → rOrOrK-V f a b n → a ∶ w → b ∶ w → Bin Or a b ⊑ n → Bin Or a b ⊑ rOrOrK f a b n
  rOrOrK-ok {w} f (rOrOrK-1 _ x _ _ _ _ _) (tBin tx (tConst {n = p} lp)) (tConst {n = q} lq) _ =
    ⊑-trans (nestR Or Or Or x p q (+ orN p q) tx lp lq (orOrN w p q lp lq))
            (bin-ok f Or x (kOf x (+ orN p q)) tx (kOf-t (+ orN p q) tx))
  rOrOrK-ok f (rOrOrK-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rOrAssocL-ok : ∀ {w} f {a b n} → rOrAssocL-V f a b n → a ∶ w → b ∶ w → Bin Or a b ⊑ n → Bin Or a b ⊑ rOrAssocL f a b n
  rOrAssocL-ok {w} f (rOrAssocL-1 _ x _ _ y _) (tBin tx (tConst {n = p} lp)) ty _ =
    ⊑-trans (orAssocL x p y tx ty lp)
      (⊑-trans (binCongL Or (tBin {Or} tx ty) (bin-t f Or x y tx ty) (bin-ok f Or x y tx ty))
               (bin-ok f Or (bin f Or x y) (kOf x (+ p)) (bin-t f Or x y tx ty) (kOf-t (+ p) tx)))
  rOrAssocL-ok f (rOrAssocL-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rOrAssocR-ok : ∀ {w} f {a b n} → rOrAssocR-V f a b n → a ∶ w → b ∶ w → Bin Or a b ⊑ n → Bin Or a b ⊑ rOrAssocR f a b n
  rOrAssocR-ok {w} f (rOrAssocR-1 _ x y _ _ _) tx (tBin ty (tConst {n = p} lp)) _ =
    ⊑-trans (orAssocR x y p tx ty lp)
      (⊑-trans (binCongL Or (tBin {Or} tx ty) (bin-t f Or x y tx ty) (bin-ok f Or x y tx ty))
               (bin-ok f Or (bin f Or x y) (kOf x (+ p)) (bin-t f Or x y tx ty) (kOf-t (+ p) tx)))
  rOrAssocR-ok f (rOrAssocR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndAssocL-ok : ∀ {w} f {a b n} → rAndAssocL-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndAssocL f a b n
  rAndAssocL-ok {w} f (rAndAssocL-1 _ x _ _ y _) (tBin tx (tConst {n = p} lp)) ty _ =
    ⊑-trans (andAssocL x p y tx ty lp)
      (⊑-trans (binCongL And (tBin {And} tx ty) (bin-t f And x y tx ty) (bin-ok f And x y tx ty))
               (bin-ok f And (bin f And x y) (kOf x (+ p)) (bin-t f And x y tx ty) (kOf-t (+ p) tx)))
  rAndAssocL-ok f (rAndAssocL-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndAssocR-ok : ∀ {w} f {a b n} → rAndAssocR-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndAssocR f a b n
  rAndAssocR-ok {w} f (rAndAssocR-1 _ x y _ _ _) tx (tBin ty (tConst {n = p} lp)) _ =
    ⊑-trans (andAssocR x y p tx ty lp)
      (⊑-trans (binCongL And (tBin {And} tx ty) (bin-t f And x y tx ty) (bin-ok f And x y tx ty))
               (bin-ok f And (bin f And x y) (kOf x (+ p)) (bin-t f And x y tx ty) (kOf-t (+ p) tx)))
  rAndAssocR-ok f (rAndAssocR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndSelL-ok : ∀ {w} f {a b n} → rAndSelL-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndSelL f a b n
  rAndSelL-ok {w} f (rAndSelL-1 _ c p q x _) (tSel tc tp tq) tx k =
    if-elim (λ e → Bin And (Sel c p q) x ⊑ e) (isMask p && isMask q && stable x)
      (λ _ → ⊑-trans (selDistL And c p q x tc tp tq tx (andCommL w))
        (⊑-trans (selCong c (bin-ok f And x p tx tp) (bin-ok f And x q tx tq))
                 (sel-ok f c (bin f And x p) (bin f And x q) tc (bin-t f And x p tx tp) (bin-t f And x q tx tq))))
      (λ _ → k)
  rAndSelL-ok f (rAndSelL-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rAndSelR-ok : ∀ {w} f {a b n} → rAndSelR-V f a b n → a ∶ w → b ∶ w → Bin And a b ⊑ n → Bin And a b ⊑ rAndSelR f a b n
  rAndSelR-ok {w} f (rAndSelR-1 _ x c p q _) tx (tSel tc tp tq) k =
    if-elim (λ e → Bin And x (Sel c p q) ⊑ e) (isMask p && isMask q && stable x)
      (λ _ → ⊑-trans (selDistR And c p q x tx)
        (⊑-trans (selCong c (bin-ok f And x p tx tp) (bin-ok f And x q tx tq))
                 (sel-ok f c (bin f And x p) (bin f And x q) tc (bin-t f And x p tx tp) (bin-t f And x q tx tq))))
      (λ _ → k)
  rAndSelR-ok f (rAndSelR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rOrSels-ok : ∀ {w} f {a b n} → rOrSels-V f a b n → a ∶ w → b ∶ w → Bin Or a b ⊑ n → Bin Or a b ⊑ rOrSels f a b n
  rOrSels-ok {w} f (rOrSels-1 _ c x z c' z' y _) (tSel tc tx tz) (tSel _ tz' ty) k =
    if-elim (λ e → Bin Or (Sel c x z) (Sel c' z' y) ⊑ e) (isK (+ 0) z && isK (+ 0) z' && eqE c c' && stable c)
      (λ g → ⊑-trans
        (orSels c c' x z z' y tc tx tz ty
           (proj₁ (eqE-ok c c' (&&-l (eqE c c') (stable c) (proj₂ (&&-3 (isK (+ 0) z) (isK (+ 0) z') (eqE c c' && stable c) g)))))
           (isK-E 0 tz (proj₁ (proj₁ (&&-3 (isK (+ 0) z) (isK (+ 0) z') (eqE c c' && stable c) g))))
           (isK-E 0 tz' (proj₂ (proj₁ (&&-3 (isK (+ 0) z) (isK (+ 0) z') (eqE c c' && stable c) g)))))
        (sel-ok f c x y tc tx ty))
      (λ _ → k)
  rOrSels-ok f (rOrSels-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  rOrSelsR-ok : ∀ {w} f {a b n} → rOrSelsR-V f a b n → a ∶ w → b ∶ w → Bin Or a b ⊑ n → Bin Or a b ⊑ rOrSelsR f a b n
  rOrSelsR-ok {w} f (rOrSelsR-1 _ c z y c' x z' _) (tSel tc tz ty) (tSel _ tx tz') k =
    if-elim (λ e → Bin Or (Sel c z y) (Sel c' x z') ⊑ e) (isK (+ 0) z && isK (+ 0) z' && eqE c c' && stable c)
      (λ g → ⊑-trans
        (orSelsR c c' x z z' y tc tz ty tx
           (proj₁ (eqE-ok c c' (&&-l (eqE c c') (stable c) (proj₂ (&&-3 (isK (+ 0) z) (isK (+ 0) z') (eqE c c' && stable c) g)))))
           (isK-E 0 tz (proj₁ (proj₁ (&&-3 (isK (+ 0) z) (isK (+ 0) z') (eqE c c' && stable c) g))))
           (isK-E 0 tz' (proj₂ (proj₁ (&&-3 (isK (+ 0) z) (isK (+ 0) z') (eqE c c' && stable c) g)))))
        (sel-ok f c x y tc tx ty))
      (λ _ → k)
  rOrSelsR-ok f (rOrSelsR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k
