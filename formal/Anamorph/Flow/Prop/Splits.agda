-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- What withSplits adds holds (plan 0.16, section 3): from constant halves
-- a constant whole, from a constant whole its halves, and a part that is
-- not of a split its low bits. By the register file's laws: a part reads as
-- its bits of the whole, a whole is what its halves are, and a register
-- written what it reads is unchanged.
module Anamorph.Flow.Prop.Splits where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse; _+_; _*_)
open import Haskell.Prim using (magic)
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _<_; _≤_; _∸_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Integer.Properties using (pos-*)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP
import Data.Empty as DE

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tConst)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.EvalI.Model using (modI-pos; divI-pow2; bitsI-ok; mod2I-okW; pow2-pos)
open import Anamorph.IR.Simplify using (cnst)
open import Anamorph.IR.Simplify.Typing using (cnst-t; eqW-sound)
open import Anamorph.Prim using (addI; mulI; modI; divI; pow2)
open import Anamorph.Word using (mod2; shiftRℕ)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Halves
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; partsAt)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Assign using (Links; sumW; l-regAt; l-split; l-parts; l-split-reg; l-split-w)
open import Anamorph.Flow.Prop.Stmts using (in-concatMap; hjust-inj; in-fromList; union-none; in-elem; elem-in)
import Anamorph.Flow.Prop.Flags as FL
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps using (Has; In; in-here; in-there; in-union; lookup-union)
import Anamorph.Prim.Names.Maps as MP
open import Haskell.Data.Maybe using (mapMaybe)
open import Data.Nat.Properties using (+-identityʳ; +-assoc; ≤-refl; ≤-trans; m≤m+n; n∸n≡0)
open import Data.Nat.Base using (s≤s; z≤n)

-- ---------------------------------------------------------------------------
-- The integers the code computes with, on naturals

mod-nat : ∀ n b → modI (+ n) (pow2 (+ b)) ≡ + mod2 b (+ n)
mod-nat n b = modI-pos (+ n) (2 ^ b) ⦃ pow2-pos b ⦄

div-nat : ∀ n b → divI (+ n) (pow2 (+ b)) ≡ + shiftRℕ n b
div-nat n b = divI-pow2 (+ n) b

djust-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
djust-inj refl = refl

-- The two lists' In: one.
mp→nm : ∀ {A : Set} {x : A} {xs : List A} → MP.In x xs → In x xs
mp→nm MP.in-here      = in-here
mp→nm (MP.in-there t) = in-there (mp→nm t)

nm→mp : ∀ {A : Set} {x : A} {xs : List A} → In x xs → MP.In x xs
nm→mp in-here      = MP.in-here
nm→mp (in-there t) = MP.in-there (nm→mp t)

-- The parts from an offset on, each at its lowest bit (Live's partsAt).
PF : Integer → List Reg → List (Integer HT.× Reg)
PF base qs = zip (scanl addI base (HP.map (λ p → bitsI (regW p)) qs)) qs

maybe-none-l : ∀ {A : Set} (m y : HM.Maybe A) → maybe y HM.Just m ≡ HM.Nothing → m ≡ HM.Nothing
maybe-none-l HM.Nothing  y h = refl
maybe-none-l (HM.Just b) y ()

-- Through an if, a list or nothing.
in-if : ∀ {A : Set} {x : A} (c : Bool) (xs : List A) → In x (if c then xs else []) → In x xs
in-if True  xs t = t
in-if False xs ()

null-nil : ∀ {A : Set} (xs : List A) → null xs ≡ True → xs ≡ []
null-nil []      e = refl
null-nil (x ∷ xs) ()

-- Where an if gave something, it held.
null-T : ∀ {A B : Set} {x : B} (xs : List A) {ys : List B} → In x (if null xs then ys else []) → null xs ≡ True
null-T []       t = refl
null-T (y ∷ xs) ()

-- What a constant reads: one of the list.
const-in : ∀ (k h : String) (e : Expr) (v : Integer) → In (HT._,_ h v) (constVal k e) → (h ≡ k) × Σ W (λ w′ → e ≡ Const w′ v)
const-in k .k (Const w′ v) .v in-here = refl , w′ , refl
const-in k h (Const w′ v′) v (in-there ())
const-in k h (RegE r)      v ()
const-in k h (MemE w a)    v ()
const-in k h (Bin o a b)   v ()
const-in k h (Shift o a b) v ()
const-in k h (Rel o a b)   v ()
const-in k h (Logic o a b) v ()
const-in k h (Not a)       v ()
const-in k h (Un o a)      v ()
const-in k h (ZExt w a)    v ()
const-in k h (SExt w a)    v ()
const-in k h (Trunc w a)   v ()
const-in k h (Sel c a b)   v ()
const-in k h (Unk w s)     v ()

-- What Haskell's lookup finds is in the list.
look-here : ∀ {B : Set} {h k : String} {v y : B} {xs : List (String HT.× B)} → h ≡ k → v ≡ y → In (HT._,_ h y) (HT._,_ k v ∷ xs)
look-here refl refl = in-here

look-c : ∀ {B : Set} (h k : String) (v : B) (xs : List (String HT.× B)) {y : B}
       → (lookup h xs ≡ HM.Just y → In (HT._,_ h y) xs)
       → (c : Bool) → (h == k) ≡ c → (if c then HM.Just v else lookup h xs) ≡ HM.Just y → In (HT._,_ h y) (HT._,_ k v ∷ xs)
look-c h k v xs ih True  c e = look-here (equality h k c) (hjust-inj e)
look-c h k v xs ih False c e = in-there (ih e)

look-in : ∀ {B : Set} (h : String) (xs : List (String HT.× B)) {y : B} → lookup h xs ≡ HM.Just y → In (HT._,_ h y) xs
look-in h []                 ()
look-in h (HT._,_ k v ∷ xs) e = look-c h k v xs (look-in h xs) (h == k) refl e

module Splits (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (LK : Links cfg pc)
              (n-reg : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n)
              (n-rnf : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.Fresh cfg pc F RF n → HP.⊥)
              (n-rnr : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.NoRet cfg pc F RF n)
              (n-fit : ∀ n r → pcRegAt pc n ≡ HM.Just r → RegFile.Fits RF r) where
  open RegFile RF renaming (halves to halves-law)
  open Rels cfg pc F RF

  -- -------------------------------------------------------------------------
  -- A constant binding of a register of the model

  const-val : ∀ {σ₁ σ₂} (n : String) (c : Integer) (r : Reg) → regName r ≡ n
            → mod2 (bits (regW r)) c ≡ mod2 (bits (regW r)) (regs σ₁ n) → ev (hyb σ₁ σ₂) (cnst (regW r) c) ≡ ev σ₁ (RegE r)
  const-val {σ₁} n c r nr V =
    cong just (trans (cong (mod2 (bits (regW r))) (mod2I-okW (regW r) c))
                     (trans (mod2-mod2 (bits (regW r)) c) (trans V (cong (λ z → mod2 (bits (regW r)) (regs σ₁ z)) (sym nr)))))

  const-one : ∀ {σ₁ σ₂} (n : String) (c : Integer) (r : Reg) → pcRegAt pc n ≡ HM.Just r
            → mod2 (bits (regW r)) c ≡ mod2 (bits (regW r)) (regs σ₁ n)
            → ∀ k b → In (HT._,_ k b) (HT._,_ n (MkBind r (cnst (regW r) c)) ∷ []) → BindOK k b σ₁ σ₂
  const-one {σ₁} {σ₂} n c r e V .n .(MkBind r (cnst (regW r) c)) in-here =
    bind-ok (n-reg n r e) (n-rnf n r e) (n-rnr n r e) (cnst-t (regW r) c)
            (λ q kf pq → cong regW (hjust-inj (trans (sym e) pq))) (const-val {σ₁} {σ₂} n c r (n-reg n r e) V) (n-fit n r e)
  const-one n c r e V k b (in-there ())

  const-m : ∀ {σ₁ σ₂} (n : String) (c : Integer) → (∀ r → pcRegAt pc n ≡ HM.Just r → mod2 (bits (regW r)) c ≡ mod2 (bits (regW r)) (regs σ₁ n))
          → (m : HM.Maybe Reg) → pcRegAt pc n ≡ m → ∀ k b → In (HT._,_ k b) (maybe [] (regBind n c) m) → BindOK k b σ₁ σ₂
  const-m n c V HM.Nothing  e k b ()
  const-m n c V (HM.Just r) e k b t = const-one n c r e (V r e) k b t

  -- What constB binds holds, where its value is what the register reads.
  const-ok : ∀ {σ₁ σ₂} (n : String) (c : Integer) → (∀ r → pcRegAt pc n ≡ HM.Just r → mod2 (bits (regW r)) c ≡ mod2 (bits (regW r)) (regs σ₁ n))
           → ∀ k b → In (HT._,_ k b) (constB pc n c) → BindOK k b σ₁ σ₂
  const-ok n c V k b t = const-m n c V (pcRegAt pc n) refl k b t

  -- -------------------------------------------------------------------------
  -- A constant the environment has, of a register at the model's width

  CF : St → String → Integer → Set
  CF σ₁ h v = Σ Reg (λ q → pcRegAt pc h ≡ HM.Just q × Σ ℕ (λ n → (v ≡ + n) × ((n < 2 ^ bits (regW q)) × (mod2 (bits (regW q)) (regs σ₁ h) ≡ n))))

  model-w : ∀ (k : String) (b : Bind) (m : HM.Maybe Reg) → pcRegAt pc k ≡ m → maybe False (λ q → eqW (regW (bReg b)) (regW q)) m ≡ True
          → Σ Reg (λ q → pcRegAt pc k ≡ HM.Just q × regW (bReg b) ≡ regW q)
  model-w k b HM.Nothing  e ()
  model-w k b (HM.Just q) e h = q , e , eqW-sound (regW (bReg b)) (regW q) h

  cf-ty : ∀ {σ₁ σ₂} (k : String) (r : Reg) (w′ : W) (v : Integer) (q : Reg) → pcRegAt pc k ≡ HM.Just q → regW r ≡ regW q
        → regName r ≡ k → ev (hyb σ₁ σ₂) (Const w′ v) ≡ ev σ₁ (RegE r) → Const w′ v ∶ regW r → CF σ₁ k v
  cf-ty {σ₁} k r .(regW r) .(+ n) q pq wq nk ev-eq (tConst {n = n} lt) =
    q , pq , n , refl , subst (λ x → n < 2 ^ bits x) wq lt ,
    trans (cong₂ (λ x y → mod2 (bits x) (regs σ₁ y)) (sym wq) (sym nk))
          (sym (trans (sym (mod2-id (bits (regW r)) lt)) (djust-inj (trans ev-eq refl))))

  cf-d : ∀ {σ₁ σ₂} (k h : String) (b : Bind) (v : Integer) → BindOK k b σ₁ σ₂
       → Σ Reg (λ q → pcRegAt pc k ≡ HM.Just q × regW (bReg b) ≡ regW q) → (h ≡ k) × Σ W (λ w′ → bVal b ≡ Const w′ v) → CF σ₁ h v
  cf-d {σ₁} {σ₂} k .k b v B (q , pq , wq) (refl , w′ , e) =
    cf-ty {σ₁} {σ₂} k (bReg b) w′ v q pq wq (b-key B) (subst (λ x → ev (hyb σ₁ σ₂) x ≡ ev σ₁ (RegE (bReg b))) e (b-val B))
          (subst (λ x → x ∶ regW (bReg b)) e (b-ty B))

  cf-c : ∀ {σ₁ σ₂} (k h : String) (b : Bind) (v : Integer) → BindOK k b σ₁ σ₂ → (c : Bool) → modelW pc k b ≡ c
       → In (HT._,_ h v) (if c then constVal k (bVal b) else []) → CF σ₁ h v
  cf-c k h b v B True  c t = cf-d k h b v B (model-w k b (pcRegAt pc k) refl c) (const-in k h (bVal b) v t)
  cf-c k h b v B False c ()

  cf-kb : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ h v → Σ (String HT.× Bind) (λ kb → In kb env × In (HT._,_ h v) (constAt pc (HT.fst kb) (HT.snd kb)))
        → CF σ₁ h v
  cf-kb K h v (HT._,_ k b , i , t) = cf-c k h b v (r-bind K k b i) (modelW pc k b) refl t

  consts-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ h v → In (HT._,_ h v) (consts pc env) → CF σ₁ h v
  consts-ok {env = env} K h v t = cf-kb K h v (in-concatMap (λ kb → constAt pc (HT.fst kb) (HT.snd kb)) env t)

  -- -------------------------------------------------------------------------
  -- A constant whole's halves

  bits-of : ∀ (h : String) (q : Reg) → pcRegAt pc h ≡ HM.Just q → bitsOf pc h ≡ + bits (regW q)
  bits-of h q e = trans (cong (maybe 0 (λ r → bitsI (regW r))) e) (bitsI-ok (regW q))

  reg-same : ∀ (h : String) (q r : Reg) → lcRegAt cfg h ≡ HM.Just q → pcRegAt pc h ≡ HM.Just r → r ≡ q
  reg-same h q r lq pr = hjust-inj (trans (sym pr) (trans (l-regAt LK h) lq))

  -- The head of the parts from an offset on: there.
  pf-cons : ∀ (base : ℕ) (h : String) (hs : List String) (q : Reg) → lcRegAt cfg h ≡ HM.Just q
          → PF (+ base) (mapMaybe (lcRegAt cfg) (h ∷ hs)) ≡ HT._,_ (+ base) q ∷ PF (+ (base + bits (regW q))) (mapMaybe (lcRegAt cfg) hs)
  pf-cons base h hs q e =
    trans (cong (λ m → PF (+ base) (maybe id _∷_ m (mapMaybe (lcRegAt cfg) hs))) e)
          (cong (λ z → HT._,_ (+ base) q ∷ PF z (mapMaybe (lcRegAt cfg) hs)) (cong (λ z → addI (+ base) z) (bitsI-ok (regW q))))

  -- A half's value: its slice of the whole.
  half-val : ∀ {σ₁} (r : Reg) (n : ℕ) → mod2 (bits (regW r)) (regs σ₁ (regName r)) ≡ n → Ok (regs σ₁) → Fits r
           → (base m : ℕ) → (∀ k b′ → slice k b′ m ≡ slice (base + k) b′ n)
           → (h : String) (q : Reg) → lcRegAt cfg h ≡ HM.Just q → MP.In (HT._,_ (+ base) q) (partsAt cfg r)
           → ∀ r′ → pcRegAt pc h ≡ HM.Just r′ → mod2 (bits (regW r′)) (modI (+ m) (pow2 (bitsOf pc h))) ≡ mod2 (bits (regW r′)) (regs σ₁ h)
  half-val {σ₁} r n mw ok fr base m inv h q lq iq r′ pr =
    subst (λ x → mod2 (bits (regW x)) (modI (+ m) (pow2 (bitsOf pc h))) ≡ mod2 (bits (regW x)) (regs σ₁ h)) (sym (reg-same h q r′ lq pr))
      (trans (cong (λ z → mod2 (bits (regW q)) (modI (+ m) (pow2 z))) (bits-of h q (trans (l-regAt LK h) lq)))
      (trans (cong (mod2 (bits (regW q))) (mod-nat m (bits (regW q))))
      (trans (mod2-mod2 (bits (regW q)) (+ m))
      (trans (sym (slice-0 (bits (regW q)) m))
      (trans (inv 0 (bits (regW q)))
      (trans (cong (λ z → slice z (bits (regW q)) n) (+-identityʳ base))
      (trans (cong (slice base (bits (regW q))) (sym mw))
      (trans (sym (part-read (regs σ₁) r base q ok iq (part-fit r base q iq fr)))
             (cong (λ z → mod2 (bits (regW q)) (regs σ₁ z)) (n-reg h q (trans (l-regAt LK h) lq)))))))))))

  mutual
    halves-go : ∀ {σ₁ σ₂} (env : Env) (r : Reg) (n : ℕ) → mod2 (bits (regW r)) (regs σ₁ (regName r)) ≡ n → Ok (regs σ₁) → Fits r
              → (base m : ℕ) → (∀ k b′ → slice k b′ m ≡ slice (base + k) b′ n) → (hs : List String)
              → (∀ o q → MP.In (HT._,_ o q) (PF (+ base) (mapMaybe (lcRegAt cfg) hs)) → MP.In (HT._,_ o q) (partsAt cfg r))
              → (∀ h → In h hs → Σ Reg (λ q → lcRegAt cfg h ≡ HM.Just q))
              → ∀ k b → In (HT._,_ k b) (halvesFrom pc env (+ m) hs) → BindOK k b σ₁ σ₂
    halves-go env r n mw ok fr base m inv (h ∷ hs) S R k b t =
      halves-h env r n mw ok fr base m inv h hs S R (R h in-here) k b (FL.in-++-inv (halfOf pc env (+ m) h) _ t)

    halves-h : ∀ {σ₁ σ₂} (env : Env) (r : Reg) (n : ℕ) → mod2 (bits (regW r)) (regs σ₁ (regName r)) ≡ n → Ok (regs σ₁) → Fits r
             → (base m : ℕ) → (∀ k b′ → slice k b′ m ≡ slice (base + k) b′ n) → (h : String) (hs : List String)
             → (∀ o q → MP.In (HT._,_ o q) (PF (+ base) (mapMaybe (lcRegAt cfg) (h ∷ hs))) → MP.In (HT._,_ o q) (partsAt cfg r))
             → (∀ h′ → In h′ (h ∷ hs) → Σ Reg (λ q → lcRegAt cfg h′ ≡ HM.Just q)) → Σ Reg (λ q → lcRegAt cfg h ≡ HM.Just q)
             → ∀ k b → In (HT._,_ k b) (halfOf pc env (+ m) h) ⊎ In (HT._,_ k b) (halvesFrom pc env (divI (+ m) (pow2 (bitsOf pc h))) hs)
             → BindOK k b σ₁ σ₂
    halves-h {σ₁} {σ₂} env r n mw ok fr base m inv h hs S R (q , lq) k b (inj₁ t) =
      const-ok {σ₁} {σ₂} h (modI (+ m) (pow2 (bitsOf pc h)))
        (half-val {σ₁} r n mw ok fr base m inv h q lq (S (+ base) q (subst (MP.In (HT._,_ (+ base) q)) (sym (pf-cons base h hs q lq)) MP.in-here)))
        k b (in-if (not (memberNM h env)) _ t)
    halves-h env r n mw ok fr base m inv h hs S R (q , lq) k b (inj₂ t) =
      halves-go env r n mw ok fr (base + bits (regW q)) (shiftRℕ m (bits (regW q)))
        (λ k′ b′ → trans (slice-shift k′ b′ m (bits (regW q))) (trans (inv (bits (regW q) + k′) b′) (cong (λ z → slice z b′ n) (sym (+-assoc base (bits (regW q)) k′)))))
        hs (λ o q′ i → S o q′ (subst (MP.In (HT._,_ o q′)) (sym (pf-cons base h hs q lq)) (MP.in-there i)))
        (λ h′ i → R h′ (in-there i)) k b
        (subst (λ z → In (HT._,_ k b) (halvesFrom pc env z hs))
               (trans (cong (λ z → divI (+ m) (pow2 z)) (bits-of h q (trans (l-regAt LK h) lq))) (div-nat m (bits (regW q)))) t)

  halves-cf : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ (w : String) (v : Integer) k b → CF σ₁ w v
            → In (HT._,_ k b) (halvesFrom pc env v (pcSplit pc w)) → BindOK k b σ₁ σ₂
  halves-cf {env = env} {σ₁} K w .(+ n) k b (r , pr , n , refl , lt , mw) t =
    halves-go env r n (subst (λ z → mod2 (bits (regW r)) (regs σ₁ z) ≡ n) (sym (n-reg w r pr)) mw) (r-ok₁ K) (n-fit w r pr) 0 n (λ k′ b′ → refl)
      (pcSplit pc w)
      (λ o q i → subst (λ z → MP.In (HT._,_ o q) (PF (+ 0) (mapMaybe (lcRegAt cfg) z)))
                       (trans (l-split LK w) (cong (lcSplit cfg) (sym (n-reg w r pr)))) i)
      (λ h i → l-split-reg LK w h (in-elem h (lcSplit cfg w) (subst (In h) (l-split LK w) i))) k b t

  halves-w : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b
           → Σ (String HT.× Integer) (λ wv → In wv (consts pc env) × In (HT._,_ k b) (halvesFrom pc env (HT.snd wv) (pcSplit pc (HT.fst wv))))
           → BindOK k b σ₁ σ₂
  halves-w K k b (HT._,_ w v , i , t) = halves-cf K w v k b (consts-ok K w v i) t

  halves-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b → In (HT._,_ k b) (halves pc env) → BindOK k b σ₁ σ₂
  halves-ok {env = env} K k b t = halves-w K k b (in-concatMap (λ wv → halvesFrom pc env (HT.snd wv) (pcSplit pc (HT.fst wv))) (consts pc env) t)

  -- -------------------------------------------------------------------------
  -- The low part of a constant register no parts exactly make up

  low-val : ∀ {σ₁} (w p : String) (r : Reg) (n : ℕ) → pcRegAt pc w ≡ HM.Just r → mod2 (bits (regW r)) (regs σ₁ w) ≡ n → Ok (regs σ₁)
          → lcSplit cfg w ≡ [] → In p (pcParts pc w) → (p ≡ w → DE.⊥)
          → ∀ r′ → pcRegAt pc p ≡ HM.Just r′ → mod2 (bits (regW r′)) (modI (+ n) (pow2 (bitsOf pc p))) ≡ mod2 (bits (regW r′)) (regs σ₁ p)
  low-val {σ₁} w p r n pr mw ok sp ip np r′ pr′ =
    trans (cong (λ z → mod2 (bits (regW r′)) (modI (+ n) (pow2 z))) (bits-of p r′ pr′))
    (trans (cong (mod2 (bits (regW r′))) (mod-nat n (bits (regW r′))))
    (trans (mod2-mod2 (bits (regW r′)) (+ n))
    (trans (cong (λ z → mod2 (bits (regW r′)) (+ z)) (sym mw))
           (sym (low-read (regs σ₁) w p r r′ ok sp (in-elem p (lcParts cfg w) (subst (In p) (l-parts LK w) ip)) np
                   (trans (sym (l-regAt LK w)) pr) (trans (sym (l-regAt LK p)) pr′))))))

  low-c : ∀ {σ₁ σ₂} (env : Env) (w p : String) (r : Reg) (n : ℕ) → pcRegAt pc w ≡ HM.Just r → mod2 (bits (regW r)) (regs σ₁ w) ≡ n → Ok (regs σ₁)
        → lcSplit cfg w ≡ [] → In p (pcParts pc w) → ∀ k b → (c : Bool) → (not (p == w) && not (memberNM p env)) ≡ c
        → In (HT._,_ k b) (if c then constB pc p (modI (+ n) (pow2 (bitsOf pc p))) else []) → BindOK k b σ₁ σ₂
  low-c {σ₁} {σ₂} env w p r n pr mw ok sp ip k b True  c t =
    const-ok {σ₁} {σ₂} p (modI (+ n) (pow2 (bitsOf pc p)))
      (low-val {σ₁} w p r n pr mw ok sp ip (λ e → magic (neqS p w (HT.fst (&&-T {not (p == w)} c)) (sym e)))) k b t
  low-c env w p r n pr mw ok sp ip k b False c ()

  low-p : ∀ {σ₁ σ₂} (env : Env) (w : String) (r : Reg) (n : ℕ) → pcRegAt pc w ≡ HM.Just r → mod2 (bits (regW r)) (regs σ₁ w) ≡ n → Ok (regs σ₁)
        → lcSplit cfg w ≡ [] → ∀ k b
        → Σ String (λ p → In p (pcParts pc w) × In (HT._,_ k b) (if not (p == w) && not (memberNM p env) then constB pc p (modI (+ n) (pow2 (bitsOf pc p))) else []))
        → BindOK k b σ₁ σ₂
  low-p env w r n pr mw ok sp k b (p , ip , t) = low-c env w p r n pr mw ok sp ip k b (not (p == w) && not (memberNM p env)) refl t

  lows-cf : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ (w : String) (v : Integer) k b → CF σ₁ w v
          → In (HT._,_ k b) (if null (pcSplit pc w)
                              then HP.concatMap (λ p → if not (p == w) && not (memberNM p env) then constB pc p (modI v (pow2 (bitsOf pc p))) else [])
                                                (pcParts pc w)
                              else [])
          → BindOK k b σ₁ σ₂
  lows-cf {env = env} K w .(+ n) k b (r , pr , n , refl , lt , mw) t =
    low-p env w r n pr mw (r-ok₁ K) (trans (sym (l-split LK w)) (null-nil (pcSplit pc w) (null-T (pcSplit pc w) t))) k b
      (in-concatMap (λ p → if not (p == w) && not (memberNM p env) then constB pc p (modI (+ n) (pow2 (bitsOf pc p))) else []) (pcParts pc w)
         (in-if (null (pcSplit pc w)) _ t))

  lows-w : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b
         → Σ (String HT.× Integer) (λ wv → In wv (consts pc env)
              × In (HT._,_ k b) (if null (pcSplit pc (HT.fst wv))
                                  then HP.concatMap (λ p → if not (p == HT.fst wv) && not (memberNM p env)
                                                              then constB pc p (modI (HT.snd wv) (pow2 (bitsOf pc p))) else [])
                                                    (pcParts pc (HT.fst wv))
                                  else []))
         → BindOK k b σ₁ σ₂
  lows-w K k b (HT._,_ w v , i , t) = lows-cf K w v k b (consts-ok K w v i) t

  lows-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b → In (HT._,_ k b) (lows pc env) → BindOK k b σ₁ σ₂
  lows-ok {env = env} K k b t = lows-w K k b (in-concatMap _ (consts pc env) t)

  -- -------------------------------------------------------------------------
  -- A whole from its constant halves

  WV : St → List String → Integer → Set
  WV σ₁ hs c = Σ ℕ (λ C → (c ≡ + C) × ((C < 2 ^ sumW cfg hs)
                 × (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) hs))
                      → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))))

  wv-there : ∀ {σ₁} (base b0 n0 C′ o : ℕ) (q′ : Reg) → n0 < 2 ^ b0
           → (base + b0 ≤ o) × (slice (o ∸ (base + b0)) (bits (regW q′)) C′ ≡ mod2 (bits (regW q′)) (regs σ₁ (regName q′)))
           → (base ≤ o) × (slice (o ∸ base) (bits (regW q′)) (n0 + 2 ^ b0 * C′) ≡ mod2 (bits (regW q′)) (regs σ₁ (regName q′)))
  wv-there base b0 n0 C′ o q′ lt0 (le , sl) =
    ≤-trans (m≤m+n base b0) le ,
    trans (cong (λ z → slice z (bits (regW q′)) (n0 + 2 ^ b0 * C′)) (∸-split base b0 o le))
          (trans (high-part b0 (o ∸ (base + b0)) (bits (regW q′)) n0 C′ lt0) sl)

  wv-part : ∀ {σ₁} (base n0 C′ : ℕ) (q : Reg) (hs : List String) → n0 < 2 ^ bits (regW q) → mod2 (bits (regW q)) (regs σ₁ (regName q)) ≡ n0
          → (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) hs))
               → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C′ ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))
          → ∀ o q′ → MP.In (HT._,_ (+ o) q′) (HT._,_ (+ base) q ∷ PF (+ (base + bits (regW q))) (mapMaybe (lcRegAt cfg) hs))
          → (base ≤ o) × (slice (o ∸ base) (bits (regW q′)) (n0 + 2 ^ bits (regW q) * C′) ≡ mod2 (bits (regW q′)) (regs σ₁ (regName q′)))
  wv-part base n0 C′ q hs lt0 mw0 P .base .q MP.in-here =
    ≤-refl , trans (cong (λ z → slice z (bits (regW q)) (n0 + 2 ^ bits (regW q) * C′)) (n∸n≡0 base))
                   (trans (low-part (bits (regW q)) n0 C′ lt0) (sym mw0))
  wv-part {σ₁} base n0 C′ q hs lt0 mw0 P o q′ (MP.in-there i) =
    wv-there {σ₁} base (bits (regW q)) n0 C′ o q′ lt0 (P (base + bits (regW q)) o q′ i)

  wv-val : ∀ (h : String) (q : Reg) (n0 C′ : ℕ) → pcRegAt pc h ≡ HM.Just q → n0 < 2 ^ bits (regW q)
         → addI (modI (+ n0) (pow2 (bitsOf pc h))) (mulI (pow2 (bitsOf pc h)) (+ C′)) ≡ + (n0 + 2 ^ bits (regW q) * C′)
  wv-val h q n0 C′ pq lt0 =
    trans (cong (λ z → addI (modI (+ n0) (pow2 z)) (mulI (pow2 z) (+ C′))) (bits-of h q pq))
          (cong₂ addI (trans (mod-nat n0 (bits (regW q))) (cong +_ (mod2-id (bits (regW q)) lt0))) (sym (pos-* (2 ^ bits (regW q)) C′)))

  wv-cons : ∀ {σ₁} (h : String) (hs : List String) (c : Integer) (v rest : Integer) → CF σ₁ h v → WV σ₁ hs rest
          → HM.Just (addI (modI v (pow2 (bitsOf pc h))) (mulI (pow2 (bitsOf pc h)) rest)) ≡ HM.Just c → WV σ₁ (h ∷ hs) c
  wv-cons {σ₁} h hs c .(+ n0) .(+ C′) (q , pq , n0 , refl , lt0 , mw0) (C′ , refl , bound , P) e =
    n0 + 2 ^ bits (regW q) * C′ ,
    trans (sym (hjust-inj e)) (wv-val h q n0 C′ pq lt0) ,
    subst (λ z → n0 + 2 ^ bits (regW q) * C′ < 2 ^ (HP.maybe 0 (λ q″ → bits (regW q″)) z + sumW cfg hs)) (sym (trans (sym (l-regAt LK h)) pq))
          (comb-< (bits (regW q)) (sumW cfg hs) n0 C′ lt0 bound) ,
    (λ base o q′ i → wv-part {σ₁} base n0 C′ q hs lt0 (trans (cong (λ z → mod2 (bits (regW q)) (regs σ₁ z)) (n-reg h q pq)) mw0) P o q′
                        (subst (MP.In (HT._,_ (+ o) q′)) (pf-cons base h hs q (trans (sym (l-regAt LK h)) pq)) i))

  mutual
    wv-go : ∀ {σ₁} (cs : List (String HT.× Integer)) → (∀ h v → In (HT._,_ h v) cs → CF σ₁ h v)
          → ∀ hs c → wholeVal pc cs hs ≡ HM.Just c → WV σ₁ hs c
    wv-go cs CS []       c e = 0 , sym (hjust-inj e) , s≤s z≤n , (λ base o q ())
    wv-go {σ₁} cs CS (h ∷ hs) c e = wv-step {σ₁} cs CS h hs c (lookup h cs) refl (wholeVal pc cs hs) refl e

    wv-step : ∀ {σ₁} (cs : List (String HT.× Integer)) → (∀ h v → In (HT._,_ h v) cs → CF σ₁ h v)
            → ∀ h hs c (mv : HM.Maybe Integer) → lookup h cs ≡ mv → (mr : HM.Maybe Integer) → wholeVal pc cs hs ≡ mr
            → wholeStep pc h mv mr ≡ HM.Just c → WV σ₁ (h ∷ hs) c
    wv-step cs CS h hs c HM.Nothing  lv mr          er ()
    wv-step cs CS h hs c (HM.Just v) lv HM.Nothing  er ()
    wv-step {σ₁} cs CS h hs c (HM.Just v) lv (HM.Just r) er e = wv-cons {σ₁} h hs c v r (CS h v (look-in h cs lv)) (wv-go {σ₁} cs CS hs r er) e

  -- A part of a split: at some offset.
  pf-here : ∀ (base : ℕ) (q q′ : Reg) (rest : List (Integer HT.× Reg)) → q′ ≡ q → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) (HT._,_ (+ base) q′ ∷ rest))
  pf-here base q .q rest refl = base , MP.in-here

  pf-there : ∀ {q : Reg} {x : Integer HT.× Reg} {rest : List (Integer HT.× Reg)} → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) rest)
           → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) (x ∷ rest))
  pf-there (o , i) = o , MP.in-there i

  mutual
    pf-find : ∀ (base : ℕ) (hs : List String) (p : String) (q : Reg) → In p hs → lcRegAt cfg p ≡ HM.Just q
            → (∀ h → In h hs → Σ Reg (λ q′ → lcRegAt cfg h ≡ HM.Just q′)) → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) hs)))
    pf-find base (h ∷ hs) p q i lp R = pf-find′ base h hs p q i lp R (R h in-here)

    pf-find′ : ∀ (base : ℕ) (h : String) (hs : List String) (p : String) (q : Reg) → In p (h ∷ hs) → lcRegAt cfg p ≡ HM.Just q
             → (∀ h′ → In h′ (h ∷ hs) → Σ Reg (λ q′ → lcRegAt cfg h′ ≡ HM.Just q′)) → Σ Reg (λ q′ → lcRegAt cfg h ≡ HM.Just q′)
             → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) (h ∷ hs))))
    pf-find′ base h hs .h q in-here      lp R (qh , lqh) =
      subst (λ z → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) z)) (sym (pf-cons base h hs qh lqh)) (pf-here base q qh _ (hjust-inj (trans (sym lqh) lp)))
    pf-find′ base h hs p  q (in-there i) lp R (qh , lqh) =
      subst (λ z → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) z)) (sym (pf-cons base h hs qh lqh))
            (pf-there (pf-find (base + bits (regW qh)) hs p q i lp (λ h′ i′ → R h′ (in-there i′))))

  -- What writing the whole its value does to a half: nothing.
  part-same : ∀ {σ₁} (r : Reg) (C : ℕ) → Ok (regs σ₁) → C < 2 ^ bits (regW r) → (o : ℕ) (q : Reg) → MP.In (HT._,_ (+ o) q) (partsAt cfg r)
            → slice o (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))
            → regs σ₁ (regName q) ≡ write r C (regs σ₁) (regName q)
  part-same {σ₁} r C ok lt o q io sl =
    trans (sym (write-self q (regs σ₁) (slice o (bits (regW q)) C) (regName q) ok (fits-part r o q io) (sym sl)))
          (sym (part-write (regs σ₁) (regs σ₁) r o q C ok ok io lt))

  whole-o : ∀ {σ₁} (w : String) (r : Reg) (C : ℕ) → pcRegAt pc w ≡ HM.Just r → Ok (regs σ₁) → C < 2 ^ bits (regW r)
          → (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) (pcSplit pc w)))
               → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))
          → ∀ p q → lcRegAt cfg p ≡ HM.Just q → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) (PF (+ 0) (mapMaybe (lcRegAt cfg) (lcSplit cfg w))))
          → regs σ₁ p ≡ write r C (regs σ₁) p
  whole-o {σ₁} w r C pr ok lt P p q lq (o , io) =
    subst (λ z → regs σ₁ z ≡ write r C (regs σ₁) z) (n-reg p q (trans (l-regAt LK p) lq))
      (part-same {σ₁} r C ok lt o q
         (subst (λ z → MP.In (HT._,_ (+ o) q) (PF (+ 0) (mapMaybe (lcRegAt cfg) (lcSplit cfg z)))) (sym (n-reg w r pr)) io)
         (proj₂ (P 0 o q (subst (λ z → MP.In (HT._,_ (+ o) q) (PF (+ 0) (mapMaybe (lcRegAt cfg) z))) (sym (l-split LK w)) io))))

  whole-p′ : ∀ {σ₁} (w : String) (r : Reg) (C : ℕ) → pcRegAt pc w ≡ HM.Just r → Ok (regs σ₁) → C < 2 ^ bits (regW r)
           → (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) (pcSplit pc w)))
                → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))
           → ∀ p → Σ Reg (λ q → lcRegAt cfg p ≡ HM.Just q)
           → (∀ q → lcRegAt cfg p ≡ HM.Just q → Σ ℕ (λ o → MP.In (HT._,_ (+ o) q) (PF (+ 0) (mapMaybe (lcRegAt cfg) (lcSplit cfg w)))))
           → regs σ₁ p ≡ write r C (regs σ₁) p
  whole-p′ {σ₁} w r C pr ok lt P p (q , lq) O = whole-o {σ₁} w r C pr ok lt P p q lq (O q lq)

  whole-p : ∀ {σ₁} (w : String) (r : Reg) (C : ℕ) → pcRegAt pc w ≡ HM.Just r → Ok (regs σ₁) → C < 2 ^ bits (regW r)
          → (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) (pcSplit pc w)))
               → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))
          → ∀ p → In p (lcSplit cfg w) → regs σ₁ p ≡ write r C (regs σ₁) p
  whole-p {σ₁} w r C pr ok lt P p i = whole-p′ {σ₁} w r C pr ok lt P p (l-split-reg LK w p (in-elem p (lcSplit cfg w) i))
    (λ q lq → pf-find 0 (lcSplit cfg w) p q i lq (λ h i′ → l-split-reg LK w h (in-elem h (lcSplit cfg w) i′)))

  -- The whole: what its halves are.
  whole-fin′ : ∀ {σ₁} (w h0 : String) (hs0 : List String) (r : Reg) (C : ℕ) → pcRegAt pc w ≡ HM.Just r → Ok (regs σ₁)
             → lcSplit cfg w ≡ h0 ∷ hs0 → C < 2 ^ bits (regW r)
             → (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) (pcSplit pc w)))
                  → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))
             → mod2 (bits (regW r)) (+ C) ≡ mod2 (bits (regW r)) (regs σ₁ w)
  whole-fin′ {σ₁} w h0 hs0 r C pr ok ls lt P =
    trans (mod2-id (bits (regW r)) lt)
    (trans (sym (write-read r C (regs σ₁) ok (n-fit w r pr) lt))
    (trans (cong (λ z → mod2 (bits (regW r)) (write r C (regs σ₁) z)) (n-reg w r pr))
           (cong (mod2 (bits (regW r)))
                 (sym (halves-law (regs σ₁) (write r C (regs σ₁)) w h0 hs0 ok (write-ok r C (regs σ₁) ok) ls
                         (λ p i → whole-p {σ₁} w r C pr ok lt P p (subst (In p) (sym ls) (elem-in p (h0 ∷ hs0) i))))))))

  whole-fin : ∀ {σ₁} (w h0 : String) (hs0 : List String) (r : Reg) (C : ℕ) → pcRegAt pc w ≡ HM.Just r → Ok (regs σ₁)
            → pcSplit pc w ≡ h0 ∷ hs0 → C < 2 ^ sumW cfg (pcSplit pc w)
            → (∀ base o q → MP.In (HT._,_ (+ o) q) (PF (+ base) (mapMaybe (lcRegAt cfg) (pcSplit pc w)))
                 → (base ≤ o) × (slice (o ∸ base) (bits (regW q)) C ≡ mod2 (bits (regW q)) (regs σ₁ (regName q))))
            → mod2 (bits (regW r)) (+ C) ≡ mod2 (bits (regW r)) (regs σ₁ w)
  whole-fin {σ₁} w h0 hs0 r C pr ok sp bound P =
    whole-fin′ {σ₁} w h0 hs0 r C pr ok (trans (sym (l-split LK w)) sp)
      (subst (λ z → C < 2 ^ z) (trans (cong (sumW cfg) sp) (l-split-w LK w r h0 hs0 (trans (sym (l-regAt LK w)) pr) (trans (sym (l-split LK w)) sp))) bound) P

  whole-val : ∀ {σ₁} (cs : List (String HT.× Integer)) → (∀ h v → In (HT._,_ h v) cs → CF σ₁ h v) → Ok (regs σ₁)
            → (w h0 : String) (hs0 : List String) (c : Integer) → pcSplit pc w ≡ h0 ∷ hs0 → WV σ₁ (pcSplit pc w) c
            → ∀ r → pcRegAt pc w ≡ HM.Just r → mod2 (bits (regW r)) c ≡ mod2 (bits (regW r)) (regs σ₁ w)
  whole-val {σ₁} cs CS ok w h0 hs0 .(+ C) sp (C , refl , bound , P) r pr = whole-fin {σ₁} w h0 hs0 r C pr ok sp bound P

  not-null : ∀ {A : Set} (xs : List A) → not (null xs) ≡ True → Σ A (λ h → Σ (List A) (λ hs → xs ≡ h ∷ hs))
  not-null (x ∷ xs) e = x , xs , refl

  whole-m : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (w : String) → Σ String (λ h0 → Σ (List String) (λ hs0 → pcSplit pc w ≡ h0 ∷ hs0))
          → ∀ k b (mv : HM.Maybe Integer) → wholeVal pc (consts pc env) (pcSplit pc w) ≡ mv
          → In (HT._,_ k b) (maybe [] (constB pc w) mv) → BindOK k b σ₁ σ₂
  whole-m K w ne k b HM.Nothing  e ()
  whole-m {env = env} {σ₁} {σ₂} K w (h0 , hs0 , sp) k b (HM.Just c) e t =
    const-ok {σ₁} {σ₂} w c (whole-val {σ₁} (consts pc env) (consts-ok K) (r-ok₁ K) w h0 hs0 c sp
                              (wv-go {σ₁} (consts pc env) (consts-ok K) (pcSplit pc w) c e)) k b t

  whole-c : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (w : String) → ∀ k b (c : Bool) → (not (null (pcSplit pc w)) && not (memberNM w env)) ≡ c
          → In (HT._,_ k b) (if c then maybe [] (constB pc w) (wholeVal pc (consts pc env) (pcSplit pc w)) else []) → BindOK k b σ₁ σ₂
  whole-c {env = env} K w k b True  c t =
    whole-m K w (not-null (pcSplit pc w) (HT.fst (&&-T {not (null (pcSplit pc w))} c))) k b (wholeVal pc (consts pc env) (pcSplit pc w)) refl t
  whole-c K w k b False c ()

  wholes-w : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (h : String) → ∀ k b
           → Σ String (λ w → In w (pcOverlaps pc h) × In (HT._,_ k b) (if not (w == h) then wholeOf pc env w else []))
           → BindOK k b σ₁ σ₂
  wholes-w {env = env} K h k b (w , iw , t) =
    whole-c K w k b (not (null (pcSplit pc w)) && not (memberNM w env)) refl (in-if (not (w == h)) (wholeOf pc env w) t)

  wholes-h : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b
           → Σ String (λ h → In h (keysNM env) × In (HT._,_ k b) (HP.concatMap (λ w → if not (w == h) then wholeOf pc env w else []) (pcOverlaps pc h)))
           → BindOK k b σ₁ σ₂
  wholes-h {env = env} K k b (h , ih , t) = wholes-w K h k b (in-concatMap (λ w → if not (w == h) then wholeOf pc env w else []) (pcOverlaps pc h) t)

  wholes-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b → In (HT._,_ k b) (wholes pc env) → BindOK k b σ₁ σ₂
  wholes-ok {env = env} K k b t =
    wholes-h K k b (in-concatMap (λ h → HP.concatMap (λ w → if not (w == h) then wholeOf pc env w else []) (pcOverlaps pc h)) (keysNM env) t)

  -- -------------------------------------------------------------------------
  -- What withSplits adds holds

  added-ok′ : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b
            → In (HT._,_ k b) (halves pc env) ⊎ In (HT._,_ k b) (lows pc env) → BindOK k b σ₁ σ₂
  added-ok′ K k b (inj₁ t) = halves-ok K k b t
  added-ok′ K k b (inj₂ t) = lows-ok K k b t

  added-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b
           → In (HT._,_ k b) (wholes pc env) ⊎ In (HT._,_ k b) (halves pc env ++ lows pc env) → BindOK k b σ₁ σ₂
  added-ok K k b (inj₁ t) = wholes-ok K k b t
  added-ok {env = env} K k b (inj₂ t) = added-ok′ K k b (FL.in-++-inv (halves pc env) (lows pc env) t)

  split-bind : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → ∀ k b → In (HT._,_ k b) env ⊎ In (HT._,_ k b) (fromListNM (wholes pc env ++ halves pc env ++ lows pc env))
             → BindOK k b σ₁ σ₂
  split-bind K k b (inj₁ h) = r-bind K k b h
  split-bind {env = env} K k b (inj₂ h) =
    added-ok K k b (FL.in-++-inv (wholes pc env) (halves pc env ++ lows pc env) (in-fromList (HT._,_ k b) _ h))

  union-none-l : ∀ (k : String) (l r : Env) → lookupNM k (unionNM l r) ≡ HM.Nothing → lookupNM k l ≡ HM.Nothing
  union-none-l k l r n = maybe-none-l (lookupNM k l) (lookupNM k r) (trans (sym (lookup-union k l r)) n)

  splits-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → Keeps asg (withSplits pc env) σ₁ σ₂
  splits-ok {env = env} K =
    keeps (r-mem K) (r-ok₁ K) (r-ok₂ K) (r-real K) (r-unas K)
          (λ k b h → split-bind K k b (in-union (HT._,_ k b) env _ h))
          (λ k q kf pq n → r-flag K k q kf pq (union-none-l k env _ n))
