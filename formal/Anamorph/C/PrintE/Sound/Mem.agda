-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer's loads (plan 0.16, section 4, C6b and C6c):
-- Anamorph.C.PrintE.Sound.Top's cases of a load, each from the induction
-- hypotheses of the address's parts (TopBase's IHF, SubIH, IxIH), so out
-- of Top's induction.
module Anamorph.C.PrintE.Sound.Mem where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; T; _∧_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.C.Int using (CEnv; var; load; addr)
open import Anamorph.C.Syntax using () renaming (bits to tbits)
open import Anamorph.C.PrintE renaming (shK to shKC; ixMul to ixMulC) using (P; MkP; Flt; MkFlt; IxB; MkIxB; ixQ; pixQ; ixIdx; offI; offMI; mulIx; castWP; ixOff; ixOffB; ixOffAt; ixOffAtM; ixOffOk; jOk; mOk; cstB; cstAt; addP; fltE; prRel; prMem; bitP; satP; hiP; hiU; hiH; shvQ; selP; shlP; sameTy; ixWhole; ixTry; andIn; andNest; andFold; dLeft; asSigned; prP; castPE; stepP; stepJ; normOff; globM; Ix; MkIx; ixSub; memIx; ixAt; ixP; mulP; ixAtM; shlK; ixMuls; pixTry; pixM; pixP; isDeref; ixSc; mulK; atM; atR; atP; ptrReg; ptrOff; regOf; pe; pt; commonTy; promote; PCfg; MkPCfg; prE; constP; regP; binC; binP; divP; memP; cntOf; shiftP; maskOf; isAnd; shiftB; shiftVP; shiftE; wideTy; wBits; relC; relP; relQ; eqS; truthP; exactP; signedP)
open import Anamorph.Prim using (eqI; ltI; leI; pow2; subI; modI; divI; mulI; addI)
open import Anamorph.C.Syntax using (CUop; CClz; CCtz; CPop; CE; PE; PVar; PStep; PCast; ELit; EGlob; EPAt; EPIx; EIx; AtS; CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CEq; CNe; CLt; CGt; CLe; CGe; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; CDiv; CMod; EBin; EUn; ECast; ESel)
open import Anamorph.C.Int using (conv; prom; common; num; cast)
open import Anamorph.C.PrintE.Sound using (Bound) renaming (module Meaning to CMeaning)
open import Anamorph.C.PrintE.Sound.Helpers using (module HelpersM)
open import Anamorph.C.Int using (shvOf)
open import Anamorph.C.PrintE.Sound.Base using (commonSame; promote-eq; promote-sh; common-sh; Shape)
open import Anamorph.IR.Expr using (Expr; Const; RegE; Reg; MkReg; regName; regW; W; W1; W8; W16; W32; W64; _<W_; BinOp; Add; Sub; Mul; And; Or; Xor; UDiv; UMod; SDiv; SMod; UMulHi; SMulHi; Fp; Bin; widthOf; RelOp; Eq; Ne; Lt; Gt; Le; Ge; ULt; UGt; ULe; UGe; FpIs; Rel; MemE; Shift; Un; Unk; Logic; LAnd; LOr; Not; ZExt; SExt; Trunc; Sel; ShOp; Shl; Shr; Sar; UnOp; Neg; Inv; Popcnt; Ctz; Clz; Sat32; FpTo)
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.Word using (mod2; modulus; andN; orN; xorN; sext; trunc; neg; inv; shl; shr; sar; shiftRℕ; shiftRℤ; signed)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (^-monoʳ-≤; <-≤-trans; ≤-<-trans; m^n≢0)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)
open import Data.Nat.DivMod using (m/n≤m; m%n≤m; _%_)
open import Data.Nat.Base using (_/_)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.BitLaws using (andN-<ˡ; andN-<ʳ; mod2-andN; orN-<; xorN-<)
open import Anamorph.Word.Slice using (slice; and-slice; or-slice; xor-slice)
open import Anamorph.IR.Range using (bind-just; map-just; widthOf-sound; <W-bits)
open import Data.Nat.Properties using (≤ᵇ⇒≤; <⇒<ᵇ; <ᵇ⇒<; <⇒≱; ≤-trans; <⇒≤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt; ⊤)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.C.PrintE using (prD; dLeft; wB; arithP; shrK; asSigned; sOp; negP; invP; sdivP; pneg; pw; pib)
import Anamorph.C.PrintE as PE
open import Anamorph.Prim using (minI; maxI; bitLenI; andI)
open import Anamorph.C.PrintE.Sound.Static using (module ST)
open import Anamorph.C.PrintE.Sound.Ops using (module OpsM)
open import Anamorph.C.PrintE.Sound.Forms using (module FM; sameEq)
open import Anamorph.C.PrintE.Sound.Unary using (module UM)
open import Anamorph.C.PrintE.Sound.Base using (bitCut; T-true)
open import Anamorph.C.PrintE.Sound.BitCases using (gtF)
open import Anamorph.C.IntLaws using (le-T; lt-T; ∧-r)
open import Anamorph.C.PrintE.Sound.Widen using (hand-l; handR; notF; le0)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Simplify.Value.Bounds using (bitLen-<)
open import Anamorph.Word using (bitLen; bitLenF; clz; ctz; popcnt)
open import Anamorph.C.PrintE.Sound.Arith using (clz-≤; ctz-≤; popcnt-≤)
open import Anamorph.Word.BitLaws using (andN-assoc; andN-comm; andN-ones; and-id)
open import Anamorph.Word.Laws using (mod2-mod2ℤ; mod2-signed)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Data.Nat.Properties using (≤-refl; ≤⇒≤ᵇ; ≡ᵇ⇒≡)

-- ---------------------------------------------------------------------------
-- agda2hs's Maybe

open import Anamorph.C.PrintE.Sound.TopBase

module Mem (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool) (sy : ℤ → ℤ → HM.Maybe HP.String) (isPtr : HP.String → Bool)
           (sa : HP.String → ℤ → ℤ → HM.Maybe AtS) (sas : HP.String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : HP.String → HP.String → Bool) (elm : HP.String → HM.Maybe ℤ) (pty : HP.String → HP.String)
           (vw : HP.String → ℤ)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (regs : ∀ r → wBits (regW r) ≡ vw (regName r) → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r)))
           (mem : ∀ w2 x → mod2 w2 (+ load ρ w2 x) ≡ mod2 w2 (IMeaning.load M w2 x))
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → addr ρ nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + addr ρ nm ℤ.+ o ≡ k)
           (fl : Expr → HM.Maybe Flt)
           (flts : ∀ e s b x → fl e ≡ HM.Just (MkFlt s b) → IMeaning.eval M e ≡ just x → var ρ s ≡ x)
           (ixb : ℤ → ℤ → HM.Maybe IxB) where
  open TopB M j ρ sg sy isPtr sa sas si sis same elm pty vw j6 j31 regs mem syms ixs fl flts ixb
  open CMeaning j ρ
  open ST j ρ pT32 pT64 using (arithSt; castSt; constSt; divPSt; shrKSt; sarSt; negPSt; invPSt)
  open OpsM j ρ pT32 pT64 using (arithAdd-ok; addP-ok; subP-ok; mulP-ok; andP-ok; arithXor-ok; module OrO)
  open FM j ρ j6 pT32 pT64 using (module DivC; module ShrK; sarAs-ok; sextAs-ok; relSgn2-ok; exNumF; exX)
  open UM j ρ using (module NP)
  open HelpersM j ρ using (satW; hiW; shvQW)
  open NP pT32 pT64 using (negP-ok; invP-ok)

  ifNo : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then HM.Nothing else X) ≡ HM.Just q → X ≡ HM.Just q
  ifNo true  ()
  ifNo false e = e

  pixIf : ∀ {Y Z : HM.Maybe P} {R : Set} {p0 : P} (b1 b2 : Bool) → (Y ≡ HM.Just p0 → R) → (Z ≡ HM.Just p0 → R) →
          (HP.if b1 then Y else (HP.if b2 then Z else HM.Nothing)) ≡ HM.Just p0 → R
  pixIf true  b2 ky kz e = ky e
  pixIf false true  ky kz e = kz e
  pixIf false false ky kz ()

  -- ---------------------------------------------------------------------------
  -- Loads

  memAt : ∀ w u va pa p r → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) →
          mod2 (bits w) (+ load ρ (bits w) va) ≡ r → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → Ok (bits w) r p
  memAt W1  u va pa p r xa e ()
  memAt W8  u va pa p r xa e hp = subst (Ok 8 r) (hjust hp) (load-ok 7 va _ r xa e)
  memAt W16 u va pa p r xa e hp = subst (Ok 16 r) (hjust hp) (load-ok 15 va _ r xa e)
  memAt W32 u va pa p r xa e hp = subst (Ok 32 r) (hjust hp) (load-ok 31 va _ r xa e)
  memAt W64 u va pa p r xa e hp = subst (Ok 64 r) (hjust hp) (load-ok 63 va _ r xa e)

  -- (an object in memory by its name: of its signed type, or unsigned)
  gB : ∀ b m nm x → mod2 (suc m) (+ load ρ (suc m) (addr ρ nm)) ≡ x → x < 2 ^ suc m →
       Ok (suc m) x (HP.if b HP.&& true
                     then MkP (EGlob nm (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                     else MkP (EGlob nm (Ty b (+ suc m))) (promote (+ suc j) (Ty b (+ suc m))) false (+ suc m))
  gB true  m nm x X h = globS nm m x X h
  gB false m nm x X h = globU nm m x X h

  globAt : ∀ w nm x p → mod2 (bits w) (+ load ρ (bits w) (addr ρ nm)) ≡ x → globM c nm w ≡ HM.Just p → Ok (bits w) x p
  globAt W1  nm x p X ()
  globAt W8  nm x p X hp = subst (Ok 8 x) (hjust hp) (gB (sg nm) 7 nm x X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (addr ρ nm)))))
  globAt W16 nm x p X hp = subst (Ok 16 x) (hjust hp) (gB (sg nm) 15 nm x X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (addr ρ nm)))))
  globAt W32 nm x p X hp = subst (Ok 32 x) (hjust hp) (gB (sg nm) 31 nm x X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (addr ρ nm)))))
  globAt W64 nm x p X hp = subst (Ok 64 x) (hjust hp) (gB (sg nm) 63 nm x X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (addr ρ nm)))))

  -- A load through a pointer variable: its address is the variable plus the
  -- offset, at the variable's width.
  wAbs : ∀ w → ℤ.∣ wBits w ∣ ≡ bits w
  wAbs W1  = refl
  wAbs W8  = refl
  wAbs W16 = refl
  wAbs W32 = refl
  wAbs W64 = refl

  -- (what regAt gives, it has tested: read at its variable's width)
  regAtB : ∀ nm w r b → eqI (wBits w) (vw nm) ≡ b → (HP.if b then HM.Just (MkReg nm w) else HM.Nothing) ≡ HM.Just r →
           (MkReg nm w ≡ r) ⊗ (wBits w ≡ vw nm)
  regAtB nm w r true eb e = hjust e , eqI≡ (wBits w) (vw nm) eb
  regAtB nm w r false eb ()

  regAtE : ∀ nm w r → PE.regAt c (MkReg nm w) ≡ HM.Just r → (MkReg nm w ≡ r) ⊗ (wBits w ≡ vw nm)
  regAtE nm w r e = regAtB nm w r (eqI (wBits w) (vw nm)) refl e

  regOfE : ∀ {a u} r → a ∶ u → regOf c a ≡ HM.Just r → (IM.eval a ≡ just (var ρ (regName r))) ⊗ (widthOf a ≡ regW r)
  regOfE r (tConst lt) ()
  regOfE r (tReg {MkReg nm w}) e =
    subst (λ r2 → (IM.eval (RegE (MkReg nm w)) ≡ just (var ρ (regName r2))) ⊗ (w ≡ regW r2)) (proj₁ (regAtE nm w r e))
          (cong just (sym (regs (MkReg nm w) (proj₂ (regAtE nm w r e)))) , refl)
  regOfE r (tMem h) ()
  regOfE r (tBin ha hb) ()
  regOfE r (tShift ha hc) ()
  regOfE r (tRel ha hb) ()
  regOfE r (tLogic ha hb) ()
  regOfE r (tNot ha) ()
  regOfE r (tUn ha) ()
  regOfE r (tZExt lt ha) ()
  regOfE r (tSExt lt ha) ()
  regOfE r (tTrunc lt ha) ()
  regOfE r (tSel hc ha hb) ()
  regOfE r tUnk ()

  regAddr : ∀ nm w → wBits w ≡ vw nm → ∀ y → IM.eval (RegE (MkReg nm w)) ≡ just y → y ≡ mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ + 0)
  regAddr nm w okw y ey =
    trans (trans (sym (just-inj ey)) (sym (regs (MkReg nm w) okw)))
          (trans (sym (mod2-id (bits w) (subst (_< 2 ^ bits w) (sym (regs (MkReg nm w) okw)) (mod2-< (bits w) (Machine.reg M nm)))))
                 (cong₂ mod2 (sym (wAbs w)) (sym (ℤP.+-identityʳ (+ var ρ nm)))))

  addK : ∀ {a1 b1 w} r → a1 ∶ w → b1 ∶ w → ∀ mk → cntOf b1 ≡ mk → HP.maybe HM.Nothing (λ _ → regOf c a1) mk ≡ HM.Just r →
         ∀ y → IM.eval (Bin Add a1 b1) ≡ just y → y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff (Bin Add a1 b1))
  addK r ha hb HM.Nothing  ek () y ey
  addK {a1} {b1} r ha hb (HM.Just k) ek e y ey =
    let (ea , wa) = regOfE r ha e
        (n , kn , eb) = cntConst k hb ek
        ey2 = trans (sym (cong (λ m → m >>= λ x → IM.eval b1 >>= λ y2 → IM.binOp Add (bits (widthOf a1)) x y2) ea)) ey
        ey3 = trans (sym (cong (λ m → m >>= λ y2 → IM.binOp Add (bits (widthOf a1)) (var ρ (regName r)) y2) eb)) ey2
    in trans (sym (just-inj ey3))
             (cong₂ (λ W K → mod2 W (+ var ρ (regName r) ℤ.+ K))
                    (trans (cong bits wa) (sym (wAbs (regW r))))
                    (trans (sym kn) (sym (cong (HP.maybe (+ 0) HP.id) ek))))

  subK : ∀ {a1 b1 w} r → a1 ∶ w → b1 ∶ w → ∀ mk → cntOf b1 ≡ mk → HP.maybe HM.Nothing (λ _ → regOf c a1) mk ≡ HM.Just r →
         ∀ y → IM.eval (Bin Sub a1 b1) ≡ just y → y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff (Bin Sub a1 b1))
  subK r ha hb HM.Nothing  ek () y ey
  subK {a1} {b1} r ha hb (HM.Just k) ek e y ey =
    let (ea , wa) = regOfE r ha e
        (n , kn , eb) = cntConst k hb ek
        ey2 = trans (sym (cong (λ m → m >>= λ x → IM.eval b1 >>= λ y2 → IM.binOp Sub (bits (widthOf a1)) x y2) ea)) ey
        ey3 = trans (sym (cong (λ m → m >>= λ y2 → IM.binOp Sub (bits (widthOf a1)) (var ρ (regName r)) y2) eb)) ey2
    in trans (sym (just-inj ey3))
             (cong₂ (λ W K → mod2 W (+ var ρ (regName r) ℤ.+ K))
                    (trans (cong bits wa) (sym (wAbs (regW r))))
                    (cong ℤ.-_ (trans (sym kn) (sym (cong (HP.maybe (+ 0) HP.id) ek)))))

  addrR : ∀ {a u} r → a ∶ u → ptrReg c a ≡ HM.Just r → ∀ y → IM.eval a ≡ just y →
          y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff a)
  addrR r (tConst lt) ()
  addrR r (tReg {MkReg nm w}) e y ey =
    subst (λ r2 → y ≡ mod2 ℤ.∣ wBits (regW r2) ∣ (+ var ρ (regName r2) ℤ.+ + 0)) (proj₁ (regAtE nm w r e)) (regAddr nm w (proj₂ (regAtE nm w r e)) y ey)
  addrR r (tMem h) ()
  addrR r (tBin {Add} {a1} {b1} ha hb) e y ey = addK r ha hb (cntOf b1) refl e y ey
  addrR r (tBin {Sub} {a1} {b1} ha hb) e y ey = subK r ha hb (cntOf b1) refl e y ey
  addrR r (tBin {Mul} ha hb) ()
  addrR r (tBin {And} ha hb) ()
  addrR r (tBin {Or} ha hb) ()
  addrR r (tBin {Xor} ha hb) ()
  addrR r (tBin {UDiv} ha hb) ()
  addrR r (tBin {UMod} ha hb) ()
  addrR r (tBin {SDiv} ha hb) ()
  addrR r (tBin {SMod} ha hb) ()
  addrR r (tBin {UMulHi} ha hb) ()
  addrR r (tBin {SMulHi} ha hb) ()
  addrR r (tBin {Fp _} ha hb) ()
  addrR r (tShift ha hc) ()
  addrR r (tRel ha hb) ()
  addrR r (tLogic ha hb) ()
  addrR r (tNot ha) ()
  addrR r (tUn ha) ()
  addrR r (tZExt lt ha) ()
  addrR r (tSExt lt ha) ()
  addrR r (tTrunc lt ha) ()
  addrR r (tSel hc ha hb) ()
  addrR r tUnk ()

  -- (what it points at there, of the load's width)
  atPOk : ∀ w r o s x → mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o))) ≡ x →
          Ok (bits w) x (atP c r o s w)
  atPOk W1  r o s x X = atV (sas (regName r) o (+ 1))  (regName r) (wBits (regW r)) o s 0  x X (subst (_< 2 ^ 1) X (mod2-< 1 (+ load ρ 1 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W8  r o s x X = atV (sas (regName r) o (+ 8))  (regName r) (wBits (regW r)) o s 7  x X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W16 r o s x X = atV (sas (regName r) o (+ 16)) (regName r) (wBits (regW r)) o s 15 x X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W32 r o s x X = atV (sas (regName r) o (+ 32)) (regName r) (wBits (regW r)) o s 31 x X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W64 r o s x X = atV (sas (regName r) o (+ 64)) (regName r) (wBits (regW r)) o s 63 x X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))

  -- ---------------------------------------------------------------------------
  -- An indexed load at a fixed address

  -- (the index term's value: the index's, times the scale)
  ixDef : ∀ {t u} → t ∶ u → IHF t u → ∀ q tv → prE c t ≡ HM.Just q → IM.eval t ≡ just tv →
          Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* + 1)))
  ixDef {t} {u} ht ih q tv hq et =
    tv , ih tv q et hq , sym (trans (cong (mod2 (bits u)) (ℤP.*-identityʳ (+ tv))) (mod2-id (bits u) (range M ht et)))

  ixMul : ∀ {x b u} k → x ∶ u → b ∶ u → IHF x u → cntOf b ≡ HM.Just k → ∀ q tv → prE c x ≡ HM.Just q → IM.eval (Bin Mul x b) ≡ just tv →
          Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* k)))
  ixMul {x} {b} {u} k hx hb ihx ek q tv hq et =
    let (n , kn , eb) = cntConst k hb ek
        (xv , ex , r1) = bind-just (IM.eval x) _ et
        r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Mul (bits (widthOf x)) xv y) eb)) r1
    in xv , ihx xv q ex hq ,
       trans (sym (just-inj r2)) (cong₂ (λ B K → mod2 B (+ xv ℤ.* K)) (cong bits (widthOf-sound hx)) (sym kn))

  ixBin : ∀ o x b u → x ∶ u → b ∶ u → IHF (Bin o x b) u → IHF x u → ∀ mk → mulK (Bin o x b) ≡ mk → ∀ q tv →
          HP.maybe (prE c (Bin o x b)) (λ _ → prE c x) mk ≡ HM.Just q → IM.eval (Bin o x b) ≡ just tv →
          Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* HP.maybe (+ 1) HP.id mk)))
  ixBin o x b u hx hb iht ihx HM.Nothing ek q tv hq et = ixDef {Bin o x b} {u} (tBin hx hb) iht q tv hq et
  ixBin Mul x b u hx hb iht ihx (HM.Just k) ek q tv hq et = ixMul k hx hb ihx ek q tv hq et
  ixBin Add x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin Sub x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin And x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin Or x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin Xor x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin UDiv x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin UMod x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin SDiv x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin SMod x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin UMulHi x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin SMulHi x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin (Fp _) x b u hx hb iht ihx (HM.Just k) () q tv hq et

  -- (i << k, k below the width: the index i, scaled by 2^k)
  shlEq : ∀ B x n → (n ℕ.<ᵇ B) ≡ true → shl B x n ≡ mod2 B (+ (x ℕ.* 2 ^ n))
  shlEq B x n e = cong (λ b → if b then mod2 B (+ (x ℕ.* 2 ^ n)) else 0) e

  ixShl : ∀ a e u v s → a ∶ u → e ∶ v → IHF a u → shlK Shl a e ≡ HM.Just s → ∀ q tv → prE c a ≡ HM.Just q →
          IM.eval (Shift Shl a e) ≡ just tv → Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* s)))
  ixShl a e u v s ha he iha es q tv hq et =
    let (k , ek , es2) = hbind (cntOf e) _ es
        (n , kn , en) = cntConst k he ek
        (lt , es3) = hifJ (ltI k (wBits (widthOf a))) (pow2 k) s es2
        (xv , ex , r1) = bind-just (IM.eval a) _ et
        (n2 , en2 , r2) = map-just (IM.shOp Shl (bits (widthOf a)) xv) (IM.eval e) r1
        nn = just-inj (trans (sym en2) en)
        ltb = trans (sym (ltW (widthOf a) n)) (subst (λ K → ltI K (wBits (widthOf a)) ≡ true) kn lt)
        Bu = cong bits (widthOf-sound ha)
    in xv , iha xv q ex hq ,
       trans (sym r2) (trans (cong (shl (bits (widthOf a)) xv) nn) (trans (shlEq (bits (widthOf a)) xv n ltb)
         (cong₂ (λ B K → mod2 B K) Bu (trans (ℤP.pos-* xv (2 ^ n)) (cong (λ K → + xv ℤ.* K) (trans (cong pow2 (sym kn)) es3))))))

  ixSh : ∀ o a e u v → a ∶ u → e ∶ v → IHF (Shift o a e) u → IHF a u → ∀ mk → shlK o a e ≡ mk → ∀ q tv →
         HP.maybe (prE c (Shift o a e)) (λ _ → prE c a) mk ≡ HM.Just q → IM.eval (Shift o a e) ≡ just tv →
         Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* HP.maybe (+ 1) HP.id mk)))
  ixSh o a e u v ha he iht iha HM.Nothing ek q tv hq et = ixDef {Shift o a e} {u} (tShift ha he) iht q tv hq et
  ixSh Shl a e u v ha he iht iha (HM.Just s) ek q tv hq et = ixShl a e u v s ha he iha ek q tv hq et
  ixSh Shr a e u v ha he iht iha (HM.Just s) () q tv hq et
  ixSh Sar a e u v ha he iht iha (HM.Just s) () q tv hq et

  ixSubOk : ∀ {t u} → t ∶ u → SubIH t u → ∀ q tv → ixSub c t ≡ HM.Just q → IM.eval t ≡ just tv →
            Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* ixSc t)))
  ixSubOk (tBin {o} {x} {b} hx hb) (iht , ihx) q tv hq et = ixBin o x b _ hx hb iht ihx (mulK (Bin o x b)) refl q tv hq et
  ixSubOk hh@(tConst lt) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tReg) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tMem h) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk (tShift {o} {a} {e} ha hc) (iht , iha) q tv hq et = ixSh o a e _ _ ha hc iht iha (shlK o a e) refl q tv hq et
  ixSubOk hh@(tRel ha hb) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tLogic ha hb) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tNot ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tUn ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tZExt lt ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tSExt lt ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tTrunc lt ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tSel hc ha hb) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tUnk) ih q tv hq et = ixDef hh ih q tv hq et

  -- (the address: the object's plus the index times the scale)
  ixAddr : ∀ B A o k sc xv n tv N → A ℤ.+ o ≡ k → k ≡ + n → tv ≡ mod2 B (+ xv ℤ.* sc) → N ≡ + xv →
           mod2 B ((A ℤ.+ o) ℤ.+ sc ℤ.* N) ≡ mod2 B (+ tv ℤ.+ + n)
  ixAddr B A o k sc xv n tv N ak kn te nx =
    trans (cong₂ (λ K N2 → mod2 B (K ℤ.+ sc ℤ.* N2)) ak nx)
      (trans (cong (mod2 B) (trans (ℤP.+-comm k (sc ℤ.* + xv)) (cong (ℤ._+ k) (ℤP.*-comm sc (+ xv)))))
        (trans (sym (mod2-+ˡ B (+ xv ℤ.* sc) k))
          (cong₂ (λ T K → mod2 B (+ T ℤ.+ K)) (sym te) kn)))

  ixPOk : ∀ w k aw sc nm i o s x vi → CS.eval (pe i) ≡ just vi →
          mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi))) ≡ x →
          Ok (bits w) x (ixQ c w k aw sc nm (pe i) o s)
  ixPOk W1 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 1)) nm aw (pe i) sc o s 0 x vi ei X (subst (_< 2 ^ 1) X (mod2-< 1 (+ load ρ 1 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W8 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 8)) nm aw (pe i) sc o s 7 x vi ei X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W16 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 16)) nm aw (pe i) sc o s 15 x vi ei X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W32 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 32)) nm aw (pe i) sc o s 31 x vi ei X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W64 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 64)) nm aw (pe i) sc o s 63 x vi ei X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))

  -- (the address needs only the low B bits of the index)
  adCong : ∀ B K sc N xv → mod2 B N ≡ xv → mod2 B (K ℤ.+ sc ℤ.* N) ≡ mod2 B (K ℤ.+ sc ℤ.* + xv)
  adCong B K sc N xv e =
    trans (sym (mod2-+ʳ B K (sc ℤ.* N)))
      (trans (cong (λ Z → mod2 B (K ℤ.+ + Z)) (trans (sym (mod2-*ʳ B sc N)) (cong (λ Y → mod2 B (sc ℤ.* + Y)) e)))
        (mod2-+ʳ B K (sc ℤ.* + xv)))

  -- (an index read as a signed number, or as it is: the same low bits)
  idxSel : ∀ m xv i → Ok (suc m) xv i → ∀ b → Ok (suc m) xv (HP.if b then i else PE.signedP (+ suc j) (+ suc m) i)
  idxSel m xv i o true  = o
  idxSel m xv i o false = castS-ok m xv i o

  idxOk : ∀ u xv i → Ok (bits u) xv i → Ok (bits u) xv (ixIdx (+ suc j) (wBits u) i)
  idxOk W1  xv (MkP e t ng w) o = idxSel 0 xv (MkP e t ng w) o ((HP.not ng HP.&& ltI w (wBits W1)) HP.|| HP.not (PE.cTyW (wBits W1) HP.|| eqI (wBits W1) (+ 64)))
  idxOk W8  xv (MkP e t ng w) o = idxSel 7 xv (MkP e t ng w) o ((HP.not ng HP.&& ltI w (wBits W8)) HP.|| HP.not (PE.cTyW (wBits W8) HP.|| eqI (wBits W8) (+ 64)))
  idxOk W16 xv (MkP e t ng w) o = idxSel 15 xv (MkP e t ng w) o ((HP.not ng HP.&& ltI w (wBits W16)) HP.|| HP.not (PE.cTyW (wBits W16) HP.|| eqI (wBits W16) (+ 64)))
  idxOk W32 xv (MkP e t ng w) o = idxSel 31 xv (MkP e t ng w) o ((HP.not ng HP.&& ltI w (wBits W32)) HP.|| HP.not (PE.cTyW (wBits W32) HP.|| eqI (wBits W32) (+ 64)))
  idxOk W64 xv (MkP e t ng w) o = idxSel 63 xv (MkP e t ng w) o ((HP.not ng HP.&& ltI w (wBits W64)) HP.|| HP.not (PE.cTyW (wBits W64) HP.|| eqI (wBits W64) (+ 64)))

  -- An indexed load, of an index whose low bits are xv.
  ixPOk2 : ∀ w u k sc nm i o s x xv → Ok (bits u) xv i →
           mod2 (bits w) (+ load ρ (bits w) (mod2 (bits u) ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* + xv))) ≡ x →
           Ok (bits w) x (ixP c w k (wBits u) sc nm i o s)
  ixPOk2 w u k sc nm i o s x xv oi X =
    let oq = idxOk u xv i oi
        A = + addr ρ nm ℤ.+ o
    in ixPOk w k (wBits u) sc nm (ixIdx (+ suc j) (wBits u) i) o s x (Ok.okX oq) (Ok.okEv oq)
         (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z))
                  (trans (cong (λ B → mod2 B (A ℤ.+ sc ℤ.* num (CS.tyOf (pe (ixIdx (+ suc j) (wBits u) i))) (Ok.okX oq))) (wAbs u))
                    (trans (cong (λ T → mod2 (bits u) (A ℤ.+ sc ℤ.* num T (Ok.okX oq))) (Ok.okTy oq))
                      (adCong (bits u) A sc _ xv (Ok.okLow oq))))) X)

  ifYes : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then X else HM.Nothing) ≡ HM.Just q → X ≡ HM.Just q
  ifYes true  e = e
  ifYes false ()

  -- (the hypothesis for the whole index term)
  subF : ∀ {t u} → t ∶ u → SubIH t u → IHF t u
  subF (tBin hx hb) (iht , ihx) = iht
  subF (tConst lt) ih = ih
  subF tReg ih = ih
  subF (tMem h) ih = ih
  subF (tShift ha hc) (iht , iha) = iht
  subF (tRel ha hb) ih = ih
  subF (tLogic ha hb) ih = ih
  subF (tNot ha) ih = ih
  subF (tUn ha) ih = ih
  subF (tZExt lt ha) ih = ih
  subF (tSExt lt ha) ih = ih
  subF (tTrunc lt ha) ih = ih
  subF (tSel hc ha hb) ih = ih
  subF tUnk ih = ih

  -- ---------------------------------------------------------------------------
  -- A strided index: the scale m times the elements' size, the index times m

  eqIT : ∀ x y → eqI x y ≡ true → x ≡ y
  eqIT (+ m) (+ n) e = cong +_ (≡ᵇ⇒≡ m n (subst T (sym e) tt))
  eqIT -[1+ m ] -[1+ n ] e = cong -[1+_] (≡ᵇ⇒≡ m n (subst T (sym e) tt))
  eqIT (+ m) -[1+ n ] ()
  eqIT -[1+ m ] (+ n) ()

  -- (the multiplier, of 8 bits, at the address width: not 1 bit)
  cmOk : ∀ v mn → mn < 256 → HP.not (eqI (wBits v) (+ 1)) ≡ true → Ok (bits v) (mod2 (bits v) (+ mn)) (constP (+ suc j) v (+ mn))
  cmOk W1  mn lt ()
  cmOk W8 mn lt e =
    let l2 = <-≤-trans lt (^-monoʳ-≤ 2 (≤ᵇ⇒≤ 8 8 tt)) in subst (λ z → Ok 8 z (constP (+ suc j) W8 (+ mn))) (sym (mod2-id 8 l2)) (const-ok W8 mn l2)
  cmOk W16 mn lt e =
    let l2 = <-≤-trans lt (^-monoʳ-≤ 2 (≤ᵇ⇒≤ 8 16 tt)) in subst (λ z → Ok 16 z (constP (+ suc j) W16 (+ mn))) (sym (mod2-id 16 l2)) (const-ok W16 mn l2)
  cmOk W32 mn lt e =
    let l2 = <-≤-trans lt (^-monoʳ-≤ 2 (≤ᵇ⇒≤ 8 32 tt)) in subst (λ z → Ok 32 z (constP (+ suc j) W32 (+ mn))) (sym (mod2-id 32 l2)) (const-ok W32 mn l2)
  cmOk W64 mn lt e =
    let l2 = <-≤-trans lt (^-monoʳ-≤ 2 (≤ᵇ⇒≤ 8 64 tt)) in subst (λ z → Ok 64 z (constP (+ suc j) W64 (+ mn))) (sym (mod2-id 64 l2)) (const-ok W64 mn l2)

  mulPW : ∀ u va vb a b → Ok (bits u) va a → Ok (bits u) vb b → Ok (bits u) (mod2 (bits u) (+ va ℤ.* + vb)) (mulP (wBits u) a b)
  mulPW W1 va vb a b oa ob = mulP-ok 1 va vb a b oa ob (≤ᵇ⇒≤ 1 64 tt)
  mulPW W8 va vb a b oa ob = mulP-ok 8 va vb a b oa ob (≤ᵇ⇒≤ 8 64 tt)
  mulPW W16 va vb a b oa ob = mulP-ok 16 va vb a b oa ob (≤ᵇ⇒≤ 16 64 tt)
  mulPW W32 va vb a b oa ob = mulP-ok 32 va vb a b oa ob (≤ᵇ⇒≤ 32 64 tt)
  mulPW W64 va vb a b oa ob = mulP-ok 64 va vb a b oa ob (≤ᵇ⇒≤ 64 64 tt)

  addPW : ∀ u va vb a b → Ok (bits u) va a → Ok (bits u) vb b → Ok (bits u) (mod2 (bits u) (+ va ℤ.+ + vb)) (addP (wBits u) a b)
  addPW W1 va vb a b oa ob = addP-ok 1 va vb a b oa ob (≤ᵇ⇒≤ 1 64 tt)
  addPW W8 va vb a b oa ob = addP-ok 8 va vb a b oa ob (≤ᵇ⇒≤ 8 64 tt)
  addPW W16 va vb a b oa ob = addP-ok 16 va vb a b oa ob (≤ᵇ⇒≤ 16 64 tt)
  addPW W32 va vb a b oa ob = addP-ok 32 va vb a b oa ob (≤ᵇ⇒≤ 32 64 tt)
  addPW W64 va vb a b oa ob = addP-ok 64 va vb a b oa ob (≤ᵇ⇒≤ 64 64 tt)

  mulIxOk : ∀ u v xv mn m q → Ok (bits u) xv q → Ok (bits u) mn (constP (+ suc j) v m) →
            Ok (bits u) (mod2 (bits u) (+ xv ℤ.* + mn)) (mulIx (+ suc j) (wBits u) v m q)
  mulIxOk u v xv mn m (MkP e t ng w) oq om = mulPW u xv mn (MkP e t ng w) (constP (+ suc j) v m) oq om

  offIOk : ∀ u v xv jn jj q → Ok (bits u) xv q → Ok (bits u) jn (constP (+ suc j) v jj) →
           Ok (bits u) (mod2 (bits u) (+ xv ℤ.+ + jn)) (offI (+ suc j) (wBits u) v jj q)
  offIOk u v xv jn jj (MkP e t ng w) oq oc = addPW u xv jn (MkP e t ng w) (constP (+ suc j) v jj) oq oc

  offMIOk : ∀ u v xv mn jn m jj q → Ok (bits u) xv q → Ok (bits u) mn (constP (+ suc j) v m) → Ok (bits u) jn (constP (+ suc j) v jj) →
            Ok (bits u) (mod2 (bits u) (+ mod2 (bits u) (+ xv ℤ.* + mn) ℤ.+ + jn)) (offMI (+ suc j) (wBits u) v m jj q)
  offMIOk u v xv mn jn m jj (MkP e t ng w) oq om oc =
    addPW u (mod2 (bits u) (+ xv ℤ.* + mn)) jn (mulP (wBits u) (MkP e t ng w) (constP (+ suc j) v m)) (constP (+ suc j) v jj)
          (mulPW u xv mn (MkP e t ng w) (constP (+ suc j) v m) oq om) oc

  ltP : ∀ u n → ltI (+ n) (pow2 (wBits u)) ≡ (n ℕ.<ᵇ 2 ^ bits u)
  ltP W1 n = refl
  ltP W8 n = refl
  ltP W16 n = refl
  ltP W32 n = refl
  ltP W64 n = refl

  -- (a number of steps: not negative, below 2^bits u, a constant of the
  -- index term's width)
  jConst : ∀ t u jj → t ∶ u → leI (+ 0) jj ≡ true → ltI jj (pow2 (wBits u)) ≡ true →
           Σ ℕ (λ jn → (jj ≡ + jn) ⊗ ((jn < 2 ^ bits u) ⊗ Ok (bits u) jn (constP (+ suc j) (widthOf t) jj)))
  jConst t u jj ht e0 el =
    let (jn , ejn) = le0 jj e0
        el2 = subst (λ J → ltI J (pow2 (wBits u)) ≡ true) ejn el
        lt = <ᵇ⇒< jn (2 ^ bits u) (subst T (sym (trans (sym (ltP u jn)) el2)) tt)
        lt2 = subst (λ v → jn < 2 ^ bits v) (sym (widthOf-sound ht)) lt
        oc = subst (λ v → Ok (bits v) jn (constP (+ suc j) (widthOf t) jj)) (widthOf-sound ht)
               (subst (λ J → Ok (bits (widthOf t)) jn (constP (+ suc j) (widthOf t) J)) (sym ejn) (const-ok (widthOf t) jn lt2))
    in jn , ejn , lt , oc

  swap3 : ∀ a b c → a ℤ.+ (b ℤ.+ c) ≡ b ℤ.+ (a ℤ.+ c)
  swap3 a b c = trans (sym (ℤP.+-assoc a b c)) (trans (cong (ℤ._+ c) (ℤP.+-comm a b)) (ℤP.+-assoc b a c))

  -- (kb, plus sz times the index z plus j, is k plus the scaled index y)
  offEqG : ∀ kb sz Z J k Y → sz ℤ.* Z ≡ Y → kb ℤ.+ J ℤ.* sz ≡ k → kb ℤ.+ sz ℤ.* (Z ℤ.+ J) ≡ Y ℤ.+ k
  offEqG kb sz Z J k Y eY E =
    trans (cong (λ Z → kb ℤ.+ Z) (ℤP.*-distribˡ-+ sz Z J))
      (trans (swap3 kb (sz ℤ.* Z) (sz ℤ.* J)) (cong₂ ℤ._+_ eY (trans (cong (λ Z → kb ℤ.+ Z) (ℤP.*-comm sz J)) E)))

  -- (the address of the index term's value plus k, as kb plus sz times
  -- the printed index: i + j, and i * m + j)
  offAd : ∀ B tv k xv jn kb sz sc → tv ≡ mod2 B (+ xv ℤ.* sc) → sc ≡ sz → kb ℤ.+ + jn ℤ.* sz ≡ k →
          mod2 B (+ tv ℤ.+ k) ≡ mod2 B (kb ℤ.+ sz ℤ.* + mod2 B (+ xv ℤ.+ + jn))
  offAd B tv k xv jn kb sz sc te esz E =
    trans (cong (λ T → mod2 B (+ T ℤ.+ k)) te)
      (trans (mod2-+ˡ B (+ xv ℤ.* sc) k)
        (trans (cong (mod2 B) (trans (cong (λ S → + xv ℤ.* S ℤ.+ k) esz)
                 (sym (offEqG kb sz (+ xv) (+ jn) k (+ xv ℤ.* sz) (ℤP.*-comm sz (+ xv)) E))))
          (adCong B kb sz (+ xv ℤ.+ + jn) (mod2 B (+ xv ℤ.+ + jn)) refl)))

  offAdM : ∀ B tv k xv mn jn kb sz sc → tv ≡ mod2 B (+ xv ℤ.* sc) → + mn ℤ.* sz ≡ sc → kb ℤ.+ + jn ℤ.* sz ≡ k →
           mod2 B (+ tv ℤ.+ k) ≡ mod2 B (kb ℤ.+ sz ℤ.* + mod2 B (+ mod2 B (+ xv ℤ.* + mn) ℤ.+ + jn))
  offAdM B tv k xv mn jn kb sz sc te emz E =
    trans (cong (λ T → mod2 B (+ T ℤ.+ k)) te)
      (trans (mod2-+ˡ B (+ xv ℤ.* sc) k)
        (trans (cong (mod2 B) (trans (cong (λ S → + xv ℤ.* S ℤ.+ k) (sym emz))
                 (sym (offEqG kb sz (+ xv ℤ.* + mn) (+ jn) k (+ xv ℤ.* (+ mn ℤ.* sz))
                         (trans (ℤP.*-comm sz (+ xv ℤ.* + mn)) (ℤP.*-assoc (+ xv) (+ mn) sz)) E))))
          (adCong B kb sz (+ xv ℤ.* + mn ℤ.+ + jn) (mod2 B (+ mod2 B (+ xv ℤ.* + mn) ℤ.+ + jn)) (sym (mod2-+ˡ B (+ xv ℤ.* + mn) (+ jn))))))

  ixMulFact : ∀ {t u} → t ∶ u → SubIH t u → ∀ q mn sz → ixSc t ≡ sz ℤ.* + mn → ixSub c t ≡ HM.Just q →
              Ok (bits u) (mod2 (bits u) (+ mn)) (constP (+ suc j) (widthOf t) (+ mn)) → ∀ tv → IM.eval t ≡ just tv →
              Σ ℕ (λ yv → Ok (bits u) yv (mulIx (+ suc j) (wBits u) (widthOf t) (+ mn) q) ⊗ (tv ≡ mod2 (bits u) (+ yv ℤ.* sz)))
  ixMulFact {t} {u} ht sih q mn sz esc hq oc tv et =
    let (xv , oq , te) = ixSubOk ht sih q tv hq et
        B = bits u
    in mod2 B (+ xv ℤ.* + mod2 B (+ mn)) , mulIxOk u (widthOf t) xv (mod2 B (+ mn)) (+ mn) q oq oc ,
       trans te (trans (cong (λ K → mod2 B (+ xv ℤ.* K)) esc)
         (trans (cong (mod2 B) (trans (cong (+ xv ℤ.*_) (ℤP.*-comm sz (+ mn))) (sym (ℤP.*-assoc (+ xv) (+ mn) sz))))
           (trans (sym (mod2-*ˡ B (+ xv ℤ.* + mn) sz))
             (cong (λ Y → mod2 B (+ Y ℤ.* sz)) (sym (mod2-*ʳ B (+ xv) (+ mn)))))))

  -- (what r points at, at the index: of the load's width)
  pixPOk : ∀ w r sc i x vi → CS.eval (pe i) ≡ just vi →
           mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi))) ≡ x → Ok (bits w) x (pixQ c r w sc (pe i))
  pixPOk W1 r sc i x vi ei X = pixV (sas (regName r) (+ 0) (+ 1)) (regName r) (wBits (regW r)) (pe i) sc 0 x vi ei X (subst (_< 2 ^ 1) X (mod2-< 1 (+ load ρ 1 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  pixPOk W8 r sc i x vi ei X = pixV (sas (regName r) (+ 0) (+ 8)) (regName r) (wBits (regW r)) (pe i) sc 7 x vi ei X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  pixPOk W16 r sc i x vi ei X = pixV (sas (regName r) (+ 0) (+ 16)) (regName r) (wBits (regW r)) (pe i) sc 15 x vi ei X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  pixPOk W32 r sc i x vi ei X = pixV (sas (regName r) (+ 0) (+ 32)) (regName r) (wBits (regW r)) (pe i) sc 31 x vi ei X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  pixPOk W64 r sc i x vi ei X = pixV (sas (regName r) (+ 0) (+ 64)) (regName r) (wBits (regW r)) (pe i) sc 63 x vi ei X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))

  pixPOk2 : ∀ w r sc i x xv → Ok (bits (regW r)) xv i →
            mod2 (bits w) (+ load ρ (bits w) (mod2 (bits (regW r)) (+ var ρ (regName r) ℤ.+ sc ℤ.* + xv))) ≡ x →
            Ok (bits w) x (pixP c r w sc i)
  pixPOk2 w r sc i x xv oi X =
    let oq = idxOk (regW r) xv i oi
        V = + var ρ (regName r)
    in pixPOk w r sc (ixIdx (+ suc j) (wBits (regW r)) i) x (Ok.okX oq) (Ok.okEv oq)
         (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z))
                  (trans (cong (λ B → mod2 B (V ℤ.+ sc ℤ.* num (CS.tyOf (pe (ixIdx (+ suc j) (wBits (regW r)) i))) (Ok.okX oq))) (wAbs (regW r)))
                    (trans (cong (λ T → mod2 (bits (regW r)) (V ℤ.+ sc ℤ.* num T (Ok.okX oq))) (Ok.okTy oq))
                      (adCong (bits (regW r)) V sc _ xv (Ok.okLow oq))))) X)

  -- ---------------------------------------------------------------------------
  -- The loads, generic in what is concluded of the place printed (G w va p:
  -- p is printed for a w-bit load at va): the five places PrintE prints, each
  -- from the address it computes being va (the kit), the rest the same. Its
  -- instances: the load's value (ValG, Top's caseMem) and the place itself
  -- (a store's, Anamorph.C.PrintS.Store).
  module MemG (G : W → ℕ → P → Set)
    (kLoad : ∀ w u va pa p → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → G w va p)
    (kGlob : ∀ w nm va p → addr ρ nm ≡ va → globM c nm w ≡ HM.Just p → G w va p)
    (kAt : ∀ w r o s va → va ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o) → G w va (atP c r o s w))
    (kIx : ∀ w u k sc nm i o s va xv → Ok (bits u) xv i → mod2 (bits u) ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* + xv) ≡ va →
           G w va (ixP c w k (wBits u) sc nm i o s))
    (kPix : ∀ w r sc i va xv → Ok (bits (regW r)) xv i → mod2 (bits (regW r)) (+ var ρ (regName r) ℤ.+ sc ℤ.* + xv) ≡ va →
            G w va (pixP c r w sc i)) where

    -- (a load at the address's exact value)
    memOld : ∀ w a u x p → a ∶ u → IHF a u → IM.eval a ≡ just x →
             (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) ≡ HM.Just p → G w x p
    memOld w a u x p ha iha he hp =
      let (pa , epa , q1) = hbind (prE c a) _ hp
      in kLoad w u x pa p (exAt u x pa (iha x pa he epa))
               (subst (λ v → memP (+ suc j) (wBits w) (wBits v) pa ≡ HM.Just p) (widthOf-sound ha) q1)

    atRb : ∀ w r o q x → x ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o) →
           ∀ (b : Bool) (ms : HM.Maybe AtS) → (HP.if b then HP.maybe HM.Nothing (λ s → HM.Just (atP c r o s w)) ms else HM.Nothing) ≡ HM.Just q →
           G w x q
    atRb w r o q x X false ms        ()
    atRb w r o q x X true  HM.Nothing ()
    atRb w r o q x X true  (HM.Just s) e = subst (G w x) (hjust e) (kAt w r o s x X)

    atMb : ∀ w a u x q → a ∶ u → IM.eval a ≡ just x → ∀ mr → ptrReg c a ≡ mr →
           HP.maybe HM.Nothing (atR c w (ptrOff a)) mr ≡ HM.Just q → G w x q
    atMb w a u x q ha he HM.Nothing  er ()
    atMb w a u x q ha he (HM.Just r) er e =
      atRb w r (ptrOff a) q x (addrR r ha er x he)
              (isPtr (regName r)) (sa (regName r) (ptrOff a) (wBits w)) e

    atOk : ∀ w a u x q → a ∶ u → IM.eval a ≡ just x → atM c w a ≡ HM.Just q → G w x q
    atOk w a u x q ha he e = atMb w a u x q ha he (ptrReg c a) refl (ifNo (eqI (wBits w) (+ 1)) e)

    -- (the object found, the index printed)
    -- An indexed load found, from the index's value: scaled by sc, as q prints it.
    ixFoundG : ∀ w t b u x p k n nm o s sc q → t ∶ u → IM.eval (Bin Add t b) ≡ just x →
               k ≡ + n → IM.eval b ≡ just n → si k sc (wBits w) ≡ HM.Just (MkIx nm o s) →
               (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* sc)))) →
               HM.Just (ixP c w k (wBits u) sc nm (exactP (+ suc j) (wBits u) q) o s) ≡ HM.Just p → G w x p
    ixFoundG w t b u x p k n nm o s sc q ht he kn eb eix fact hp2 =
      let (tv , et , r1) = bind-just (IM.eval t) _ he
          r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Add (bits (widthOf t)) tv y) eb)) r1
          (xv , oq , te) = fact tv et
          (oi , ni) = exAt u xv q oq
          va2 = trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ tv ℤ.+ + n)) (cong bits (widthOf-sound ht)))
          ad = trans (ixAddr (bits u) (+ addr ρ nm) o k sc xv n tv (+ xv) (ixs k sc (wBits w) nm o s eix) kn te refl) (sym va2)
      in subst (G w x) (hjust hp2)
           (kIx w u k sc nm (exactP (+ suc j) (wBits u) q) o s x xv oi ad)

    -- As ixFoundG, the object's elements at kb: the index's value and the
    -- constant's place the load as kb plus sc times it (fact).
    ixFoundB : ∀ w t b u x p k n kb nm o s sc q → t ∶ u → IM.eval (Bin Add t b) ≡ just x →
               k ≡ + n → IM.eval b ≡ just n → si kb sc (wBits w) ≡ HM.Just (MkIx nm o s) →
               (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ yv → Ok (bits u) yv q ⊗ (mod2 (bits u) (+ tv ℤ.+ k) ≡ mod2 (bits u) (kb ℤ.+ sc ℤ.* + yv)))) →
               HM.Just (ixP c w kb (wBits u) sc nm (exactP (pib c) (wBits u) q) o s) ≡ HM.Just p → G w x p
    ixFoundB w t b u x p k n kb nm o s sc q ht he kn eb eix fact hp2 =
      let (tv , et , r1) = bind-just (IM.eval t) _ he
          r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Add (bits (widthOf t)) tv y) eb)) r1
          (yv , oq , F) = fact tv et
          (oi , ni) = exAt u yv q oq
          va2 = trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ tv ℤ.+ + n)) (cong bits (widthOf-sound ht)))
          ad = trans (cong (λ K → mod2 (bits u) (K ℤ.+ sc ℤ.* + yv)) (ixs kb sc (wBits w) nm o s eix))
                 (trans (sym F) (trans (cong (λ K → mod2 (bits u) (+ tv ℤ.+ K)) kn) (sym va2)))
      in subst (G w x) (hjust hp2)
           (kIx w u kb sc nm (exactP (+ suc j) (wBits u) q) o s x yv oi ad)

    ixFound : ∀ w t b u x p k n nm o s → t ∶ u → b ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x →
              k ≡ + n → IM.eval b ≡ just n → si k (ixSc t) (wBits w) ≡ HM.Just (MkIx nm o s) →
              ixAt c w k (wBits u) t (MkIx nm o s) ≡ HM.Just p → G w x p
    ixFound w t b u x p k n nm o s ht hb sih he kn eb eix hp =
      let (q , hq , hp2) = hbind (ixSub c t) _ hp
      in ixFoundG w t b u x p k n nm o s (ixSc t) q ht he kn eb eix (λ tv et → ixSubOk ht sih q tv hq et) hp2

    ixMulFound : ∀ w t b u x p k n mn nm o s → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
                 mn < 256 → HP.not (eqI (wBits u) (+ 1)) ≡ true → ixSc t ≡ divI (ixSc t) (+ mn) ℤ.* + mn →
                 si k (divI (ixSc t) (+ mn)) (wBits w) ≡ HM.Just (MkIx nm o s) →
                 ixAtM c w k (wBits u) t (+ mn) (MkIx nm o s) ≡ HM.Just p → G w x p
    ixMulFound w t b u x p k n mn nm o s ht sih he kn eb lt n1 esc eix hp =
      let (q , hq , hp2) = hbind (ixSub c t) _ hp
          oc = subst (λ v → Ok (bits v) (mod2 (bits v) (+ mn)) (constP (+ suc j) (widthOf t) (+ mn))) (widthOf-sound ht)
                     (cmOk (widthOf t) mn lt (subst (λ v → HP.not (eqI (wBits v) (+ 1)) ≡ true) (sym (widthOf-sound ht)) n1))
      in ixFoundG w t b u x p k n nm o s (divI (ixSc t) (+ mn)) (mulIx (pib c) (wBits u) (widthOf t) (+ mn) q) ht he kn eb eix
           (λ tv et → ixMulFact ht sih q mn (divI (ixSc t) (+ mn)) esc hq oc tv et) hp2

    ixMulIx : ∀ w t b u x p k n mn → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              mn < 256 → HP.not (eqI (wBits u) (+ 1)) ≡ true → ixSc t ≡ divI (ixSc t) (+ mn) ℤ.* + mn →
              ∀ ix → si k (divI (ixSc t) (+ mn)) (wBits w) ≡ HM.Just ix → ixAtM c w k (wBits u) t (+ mn) ix ≡ HM.Just p → G w x p
    ixMulIx w t b u x p k n mn ht sih he kn eb lt n1 esc (MkIx nm o s) eix hp = ixMulFound w t b u x p k n mn nm o s ht sih he kn eb lt n1 esc eix hp

    ixMulOk : ∀ w t b u x p k n m mn → m ≡ + mn → mn < 256 → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              ixMulC c w k (wBits u) t m ≡ HM.Just p → G w x p
    ixMulOk w t b u x p k n m mn em lt ht sih he kn eb hp =
      let hp0 = subst (λ M → ixMulC c w k (wBits u) t M ≡ HM.Just p) em hp
          (bc , hp1) = hifM (HP.not (eqI (wBits u) (+ 1)) HP.&& eqI (ixSc t) (mulI (divI (ixSc t) (+ mn)) (+ mn))) _ p hp0
          (n1 , e2) = hAnd _ _ bc
          (ix , eix , hp2) = hbind (si k (divI (ixSc t) (+ mn)) (wBits w)) _ hp1
      in ixMulIx w t b u x p k n mn ht sih he kn eb lt n1 (eqIT _ _ e2) ix eix hp2

    ixMuls4V : ∀ w t b u x p k n m4 m8 mn4 mn8 → m4 ≡ + mn4 → m8 ≡ + mn8 → mn4 < 256 → mn8 < 256 → t ∶ u → SubIH t u →
               IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
               ∀ (r : HM.Maybe P) → ixMulC c w k (wBits u) t m4 ≡ r → HP.maybe (ixMulC c w k (wBits u) t m8) HM.Just r ≡ HM.Just p → G w x p
    ixMuls4V w t b u x p k n m4 m8 mn4 mn8 e4 e8 l4 l8 ht sih he kn eb (HM.Just q) er hp = ixMulOk w t b u x p k n m4 mn4 e4 l4 ht sih he kn eb (trans er hp)
    ixMuls4V w t b u x p k n m4 m8 mn4 mn8 e4 e8 l4 l8 ht sih he kn eb HM.Nothing er hp = ixMulOk w t b u x p k n m8 mn8 e8 l8 ht sih he kn eb hp

    ixMulsV : ∀ w t b u x p k n m2 m4 m8 mn2 mn4 mn8 → m2 ≡ + mn2 → m4 ≡ + mn4 → m8 ≡ + mn8 → mn2 < 256 → mn4 < 256 → mn8 < 256 →
              t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              ∀ (r : HM.Maybe P) → ixMulC c w k (wBits u) t m2 ≡ r →
              HP.maybe (HP.maybe (ixMulC c w k (wBits u) t m8) HM.Just (ixMulC c w k (wBits u) t m4)) HM.Just r ≡ HM.Just p → G w x p
    ixMulsV w t b u x p k n m2 m4 m8 mn2 mn4 mn8 e2 e4 e8 l2 l4 l8 ht sih he kn eb (HM.Just q) er hp = ixMulOk w t b u x p k n m2 mn2 e2 l2 ht sih he kn eb (trans er hp)
    ixMulsV w t b u x p k n m2 m4 m8 mn2 mn4 mn8 e2 e4 e8 l2 l4 l8 ht sih he kn eb HM.Nothing er hp =
      ixMuls4V w t b u x p k n m4 m8 mn4 mn8 e4 e8 l4 l8 ht sih he kn eb (ixMulC c w k (wBits u) t m4) refl hp

    -- The constant jj steps of the index's scale sz past kb: the index plus
    -- jj, of the object at kb.
    ixOffAtL : ∀ w t b u x p k n kb sz jj jn nm o s → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
               si kb sz (wBits w) ≡ HM.Just (MkIx nm o s) → ixSc t ≡ sz → jj ≡ + jn → kb ℤ.+ jj ℤ.* sz ≡ k →
               Ok (bits u) jn (constP (+ suc j) (widthOf t) jj) →
               ixOffAt c w kb (wBits u) t sz jj (MkIx nm o s) ≡ HM.Just p → G w x p
    ixOffAtL w t b u x p k n kb sz jj jn nm o s ht sih he kn eb eix esz ejn E ocj hp =
      let (q , hq , hp2) = hbind (ixSub c t) _ hp
          E2 = subst (λ J → kb ℤ.+ J ℤ.* sz ≡ k) ejn E
      in ixFoundB w t b u x p k n kb nm o s sz (offI (pib c) (wBits u) (widthOf t) jj q) ht he kn eb eix
           (λ tv et → let (xv , oq , te) = ixSubOk ht sih q tv hq et
                      in mod2 (bits u) (+ xv ℤ.+ + jn) , offIOk u (widthOf t) xv jn jj q oq ocj , offAd (bits u) tv k xv jn kb sz (ixSc t) te esz E2)
           hp2

    -- (the scale m steps of sz: the index times m plus jj)
    ixOffAtML : ∀ w t b u x p k n kb sz m mn jj jn nm o s → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
                si kb sz (wBits w) ≡ HM.Just (MkIx nm o s) → m ≡ + mn → m ℤ.* sz ≡ ixSc t → jj ≡ + jn → kb ℤ.+ jj ℤ.* sz ≡ k →
                Ok (bits u) mn (constP (+ suc j) (widthOf t) m) → Ok (bits u) jn (constP (+ suc j) (widthOf t) jj) →
                ixOffAtM c w kb (wBits u) t sz m jj (MkIx nm o s) ≡ HM.Just p → G w x p
    ixOffAtML w t b u x p k n kb sz m mn jj jn nm o s ht sih he kn eb eix emn emz ejn E ocm ocj hp =
      let (q , hq , hp2) = hbind (ixSub c t) _ hp
          E2 = subst (λ J → kb ℤ.+ J ℤ.* sz ≡ k) ejn E
          emz2 = subst (λ M → M ℤ.* sz ≡ ixSc t) emn emz
      in ixFoundB w t b u x p k n kb nm o s sz (offMI (pib c) (wBits u) (widthOf t) m jj q) ht he kn eb eix
           (λ tv et → let (xv , oq , te) = ixSubOk ht sih q tv hq et
                      in mod2 (bits u) (+ mod2 (bits u) (+ xv ℤ.* + mn) ℤ.+ + jn) , offMIOk u (widthOf t) xv mn jn m jj q oq ocm ocj ,
                         offAdM (bits u) tv k xv mn jn kb sz (ixSc t) te emz2 E2)
           hp2

    ixOffSelL : ∀ w t b u x p k n kb sz nm o s → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
                si kb sz (wBits w) ≡ HM.Just (MkIx nm o s) → ixOffOk (wBits u) sz (ixSc t) kb k ≡ true →
                ∀ bb → eqI (ixSc t) sz ≡ bb →
                (HP.if bb then ixOffAt c w kb (wBits u) t sz (divI (subI k kb) sz) (MkIx nm o s)
                 else ixOffAtM c w kb (wBits u) t sz (divI (ixSc t) sz) (divI (subI k kb) sz) (MkIx nm o s)) ≡ HM.Just p → G w x p
    ixOffSelL w t b u x p k n kb sz nm o s ht sih he kn eb eix oc true ee hp =
      let (jc , mc) = hAnd (jOk (wBits u) sz kb k) (mOk (wBits u) sz (ixSc t)) oc
          (jr , je) = hAnd _ _ jc
          (j0 , jl) = hAnd _ _ jr
          (jn , ejn , ltj , ocj) = jConst t u _ ht j0 jl
      in ixOffAtL w t b u x p k n kb sz _ jn nm o s ht sih he kn eb eix (eqIT _ _ ee) ejn (eqIT _ _ je) ocj hp
    ixOffSelL w t b u x p k n kb sz nm o s ht sih he kn eb eix oc false ee hp =
      let (jc , mc) = hAnd (jOk (wBits u) sz kb k) (mOk (wBits u) sz (ixSc t)) oc
          (jr , je) = hAnd _ _ jc
          (j0 , jl) = hAnd _ _ jr
          (mr , me) = hAnd _ _ mc
          (m0 , ml) = hAnd _ _ mr
          (jn , ejn , ltj , ocj) = jConst t u _ ht j0 jl
          (mn , emn , ltm , ocm) = jConst t u _ ht m0 ml
      in ixOffAtML w t b u x p k n kb sz _ mn _ jn nm o s ht sih he kn eb eix emn (eqIT _ _ me) ejn (eqIT _ _ je) ocm ocj hp

    ixOffIx : ∀ w t b u x p k n kb sz → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              ixOffOk (wBits u) sz (ixSc t) kb k ≡ true → ∀ ix → si kb sz (wBits w) ≡ HM.Just ix →
              (HP.if eqI (ixSc t) sz then ixOffAt c w kb (wBits u) t sz (divI (subI k kb) sz) ix
               else ixOffAtM c w kb (wBits u) t sz (divI (ixSc t) sz) (divI (subI k kb) sz) ix) ≡ HM.Just p → G w x p
    ixOffIx w t b u x p k n kb sz ht sih he kn eb oc (MkIx nm o s) eix hp =
      ixOffSelL w t b u x p k n kb sz nm o s ht sih he kn eb eix oc (eqI (ixSc t) sz) refl hp

    ixOffBL : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              ∀ (bh : IxB) → ixOffB c w k (wBits u) t bh ≡ HM.Just p → G w x p
    ixOffBL w t b u x p k n ht sih he kn eb (MkIxB kb sz) hp =
      let (oc , hp1) = hifM (ixOffOk (wBits u) sz (ixSc t) kb k) _ p hp
          (ix , eix , hp2) = hbind (si kb sz (wBits w)) _ hp1
      in ixOffIx w t b u x p k n kb sz ht sih he kn eb oc ix eix hp2

    ixOffL : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
             ixOff c w k (wBits u) t ≡ HM.Just p → G w x p
    ixOffL w t b u x p k n ht sih he kn eb hp =
      let (bh , _ , hp1) = hbind (ixb k (wBits w)) _ hp in ixOffBL w t b u x p k n ht sih he kn eb bh hp1

    -- (ixMuls, else ixOff)
    ixOMOk : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
             ∀ (r : HM.Maybe P) → ixMuls c w k (wBits u) t ≡ r → HP.maybe (ixOff c w k (wBits u) t) HM.Just r ≡ HM.Just p → G w x p
    ixOMOk w t b u x p k n ht sih he kn eb (HM.Just q) er hp =
      ixMulsV w t b u x p k n _ _ _ 2 4 8 refl refl refl (≤ᵇ⇒≤ 3 256 tt) (≤ᵇ⇒≤ 5 256 tt) (≤ᵇ⇒≤ 9 256 tt) ht sih he kn eb _ refl (trans er hp)
    ixOMOk w t b u x p k n ht sih he kn eb HM.Nothing er hp = ixOffL w t b u x p k n ht sih he kn eb hp

    ixWhFound : ∀ w t b u x p k n nm o s → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x →
                k ≡ + n → IM.eval b ≡ just n → si k (+ 1) (wBits w) ≡ HM.Just (MkIx nm o s) →
                ixWhole c w k (wBits u) t (MkIx nm o s) ≡ HM.Just p → G w x p
    ixWhFound w t b u x p k n nm o s ht sih he kn eb eix hp =
      let (q , hq , hp2) = hbind (prE c t) _ hp
      in ixFoundG w t b u x p k n nm o s (+ 1) q ht he kn eb eix (λ tv et → ixDef ht (subF ht sih) q tv hq et) hp2

    ixWhN : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
            ∀ mi → si k (+ 1) (wBits w) ≡ mi → HP.maybe (HP.maybe (ixOff c w k (wBits u) t) HM.Just (ixMuls c w k (wBits u) t)) (ixWhole c w k (wBits u) t) mi ≡ HM.Just p → G w x p
    ixWhN w t b u x p k n ht sih he kn eb HM.Nothing ei hp = ixOMOk w t b u x p k n ht sih he kn eb (ixMuls c w k (wBits u) t) refl hp
    ixWhN w t b u x p k n ht sih he kn eb (HM.Just (MkIx nm o s)) ei hp = ixWhFound w t b u x p k n nm o s ht sih he kn eb ei hp

    ixNm : ∀ w t b u x p k n → t ∶ u → b ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
           ∀ mi → si k (ixSc t) (wBits w) ≡ mi →
           HP.maybe (HP.maybe (HP.maybe (ixOff c w k (wBits u) t) HM.Just (ixMuls c w k (wBits u) t)) (ixWhole c w k (wBits u) t) (si k (+ 1) (wBits w))) (ixAt c w k (wBits u) t) mi ≡ HM.Just p → G w x p
    ixNm w t b u x p k n ht hb sih he kn eb HM.Nothing ei hp = ixWhN w t b u x p k n ht sih he kn eb (si k (+ 1) (wBits w)) refl hp
    ixNm w t b u x p k n ht hb sih he kn eb (HM.Just (MkIx nm o s)) ei hp = ixFound w t b u x p k n nm o s ht hb sih he kn eb ei hp

    -- A load through a pointer variable r at an index term t: the index's
    -- value (from fact), scaled by sc, plus the address r holds.
    pixFoundG : ∀ w r t u p va tv sc q → t ∶ u → regW r ≡ u →
                IM.eval t ≡ just tv → va ≡ mod2 (bits u) (+ var ρ (regName r) ℤ.+ + tv) →
                (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* sc)))) →
                HM.Just (pixP c r w sc (exactP (+ suc j) (wBits u) q)) ≡ HM.Just p → G w va p
    pixFoundG w r t u p va tv sc q ht ru et ev fact hp2 =
      let (xv , oq , te) = fact tv et
          (oi , ni) = exAt u xv q oq
          V = + var ρ (regName r)
          ad = trans (cong (λ B → mod2 B (V ℤ.+ sc ℤ.* + xv)) (cong bits ru))
                 (trans (cong (λ z → mod2 (bits u) (V ℤ.+ z)) (ℤP.*-comm sc (+ xv)))
                   (trans (sym (mod2-+ʳ (bits u) V (+ xv ℤ.* sc)))
                     (trans (cong (λ T → mod2 (bits u) (V ℤ.+ + T)) (sym te)) (sym ev))))
      in subst (G w va) (hjust hp2)
           (kPix w r sc (exactP (+ suc j) (wBits u) q) va xv (subst (λ v → Ok (bits v) xv (exactP (+ suc j) (wBits u) q)) (sym ru) oi) ad)

    pixTryOk : ∀ w r t u p va tv → t ∶ u → SubIH t u → regW r ≡ u →
               IM.eval t ≡ just tv → va ≡ mod2 (bits u) (+ var ρ (regName r) ℤ.+ + tv) → pixTry c w r t ≡ HM.Just p → G w va p
    pixTryOk w r t u p va tv ht sih ru et ev hp =
      let (sz , _ , hp1) = hbind (elm (regName r)) _
                             (ifYes (isPtr (regName r) HP.&& HP.maybe false isDeref (sa (regName r) (+ 0) (wBits w))) hp)
          wu = cong wBits (widthOf-sound ht)
      in pixIf (eqI (ixSc t) sz) (eqI sz (+ 1))
           (λ e → let (q , hq , hp2) = hbind (ixSub c t) _ e
                  in pixFoundG w r t u p va tv (ixSc t) q ht ru et ev (λ tv2 et2 → ixSubOk ht sih q tv2 hq et2)
                       (subst (λ B → HM.Just (pixP c r w (ixSc t) (exactP (+ suc j) B q)) ≡ HM.Just p) wu hp2))
           (λ e → let (q , hq , hp2) = hbind (prE c t) _ e
                  in pixFoundG w r t u p va tv (+ 1) q ht ru et ev (λ tv2 et2 → ixDef ht (subF ht sih) q tv2 hq et2)
                       (subst (λ B → HM.Just (pixP c r w (+ 1) (exactP (+ suc j) B q)) ≡ HM.Just p) wu hp2))
           hp1

    pixMR : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → IM.eval (Bin Add t b) ≡ just x →
            ∀ mr → regOf c b ≡ mr → HP.maybe HM.Nothing (λ r → pixTry c w r t) mr ≡ HM.Just p → G w x p
    pixMR w t b u x p ht hb sih he HM.Nothing er ()
    pixMR w t b u x p ht hb sih he (HM.Just r) er hp =
      let (eb , wb) = regOfE r hb er
          (tv , et , r1) = bind-just (IM.eval t) _ he
          r2 = trans (sym (cong (λ m → m >>= λ z → IM.binOp Add (bits (widthOf t)) tv z) eb)) r1
          ru = trans (sym wb) (widthOf-sound hb)
      in pixTryOk w r t u p x tv ht sih ru et
           (trans (sym (just-inj r2)) (cong₂ mod2 (cong bits (widthOf-sound ht)) (ℤP.+-comm (+ tv) (+ var ρ (regName r))))) hp

    -- (which operand is the pointer variable: the left one, else the right)
    pixMOk : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → SubIH b u → IM.eval (Bin Add t b) ≡ just x →
             ∀ mr → regOf c t ≡ mr → HP.maybe (HP.maybe HM.Nothing (λ r → pixTry c w r t) (regOf c b)) (λ r → pixTry c w r b) mr ≡ HM.Just p →
             G w x p
    pixMOk w t b u x p ht hb siht sihb he (HM.Just r) er hp =
      let (et , wt) = regOfE r ht er
          r1 = trans (sym (cong (λ m → m >>= λ y → IM.eval b >>= λ z → IM.binOp Add (bits (widthOf t)) y z) et)) he
          (tv , eb , r2) = bind-just (IM.eval b) _ r1
          ru = trans (sym wt) (widthOf-sound ht)
      in pixTryOk w r b u p x tv hb sihb ru eb
           (trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ var ρ (regName r) ℤ.+ + tv)) (cong bits (widthOf-sound ht)))) hp
    pixMOk w t b u x p ht hb siht sihb he HM.Nothing er hp = pixMR w t b u x p ht hb siht he (regOf c b) refl hp

    ixCnt : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → SubIH b u → IM.eval (Bin Add t b) ≡ just x → ∀ mk → cntOf b ≡ mk →
            HP.maybe (pixM c w t b) (λ k → ixTry c w k t) mk ≡ HM.Just p → G w x p
    ixCnt w t b u x p ht hb sih sihb he HM.Nothing ek hp = pixMOk w t b u x p ht hb sih sihb he (regOf c t) refl hp
    ixCnt w t b u x p ht hb sih sihb he (HM.Just k) ek hp =
      let (n , kn , eb) = cntConst k hb ek
      in ixNm w t b u x p k n ht hb sih he kn eb (si k (ixSc t) (wBits w)) refl
              (subst (λ v → HP.maybe (HP.maybe (HP.maybe (ixOff c w k (wBits v) t) HM.Just (ixMuls c w k (wBits v) t)) (ixWhole c w k (wBits v) t) (si k (+ 1) (wBits w))) (ixAt c w k (wBits v) t) (si k (ixSc t) (wBits w)) ≡ HM.Just p) (widthOf-sound ht) hp)

    -- A load at a fixed address jj steps of sc past kb: element jj of the
    -- object at kb.
    cstAtL : ∀ w u x p n kb sc jj jn nm o s → n < 2 ^ bits u → IM.eval (Const u (+ n)) ≡ just x →
             si kb sc (wBits w) ≡ HM.Just (MkIx nm o s) → jj ≡ + jn → kb ℤ.+ jj ℤ.* sc ≡ + n →
             Ok (bits u) jn (constP (+ suc j) u jj) → cstAt c w u kb sc jj (MkIx nm o s) ≡ HM.Just p → G w x p
    cstAtL w u x p n kb sc jj jn nm o s lt he eix ejn E ocj hp =
      let (oi , ni) = exAt u jn (constP (+ suc j) u jj) ocj
          ea = cong just (mod2-id (bits u) lt)
          ad = trans (cong (λ K → mod2 (bits u) (K ℤ.+ sc ℤ.* + jn)) (ixs kb sc (wBits w) nm o s eix))
                 (trans (cong (λ Z → mod2 (bits u) (kb ℤ.+ Z)) (ℤP.*-comm sc (+ jn)))
                   (trans (cong (mod2 (bits u)) (subst (λ J → kb ℤ.+ J ℤ.* sc ≡ + n) ejn E)) (mod2-id (bits u) lt)))
      in subst (G w x) (hjust hp)
           (kIx w u kb sc nm (exactP (+ suc j) (wBits u) (constP (+ suc j) u jj)) o s x jn oi (trans ad (just-inj (trans (sym ea) he))))

    cstIxL : ∀ w u x p n kb sc → n < 2 ^ bits u → IM.eval (Const u (+ n)) ≡ just x →
             jOk (wBits u) sc kb (+ n) ≡ true → ∀ ix → si kb sc (wBits w) ≡ HM.Just ix →
             cstAt c w u kb sc (divI (subI (+ n) kb) sc) ix ≡ HM.Just p → G w x p
    cstIxL w u x p n kb sc lt he jc (MkIx nm o s) eix hp =
      let J = divI (subI (+ n) kb) sc
          (jr , je) = hAnd (leI (+ 0) J HP.&& ltI J (pow2 (wBits u))) (eqI (addI kb (mulI J sc)) (+ n)) jc
          (j0 , jl) = hAnd (leI (+ 0) J) (ltI J (pow2 (wBits u))) jr
          (jn , ejn , ltj , ocj) = jConst (Const u (+ n)) u J (tConst lt) j0 jl
      in cstAtL w u x p n kb sc J jn nm o s lt he eix ejn (eqIT (addI kb (mulI J sc)) (+ n) je) ocj hp

    cstBL : ∀ w u x p n → n < 2 ^ bits u → IM.eval (Const u (+ n)) ≡ just x → ∀ (bh : IxB) → cstB c w u (+ n) bh ≡ HM.Just p → G w x p
    cstBL w u x p n lt he (MkIxB kb sc) hp =
      let (jc , hp1) = hifM (jOk (wBits u) sc kb (+ n)) _ p hp
          (ix , eix , hp2) = hbind (si kb sc (wBits w)) _ hp1
      in cstIxL w u x p n kb sc lt he jc ix eix hp2

    memIxOk : ∀ w a u x p → a ∶ u → IxIH a u → IM.eval a ≡ just x → memIx c w a ≡ HM.Just p → G w x p
    memIxOk w a u x p (tBin {Add} {t} {b} ht hb) sih he hp =
      ixCnt w t b u x p ht hb (proj₁ sih) (proj₂ sih) he (cntOf b) refl (ifYes (HP.not (eqI (wBits w) (+ 1))) hp)
    memIxOk w a u x p (tBin {Sub} ht hb) sih he ()
    memIxOk w a u x p (tBin {Mul} ht hb) sih he ()
    memIxOk w a u x p (tBin {And} ht hb) sih he ()
    memIxOk w a u x p (tBin {Or} ht hb) sih he ()
    memIxOk w a u x p (tBin {Xor} ht hb) sih he ()
    memIxOk w a u x p (tBin {UDiv} ht hb) sih he ()
    memIxOk w a u x p (tBin {UMod} ht hb) sih he ()
    memIxOk w a u x p (tBin {SDiv} ht hb) sih he ()
    memIxOk w a u x p (tBin {SMod} ht hb) sih he ()
    memIxOk w a u x p (tBin {UMulHi} ht hb) sih he ()
    memIxOk w a u x p (tBin {SMulHi} ht hb) sih he ()
    memIxOk w a u x p (tBin {(Fp _)} ht hb) sih he ()
    memIxOk w a u x p (tConst {n = n} lt) sih he hp =
      let (bh , _ , hp1) = hbind (ixb (+ n) (wBits w)) _ hp in cstBL w u x p n lt he bh hp1
    memIxOk w a u x p (tReg) sih he ()
    memIxOk w a u x p (tMem h) sih he ()
    memIxOk w a u x p (tShift ha hc) sih he ()
    memIxOk w a u x p (tRel ha hb) sih he ()
    memIxOk w a u x p (tLogic ha hb) sih he ()
    memIxOk w a u x p (tNot ha) sih he ()
    memIxOk w a u x p (tUn ha) sih he ()
    memIxOk w a u x p (tZExt lt ha) sih he ()
    memIxOk w a u x p (tSExt lt ha) sih he ()
    memIxOk w a u x p (tTrunc lt ha) sih he ()
    memIxOk w a u x p (tSel hc ha hb) sih he ()
    memIxOk w a u x p (tUnk) sih he ()

    memIxNo : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval a ≡ just x → ∀ mq → memIx c w a ≡ mq →
              HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just mq ≡ HM.Just p → G w x p
    memIxNo w a u x p ha iha ixa he HM.Nothing  eq hp = memOld w a u x p ha iha he hp
    memIxNo w a u x p ha iha ixa he (HM.Just q) eq hp = subst (G w x) (hjust hp) (memIxOk w a u x q ha ixa he eq)

    memNo : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval a ≡ just x → ∀ mq → atM c w a ≡ mq →
            HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just mq ≡ HM.Just p → G w x p
    memNo w a u x p ha iha ixa he HM.Nothing  eq hp = memIxNo w a u x p ha iha ixa he (memIx c w a) refl hp
    memNo w a u x p ha iha ixa he (HM.Just q) eq hp = subst (G w x) (hjust hp) (atOk w a u x q ha he eq)

    memJ : ∀ w a u x p n → a ∶ u → IHF a u → IxIH a u → IM.eval a ≡ just x → IM.eval a ≡ just n → ∀ mn → sy (+ n) (wBits w) ≡ mn →
           HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) mn ≡ HM.Just p → G w x p
    memJ w a u x p n ha iha ixa he ea HM.Nothing    e hp = memNo w a u x p ha iha ixa he (atM c w a) refl hp
    memJ w a u x p n ha iha ixa he ea (HM.Just nm) e hp =
      kGlob w nm x p (trans (syms n (wBits w) nm e) (just-inj (trans (sym ea) he))) hp

    memK : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval a ≡ just x → ∀ mk → cntOf a ≡ mk →
           HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w)
                    (mk HP.>>= λ k → sy k (wBits w)) ≡ HM.Just p → G w x p
    memK w a u x p ha iha ixa he HM.Nothing  ek hp = memNo w a u x p ha iha ixa he (atM c w a) refl hp
    memK w a u x p ha iha ixa he (HM.Just k) ek hp =
      let (n , kn , ea) = cntConst k ha ek
      in memJ w a u x p n ha iha ixa he ea (sy (+ n) (wBits w)) refl
              (subst (λ z → HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) (sy z (wBits w)) ≡ HM.Just p) kn hp)

    caseMem : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u →
              IM.eval a ≡ just x → prMem c w a ≡ HM.Just p → G w x p
    caseMem w a u x p ha iha ixa he hp = memK w a u x p ha iha ixa he (cntOf a) refl hp

  -- The loads' values: each leaf's, through `mem` (C's load is the machine's).
  ValG : W → ℕ → P → Set
  ValG w va p = ∀ x → mod2 (bits w) (IM.load (bits w) va) ≡ x → Ok (bits w) x p

  vLoad : ∀ w u va pa p → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → ValG w va p
  vLoad w u va pa p xa hp x ex = memAt w u va pa p x xa (trans (mem (bits w) va) ex) hp

  vGlob : ∀ w nm va p → addr ρ nm ≡ va → globM c nm w ≡ HM.Just p → ValG w va p
  vGlob w nm va p A hp x ex = globAt w nm x p (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) A) (trans (mem (bits w) va) ex)) hp

  vAt : ∀ w r o s va → va ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o) → ValG w va (atP c r o s w)
  vAt w r o s va A x ex = atPOk w r o s x (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) (sym A)) (trans (mem (bits w) va) ex))

  vIx : ∀ w u k sc nm i o s va xv → Ok (bits u) xv i → mod2 (bits u) ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* + xv) ≡ va →
        ValG w va (ixP c w k (wBits u) sc nm i o s)
  vIx w u k sc nm i o s va xv oi ad x ex =
    ixPOk2 w u k sc nm i o s x xv oi (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad) (trans (mem (bits w) va) ex))

  vPix : ∀ w r sc i va xv → Ok (bits (regW r)) xv i → mod2 (bits (regW r)) (+ var ρ (regName r) ℤ.+ sc ℤ.* + xv) ≡ va →
         ValG w va (pixP c r w sc i)
  vPix w r sc i va xv oi ad x ex =
    pixPOk2 w r sc i x xv oi (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad) (trans (mem (bits w) va) ex))

  module MV = MemG ValG vLoad vGlob vAt vIx vPix

  -- A load's value (Top's case of it).
  caseMem : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u →
            IM.eval (MemE w a) ≡ just x → prMem c w a ≡ HM.Just p → Ok (bits w) x p
  caseMem w a u x p ha iha ixa he hp =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval a) he
    in MV.caseMem w a u va p ha iha ixa ea hp x ex
