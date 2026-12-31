-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right, assembled (plan 0.16, section 4, C6b):
-- where the C variables hold the registers' values and int has 2 to 32
-- bits, what prD prints of a typed expression the IR evaluates to x, where
-- its low n bits are wanted, means x modulo 2^n (Anamorph.C.PrintE.Sound's
-- Ok); prE, all of its bits, means x. One lemma per form, then the
-- induction on the typing.
module Anamorph.C.PrintE.Sound.Top where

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

module Top (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool) (sy : ℤ → ℤ → HM.Maybe HP.String) (isPtr : HP.String → Bool)
           (sa : HP.String → ℤ → ℤ → HM.Maybe AtS) (sas : HP.String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : HP.String → HP.String → Bool) (elm : HP.String → HM.Maybe ℤ) (pty : HP.String → HP.String)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (regs : ∀ r → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r)))
           (mem : ∀ w2 x → mod2 w2 (+ load ρ w2 x) ≡ mod2 w2 (IMeaning.load M w2 x))
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → addr ρ nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + addr ρ nm ℤ.+ o ≡ k)
           (fl : Expr → HM.Maybe Flt)
           (flts : ∀ e s b x → fl e ≡ HM.Just (MkFlt s b) → IMeaning.eval M e ≡ just x → var ρ s ≡ x)
           (ixb : ℤ → ℤ → HM.Maybe IxB) where
  open TopB M j ρ sg sy isPtr sa sas si sis same elm pty j6 j31 regs mem syms ixs fl flts ixb
  open CMeaning j ρ
  open ST j ρ pT32 pT64 using (arithSt; castSt; constSt; divPSt; shrKSt; sarSt; negPSt; invPSt)
  open OpsM j ρ pT32 pT64 using (arithAdd-ok; addP-ok; subP-ok; mulP-ok; andP-ok; arithXor-ok; module OrO)
  open FM j ρ j6 pT32 pT64 using (module DivC; module ShrK; sarAs-ok; sextAs-ok; relSgn2-ok; exNumF; exX)
  open UM j ρ using (module NP)
  open HelpersM j ρ using (satW; hiW; shvQW)
  open NP pT32 pT64 using (negP-ok; invP-ok)

  -- What the printer prints has its type, shape and width (no run needed)

  divTyB : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., false)) → ∀ A B → CS.tyBin co A B ≡ common A B
  divTyB UDiv co refl A B = refl
  divTyB UMod co refl A B = refl
  divTyB Add    co () A B
  divTyB Sub    co () A B
  divTyB Mul    co () A B
  divTyB And    co () A B
  divTyB Or     co () A B
  divTyB Xor    co () A B
  divTyB SDiv   co () A B
  divTyB SMod   co () A B
  divTyB UMulHi co () A B
  divTyB SMulHi co () A B
  divTyB (Fp _) co () A B

  divSt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., false)) → ∀ w pa pb → Static pa → Static pb → Static (divP co (+ suc j) (wBits w) pa pb)
  divSt o co e w pa pb sa sb =
    subst (λ d → Static (divP co (+ suc j) d pa pb)) (sym (proj₁ (proj₂ (wS w)))) (divPSt co (divTyB o co e) (proj₁ (wS w)) pa pb sa sb)

  sdivStM : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ m (ea eb : CE) →
            Static (MkP (EBin co (ECast (Ty true (+ suc m)) ea) (ECast (Ty true (+ suc m)) eb))
                        (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sdivStM co tb m ea eb =
    st (trans (tb _ _) (trans (commonSame (prom (suc j) (Ty true (+ suc m))) (subst Shape (promote-eq j true (suc m)) (promote-sh j true m)))
              (sym (promote-eq j true (suc m)))))
       (promote-sh j true m)
       (suc (proj₁ (proj₂ (promote-sh j true m))) , cong tbits (proj₂ (proj₂ (promote-sh j true m))))

  sdSt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., true)) → ∀ w pa pb p → binP (+ suc j) (co HT., (true HT., true)) (wBits w) pa pb ≡ HM.Just p → Static p
  sdSt SDiv co refl W1  pa pb p ()
  sdSt SDiv co refl W8  pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 7 (pe pa) (pe pb))
  sdSt SDiv co refl W16 pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 15 (pe pa) (pe pb))
  sdSt SDiv co refl W32 pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 31 (pe pa) (pe pb))
  sdSt SDiv co refl W64 pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 63 (pe pa) (pe pb))
  sdSt Add co () w pa pb p hp
  sdSt Sub co () w pa pb p hp
  sdSt Mul co () w pa pb p hp
  sdSt And co () w pa pb p hp
  sdSt Or co () w pa pb p hp
  sdSt Xor co () w pa pb p hp
  sdSt UDiv co () w pa pb p hp
  sdSt UMod co () w pa pb p hp
  sdSt SMod co refl W1  pa pb p ()
  sdSt SMod co refl W8  pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 7 (pe pa) (pe pb))
  sdSt SMod co refl W16 pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 15 (pe pa) (pe pb))
  sdSt SMod co refl W32 pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 31 (pe pa) (pe pb))
  sdSt SMod co refl W64 pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 63 (pe pa) (pe pb))
  sdSt UMulHi co () w pa pb p hp
  sdSt SMulHi co () w pa pb p hp
  sdSt (Fp _) co () w pa pb p hp

  -- (a truth: int)
  intSt : ∀ (e : CE) → CS.tyOf e ≡ INT → Static (truthP (+ suc j) e)
  intSt e ty = st ty (true , j , refl) (1 , refl)

  cmpTy : ∀ o cop sg → relC o ≡ HM.Just (cop HT., sg) → ∀ A B → CS.tyBin cop A B ≡ INT
  cmpTy Eq  cop sg refl A B = refl
  cmpTy Ne  cop sg refl A B = refl
  cmpTy Lt  cop sg refl A B = refl
  cmpTy Gt  cop sg refl A B = refl
  cmpTy Le  cop sg refl A B = refl
  cmpTy Ge  cop sg refl A B = refl
  cmpTy ULt cop sg refl A B = refl
  cmpTy UGt cop sg refl A B = refl
  cmpTy ULe cop sg refl A B = refl
  cmpTy UGe cop sg refl A B = refl
  cmpTy (FpIs _) cop sg () A B

  relSt : ∀ o os → relC o ≡ HM.Just os → ∀ w pa pb p → RelTail os w pa pb ≡ HM.Just p → Static p
  relSt o (cop HT., false) e w   pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop false e _ _))
  relSt o (cop HT., true)  e W1  pa pb p ()
  relSt o (cop HT., true)  e W8  pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))
  relSt o (cop HT., true)  e W16 pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))
  relSt o (cop HT., true)  e W32 pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))
  relSt o (cop HT., true)  e W64 pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))

  -- (a shift: the left operand's type)
  shStM : ∀ co m (ea eb : CE) k → (∀ A B → CS.tyBin co A B ≡ A) → prom (suc j) (TS m) ≡ TS m → k ≤ suc m →
          Static (MkP (EBin co (ECast (TS m) ea) eb) (TS m) false (+ k))
  shStM co m ea eb k tb pT le = st (trans (tb _ _) pT) (false , m , refl) (k , refl)

  -- (x << k, x converted unless of the type already)
  shlStT : ∀ m pa (eb : CE) k → prom (suc j) (TS m) ≡ TS m → k ≤ suc m → Static pa → ∀ t → sameTy (pt pa) (TS m) ≡ t →
           Static (HP.if t then MkP (EBin CShl (pe pa) eb) (TS m) false (+ k) else MkP (EBin CShl (ECast (TS m) (pe pa)) eb) (TS m) false (+ k))
  shlStT m pa eb k pT le sa false e = shStM CShl m (pe pa) eb k (λ A B → refl) pT le
  shlStT m pa eb k pT le sa true  e =
    st (trans (Static.stTy sa) (sameEq (pt pa) (TS m) (Static.stSh sa) (false , m , refl) e)) (false , m , refl) (k , refl)

  -- (an exact value of a width)
  exSt : ∀ v pa → Static pa → Static (exactP (+ suc j) (wBits v) pa)
  exSt W1  pa sa = exactSt 0 pa sa
  exSt W8  pa sa = exactSt 7 pa sa
  exSt W16 pa sa = exactSt 15 pa sa
  exSt W32 pa sa = exactSt 31 pa sa
  exSt W64 pa sa = exactSt 63 pa sa

  shiftSt : ∀ o w k pa p → Static pa → shiftP (+ suc j) o (wBits w) k pa ≡ HM.Just p → Static p
  shiftSt Shl W1  k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W1)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W8  k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W8)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W16 k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W16)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W32 k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W32)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W64 k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W64)) _ p hp)) (shlStT 63 pa (ELit k (Ty true (+ suc j))) 64 pT64 (≤ᵇ⇒≤ 64 64 tt) sa _ refl)
  shiftSt Shr w (+ K) pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits w)) _ p hp)) (shrKSt K (exactP (+ suc j) (wBits w) pa) (exSt w pa sa))
  shiftSt Shr W1  -[1+ K ] pa p sa ()
  shiftSt Shr W8  -[1+ K ] pa p sa ()
  shiftSt Shr W16 -[1+ K ] pa p sa ()
  shiftSt Shr W32 -[1+ K ] pa p sa ()
  shiftSt Shr W64 -[1+ K ] pa p sa ()
  shiftSt Sar W1  k pa p sa ()
  shiftSt Sar W8  (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W8) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W8))) _ p hp)) (sarSt 7 K pa sa)
  shiftSt Sar W16 (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W16) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W16))) _ p hp)) (sarSt 15 K pa sa)
  shiftSt Sar W32 (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W32) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W32))) _ p hp)) (sarSt 31 K pa sa)
  shiftSt Sar W64 (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W64) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W64))) _ p hp)) (sarSt 63 K pa sa)
  shiftSt Sar W8  -[1+ K ] pa p sa ()
  shiftSt Sar W16 -[1+ K ] pa p sa ()
  shiftSt Sar W32 -[1+ K ] pa p sa ()
  shiftSt Sar W64 -[1+ K ] pa p sa ()


  sarStB : ∀ m (e B : CE) →
           Static (MkP (EBin CShr (ECast (Ty true (+ suc m)) e) B)
                       (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sarStB m e B = st (sym (promote-eq j true (suc m))) (promote-sh j true m)
                    (suc (proj₁ (proj₂ (promote-sh j true m))) , cong tbits (proj₂ (proj₂ (promote-sh j true m))))

  varSt : ∀ o w B pa p → shiftB (+ suc j) o (wBits w) B pa ≡ HM.Just p → Static p
  varSt Shl W1 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W8 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W16 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W32 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W64 B pa p hp = subst Static (hjust hp) (shStM CShl 63 (pe pa) B 64 (λ A B2 → refl) pT64 (≤ᵇ⇒≤ 64 64 tt))
  varSt Shr W1 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W1) pa)) B 1 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 1 32 tt))
  varSt Shr W8 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W8) pa)) B 8 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 8 32 tt))
  varSt Shr W16 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W16) pa)) B 16 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 16 32 tt))
  varSt Shr W32 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W32) pa)) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shr W64 B pa p hp = subst Static (hjust hp) (shStM CShr 63 (pe (exactP (+ suc j) (wBits W64) pa)) B 64 (λ A B2 → refl) pT64 (≤ᵇ⇒≤ 64 64 tt))
  varSt Sar W1  B pa p ()
  varSt Sar W8 B pa p hp = subst Static (hjust hp) (sarStB 7 (pe pa) B)
  varSt Sar W16 B pa p hp = subst Static (hjust hp) (sarStB 15 (pe pa) B)
  varSt Sar W32 B pa p hp = subst Static (hjust hp) (sarStB 31 (pe pa) B)
  varSt Sar W64 B pa p hp = subst Static (hjust hp) (sarStB 63 (pe pa) B)

  asSt : ∀ m pa → Static pa → ∀ cc → (leI (PE.swP pa) (+ suc m) HP.&& PE.sameTy (pt pa) (promote (+ suc j) (Ty true (+ suc m)))) ≡ cc →
         Static (HP.if cc then pa else MkP (ECast (Ty true (+ suc m)) (pe pa)) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m))
  asSt m pa sp true  e = sp
  asSt m pa sp false e = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)

  sextSt : ∀ v pa p → Static pa → SExtTail v pa ≡ HM.Just p → Static p
  sextSt W1  pa p sp ()
  sextSt W8  pa p sp hp = subst Static (hjust hp) (asSt 7 pa sp _ refl)
  sextSt W16 pa p sp hp = subst Static (hjust hp) (asSt 15 pa sp _ refl)
  sextSt W32 pa p sp hp = subst Static (hjust hp) (asSt 31 pa sp _ refl)
  sextSt W64 pa p sp hp = subst Static (hjust hp) (asSt 63 pa sp _ refl)

  memSt : ∀ w u pa p → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → Static p
  memSt W1  u pa p ()
  memSt W8  u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 8)) (promote-sh j false 7) (8 , refl))
  memSt W16 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 16)) (promote-sh j false 15) (16 , refl))
  memSt W32 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 32)) (promote-sh j false 31) (32 , refl))
  memSt W64 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 64)) (promote-sh j false 63) (64 , refl))

  selSt : ∀ (ec : CE) m pa pb → Static (exactP (+ suc j) (+ suc m) pa) → Static (exactP (+ suc j) (+ suc m) pb) →
          Static (MkP (ESel ec (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb)))
                      (commonTy (pt (exactP (+ suc j) (+ suc m) pa)) (pt (exactP (+ suc j) (+ suc m) pb))) false (+ suc m))
  selSt ec m pa pb sa sb =
    st (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))))
       (subst Shape (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       (suc m , refl)

  selSt2 : ∀ (ec : CE) qa qb (W : ℤ) → Static qa → Static qb → Σ ℕ (λ k → W ≡ + k) →
           Static (MkP (ESel ec (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false W)
  selSt2 ec qa qb W sa sb pw2 =
    st (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))))
       (subst Shape (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       pw2

  selStT : ∀ (ec : CE) m pa pb → Static pa → Static pb → ∀ t →
           Static (HP.if t then MkP (ESel ec (pe pa) (pe pb)) (commonTy (pt pa) (pt pb)) false (maxI (pw pa) (pw pb))
                   else MkP (ESel ec (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb)))
                            (commonTy (pt (exactP (+ suc j) (+ suc m) pa)) (pt (exactP (+ suc j) (+ suc m) pb))) false (+ suc m))
  selStT ec m pa pb sa sb true  = selSt2 ec pa pb (maxI (pw pa) (pw pb)) sa sb (mposP (pw pa) (pw pb) (Static.stPos sa) (Static.stPos sb))
  selStT ec m pa pb sa sb false = selSt ec m pa pb (exactSt m pa sa) (exactSt m pb sb)

  exactStD : ∀ d → Pos d → ∀ pa → Static pa → Static (exactP (+ suc j) d pa)
  exactStD .(+ suc m) (m , refl) pa sa = exactSt m pa sa

  RecSt : Expr → Set
  RecSt a = ∀ d → Pos d → ∀ p → prD c d a ≡ HM.Just p → Static p

  -- x of (x & m1) & m2, for the folded mask
  AndRS : Expr → Set
  AndRS (Bin o x b) = RecSt x
  AndRS (Const w k) = ⊤
  AndRS (RegE r) = ⊤
  AndRS (MemE w a) = ⊤
  AndRS (Shift o a b) = ⊤
  AndRS (Rel o a b) = ⊤
  AndRS (Logic o a b) = ⊤
  AndRS (Not a) = ⊤
  AndRS (Un o a) = ⊤
  AndRS (ZExt w a) = ⊤
  AndRS (SExt w a) = ⊤
  AndRS (Trunc w a) = ⊤
  AndRS (Sel x a b) = ⊤
  AndRS (Unk w s) = ⊤

  andKSt : ∀ d → Pos d → ∀ x k w q → RecSt x → andFold c d x k w ≡ HM.Just q → Static q
  andKSt d pd x k w q rx hq =
    let (px , epx , q2) = hbind (prD c (dLeft And d (Const w k)) x) (λ px → HM.Just (arithP (+ suc j) CAnd d px (constP (+ suc j) w k))) hq
    in subst Static (hjust q2) (arithSt And CAnd refl d px (constP (+ suc j) w k) (rx _ (dLeftPos And d pd (Const w k)) px epx) (constSt w k))

  andNSt : ∀ d → Pos d → ∀ x → RecSt x → ∀ m2 w q mk → HP.maybe HM.Nothing (λ m1 → andFold c d x (andI m1 m2) w) mk ≡ HM.Just q → Static q
  andNSt d pd x rx m2 w q HM.Nothing ()
  andNSt d pd x rx m2 w q (HM.Just m1) hq = andKSt d pd x (andI m1 m2) w q rx hq

  andNestSt : ∀ d → Pos d → ∀ {a u} → a ∶ u → AndRS a → ∀ m2 w q → andNest c d a m2 w ≡ HM.Just q → Static q
  andNestSt d pd (tBin {And} {x} {b2} hx hb2) rx m2 w q hq = andNSt d pd x rx m2 w q (cntOf b2) hq
  andNestSt d pd (tBin {Add} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Sub} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Mul} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Or} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Xor} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {UDiv} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {UMod} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {SDiv} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {SMod} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {UMulHi} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {SMulHi} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {(Fp _)} hx hb2) rx m2 w q ()
  andNestSt d pd (tConst lt) rx m2 w q ()
  andNestSt d pd (tReg) rx m2 w q ()
  andNestSt d pd (tMem h) rx m2 w q ()
  andNestSt d pd (tShift ha hc) rx m2 w q ()
  andNestSt d pd (tRel ha hb) rx m2 w q ()
  andNestSt d pd (tLogic ha hb) rx m2 w q ()
  andNestSt d pd (tNot ha) rx m2 w q ()
  andNestSt d pd (tUn ha) rx m2 w q ()
  andNestSt d pd (tZExt lt ha) rx m2 w q ()
  andNestSt d pd (tSExt lt ha) rx m2 w q ()
  andNestSt d pd (tTrunc lt ha) rx m2 w q ()
  andNestSt d pd (tSel hc ha hb) rx m2 w q ()
  andNestSt d pd (tUnk) rx m2 w q ()

  andInSK : ∀ d → Pos d → ∀ {a u} b → a ∶ u → AndRS a → ∀ q mk → HP.maybe HM.Nothing (λ m2 → andNest c d a m2 (widthOf b)) mk ≡ HM.Just q → Static q
  andInSK d pd b ha ra q HM.Nothing ()
  andInSK d pd b ha ra q (HM.Just m2) hq = andNestSt d pd ha ra m2 (widthOf b) q hq

  hiUStM : ∀ m pa pb → Static pa → Static pb → Static (hiU (+ suc j) (+ suc m) pa pb)
  hiUStM m pa pb sa sb =
    let A = exactP (+ suc j) (+ suc m) pa
        B = exactP (+ suc j) (+ suc m) pb
        M = mulP (+ 64) (castWP (+ 64) A) B
    in shrKSt (suc m) (exactP (+ suc j) (+ 64) M)
         (exactSt 63 M (arithSt Mul CMul refl (+ 64) (castWP (+ 64) A) B (castSt 63 pT64 A (exactSt m pa sa)) (exactSt m pb sb)))

  hiUSt : ∀ m pa pb → Static pa → Static pb → ∀ n → + suc m ≡ n → Static (hiU (+ suc j) n pa pb)
  hiUSt m pa pb sa sb n en = subst (λ N → Static (hiU (+ suc j) N pa pb)) en (hiUStM m pa pb sa sb)

  hiPSB : ∀ n pa pb b → leI n (+ 32) ≡ b →
          (b ≡ true → Static (hiU (+ suc j) n pa pb)) → (b ≡ false → Static (hiH (+ suc j) false n pa pb)) → Static (hiP (+ suc j) false n pa pb)
  hiPSB n pa pb true  e ku kh = subst (λ b → Static (HP.if b then hiU (+ suc j) n pa pb else hiH (+ suc j) false n pa pb)) (sym e) (ku refl)
  hiPSB n pa pb false e ku kh = subst (λ b → Static (HP.if b then hiU (+ suc j) n pa pb else hiH (+ suc j) false n pa pb)) (sym e) (kh refl)

  hiHSt : ∀ s w pa pb → Static (hiH (+ suc j) s (wBits w) pa pb)
  hiHSt s w pa pb = st refl (false , 63 , refl) (suc (proj₁ (wPosS w)) , proj₂ (wPosS w))

  hiPSt : ∀ s w pa pb → Static pa → Static pb → Static (hiP (+ suc j) s (wBits w) pa pb)
  hiPSt true  w   pa pb sa sb = hiHSt true w pa pb
  hiPSt false W64 pa pb sa sb = hiPSB (wBits W64) pa pb false refl (λ ()) (λ _ → hiHSt false W64 pa pb)
  hiPSt false W1 pa pb sa sb = hiPSB (wBits W1) pa pb true refl (λ _ → hiUSt 0 pa pb sa sb (wBits W1) refl) (λ ())
  hiPSt false W8 pa pb sa sb = hiPSB (wBits W8) pa pb true refl (λ _ → hiUSt 7 pa pb sa sb (wBits W8) refl) (λ ())
  hiPSt false W16 pa pb sa sb = hiPSB (wBits W16) pa pb true refl (λ _ → hiUSt 15 pa pb sa sb (wBits W16) refl) (λ ())
  hiPSt false W32 pa pb sa sb = hiPSB (wBits W32) pa pb true refl (λ _ → hiUSt 31 pa pb sa sb (wBits W32) refl) (λ ())

  -- (the width and ib variables: hiP is never unfolded)
  hiStAt : ∀ s w n ib pa pb q → wBits w ≡ n → + suc j ≡ ib → hiP ib s n pa pb ≡ q → Static pa → Static pb → Static q
  hiStAt s w n ib pa pb q en ei eq sa sb =
    subst Static eq (subst (λ I → Static (hiP I s n pa pb)) ei (subst (λ N → Static (hiP (+ suc j) s N pa pb)) en (hiPSt s w pa pb sa sb)))

  ibE : + suc j ≡ pib c
  ibE = refl

  nE : ∀ a → wBits (widthOf a) ≡ wB a
  nE a = refl

  hiStG : ∀ s a b q n ib → wBits (widthOf a) ≡ n → + suc j ≡ ib → RecSt a → RecSt b →
          (prD c (wB a) a HP.>>= λ pa → prD c (wB a) b HP.>>= λ pb → HM.Just (hiP ib s n pa pb)) ≡ HM.Just q → Static q
  hiStG s a b q n ib en ei ra rb hq =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ hq
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in hiStAt s (widthOf a) n ib pa pb q en ei (hjust q3) (ra (wB a) (wPosS (widthOf a)) pa epa) (rb (wB a) (wPosS (widthOf a)) pb epb)

  hiSt : ∀ s a b q → RecSt a → RecSt b → (prD c (wB a) a HP.>>= λ pa → prD c (wB a) b HP.>>= λ pb → HM.Just (hiP (pib c) s (wB a) pa pb)) ≡ HM.Just q → Static q
  hiSt s a b q ra rb hq = hiStG s a b q (wB a) (pib c) (nE a) ibE ra rb hq

  andInSt : ∀ d → Pos d → ∀ o {a u} b → a ∶ u → AndRS a → RecSt a → RecSt b → ∀ q → andIn c d o a b ≡ HM.Just q → Static q
  andInSt d pd And b ha ra rx ry q hq = andInSK d pd b ha ra q (cntOf b) hq
  andInSt d pd Add b ha ra rx ry q ()
  andInSt d pd Sub b ha ra rx ry q ()
  andInSt d pd Mul b ha ra rx ry q ()
  andInSt d pd Or b ha ra rx ry q ()
  andInSt d pd Xor b ha ra rx ry q ()
  andInSt d pd UDiv b ha ra rx ry q ()
  andInSt d pd UMod b ha ra rx ry q ()
  andInSt d pd SDiv b ha ra rx ry q ()
  andInSt d pd SMod b ha ra rx ry q ()
  andInSt d pd UMulHi {a} b ha ra rx ry q hq = hiSt false a b q rx ry hq
  andInSt d pd SMulHi {a} b ha ra rx ry q hq = hiSt true a b q rx ry hq
  andInSt d pd (Fp _) b ha ra rx ry q ()

  binS : ∀ o cb → binC o ≡ HM.Just cb → ∀ a b m p → RecSt a → RecSt b → BinBody o a b (+ suc m) cb ≡ HM.Just p → Static p
  binS o (co HT., (true HT., false)) ec a b m p ra rb q1 =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in subst Static (hjust q3) (divSt o co ec (widthOf a) pa pb (ra _ (wPosS (widthOf a)) pa epa) (rb _ (wPosS (widthOf a)) pb epb))
  binS o (co HT., (true HT., true)) ec a b m p ra rb q1 =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in sdSt o co ec (widthOf a) pa pb p q3
  binS o (co HT., (false HT., true)) ec a b m p ra rb q1 = ftAbs o co ec
  binS o (co HT., (false HT., false)) ec a b m p ra rb q1 =
    let pD = minPos (+ suc m) (wB a) (m , refl) (wPosS (widthOf a))
        (pa , epa , q2) = hbind (prD c (dLeft o (minI (+ suc m) (wB a)) b) a) _ q1
        (pb , epb , q3) = hbind (prD c (minI (+ suc m) (wB a)) b) _ q2
    in subst Static (hjust q3)
             (arithSt o co ec (minI (+ suc m) (wB a)) pa pb (ra _ (dLeftPos o _ pD b) pa epa) (rb _ pD pb epb))

  binSM : ∀ o a b m p {u} → a ∶ u → RecSt a → RecSt b → AndRS a → ∀ mq → andIn c (minI (+ suc m) (wB a)) o a b ≡ mq →
          HP.maybe (binC o HP.>>= BinBody o a b (+ suc m)) HM.Just mq ≡ HM.Just p → Static p
  binSM o a b m p ha ra rb aa HM.Nothing eq hp =
    let (cb , ec , q1) = hbind (binC o) _ hp
    in binS o cb ec a b m p ra rb q1
  binSM o a b m p ha ra rb aa (HM.Just q) eq hp =
    subst Static (hjust hp) (andInSt _ (minPos (+ suc m) (wB a) (m , refl) (wPosS (widthOf a))) o b ha aa ra rb q eq)

  shvW-St : ∀ o v u pa pc → Static pa → Static (shvQ (+ suc j) o (wBits v) (wBits u) pa pc)
  shvW-St Shl v u pa pc sa = st refl (false , 63 , refl) (suc (proj₁ (wPosS v)) , proj₂ (wPosS v))
  shvW-St Shr v u pa pc sa = st refl (false , 63 , refl) (suc (proj₁ (wPosS v)) , proj₂ (wPosS v))
  shvW-St Sar W1 u pa pc sa = exSt W1 pa sa
  shvW-St Sar W8 u pa pc sa = st refl (false , 63 , refl) (8 , refl)
  shvW-St Sar W16 u pa pc sa = st refl (false , 63 , refl) (16 , refl)
  shvW-St Sar W32 u pa pc sa = st refl (false , 63 , refl) (32 , refl)
  shvW-St Sar W64 u pa pc sa = st refl (false , 63 , refl) (64 , refl)

  shvSt : ∀ o a e pa pc → Static pa → Static (shvQ (+ suc j) o (wB a) (wB e) pa pc)
  shvSt o a e pa pc sa = shvW-St o (widthOf a) (widthOf e) pa pc sa

  shVSt : ∀ o a e k pa pc p → Static pa → ∀ r → shiftVP (+ suc j) o (wB a) (wB e) k pc pa ≡ r →
          HP.maybe (HM.Just (shvQ (+ suc j) o (wB a) (wB e) pa pc)) HM.Just r ≡ HM.Just p → Static p
  shVSt o a e k pa pc p sa (HM.Just p2) er q =
    let (b , xp) = hifM (leI (+ 0) k HP.&& ltI k (wB a)) _ p (trans er q)
    in varSt o (widthOf a) (pe (exactP (+ suc j) (wB e) pc)) pa p xp
  shVSt o a e k pa pc p sa HM.Nothing er q = subst Static (hjust q) (shvSt o a e pa pc sa)

  -- (a constant count at or past the width: the helper)
  shKR : ∀ o a e k pa p → Static pa → ∀ r → shiftP (+ suc j) o (wB a) k pa ≡ r →
         HP.maybe (prD c (wB e) e HP.>>= λ pc → HM.Just (shvQ (+ suc j) o (wB a) (wB e) pa pc)) HM.Just r ≡ HM.Just p → Static p
  shKR o a e k pa p sa (HM.Just p2) er q = shiftSt o (widthOf a) k pa p sa (trans er q)
  shKR o a e k pa p sa HM.Nothing er q =
    let (pc , epc , q2) = hbind (prD c (wB e) e) _ q
    in subst Static (hjust q2) (shvSt o a e pa pc sa)

  shK : ∀ o a e p mk mm → (∀ pa → prD c (wB a) a ≡ HM.Just pa → Static pa) →
        shiftE (+ suc j) o (wB a) (wB e) mk mm (prD c (wB a) a) (prD c (wB e) e) ≡ HM.Just p → Static p
  shK o a e p (HM.Just k) mm sa hp =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ hp
    in shKR o a e k pa p (sa pa epa) (shiftP (+ suc j) o (wB a) k pa) refl q2
  shK o a e p HM.Nothing (HM.Just k) sa hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pc , epc , q2) = hbind (prD c (wB e) e) _ q1
    in shVSt o a e k pa pc p (sa pa epa) (shiftVP (+ suc j) o (wB a) (wB e) k pc pa) refl q2
  shK o a e p HM.Nothing HM.Nothing sa hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pc , epc , q2) = hbind (prD c (wB e) e) _ q1
    in subst Static (hjust q2) (shvSt o a e pa pc (sa pa epa))

  zSt : ∀ a m p → RecSt a → ∀ bb →
        (HP.if bb then prD c (+ suc m) a else (prD c (wB a) a HP.>>= λ pa → HM.Just (exactP (+ suc j) (wB a) pa))) ≡ HM.Just p → Static p
  zSt a m p ra true  hp = ra _ (m , refl) p hp
  zSt a m p ra false hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in subst Static (hjust q1) (exactStD (wB a) (wPosS (widthOf a)) pa (ra _ (wPosS (widthOf a)) pa epa))

  sSt : ∀ a m p → RecSt a → ∀ bb →
        (HP.if bb then prD c (+ suc m) a
         else (prD c (wB a) a HP.>>= λ pa → HP.if eqI (wB a) (+ 1) then HM.Nothing else HM.Just (asSigned (+ suc j) (wB a) pa))) ≡ HM.Just p → Static p
  sSt a m p ra true  hp = ra _ (m , refl) p hp
  sSt a m p ra false hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in sextSt (widthOf a) pa p (ra (wB a) (wPosS (widthOf a)) pa epa) q1

  ifNo : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then HM.Nothing else X) ≡ HM.Just q → X ≡ HM.Just q
  ifNo true  ()
  ifNo false e = e

  aSt : ∀ b nm aw o s m → Static (HP.if b then MkP (EPAt nm aw o s (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                                 else MkP (EPAt nm aw o s (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  aSt true  nm aw o s m = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  aSt false nm aw o s m = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  atPSt : ∀ w r o s → Static (atP c r o s w)
  atPSt W1  r o s = aSt (sas (regName r) o (+ 1))  (regName r) (wBits (regW r)) o s 0
  atPSt W8  r o s = aSt (sas (regName r) o (+ 8))  (regName r) (wBits (regW r)) o s 7
  atPSt W16 r o s = aSt (sas (regName r) o (+ 16)) (regName r) (wBits (regW r)) o s 15
  atPSt W32 r o s = aSt (sas (regName r) o (+ 32)) (regName r) (wBits (regW r)) o s 31
  atPSt W64 r o s = aSt (sas (regName r) o (+ 64)) (regName r) (wBits (regW r)) o s 63

  atRSt : ∀ w r o q (b : Bool) (ms : HM.Maybe AtS) → (HP.if b then HP.maybe HM.Nothing (λ s → HM.Just (atP c r o s w)) ms else HM.Nothing) ≡ HM.Just q → Static q
  atRSt w r o q false ms ()
  atRSt w r o q true HM.Nothing ()
  atRSt w r o q true (HM.Just s) e = subst Static (hjust e) (atPSt w r o s)

  atMSt : ∀ w a q (mr : HM.Maybe Reg) → HP.maybe HM.Nothing (atR c w (ptrOff a)) mr ≡ HM.Just q → Static q
  atMSt w a q HM.Nothing ()
  atMSt w a q (HM.Just r) e = atRSt w r (ptrOff a) q (isPtr (regName r)) (sa (regName r) (ptrOff a) (wBits w)) e

  iSt : ∀ b nm aw i sc o s m → Static (HP.if b then MkP (EIx nm aw i sc o s (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                                       else MkP (EIx nm aw i sc o s (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  iSt true  nm aw i sc o s m = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  iSt false nm aw i sc o s m = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  ixPSt : ∀ w k aw sc nm i o s → Static (ixP c w k aw sc nm i o s)
  ixPSt W1 k aw sc nm i o s = iSt (sis k sc (+ 1)) nm aw (pe (ixIdx (+ suc j) aw i)) sc o s 0
  ixPSt W8 k aw sc nm i o s = iSt (sis k sc (+ 8)) nm aw (pe (ixIdx (+ suc j) aw i)) sc o s 7
  ixPSt W16 k aw sc nm i o s = iSt (sis k sc (+ 16)) nm aw (pe (ixIdx (+ suc j) aw i)) sc o s 15
  ixPSt W32 k aw sc nm i o s = iSt (sis k sc (+ 32)) nm aw (pe (ixIdx (+ suc j) aw i)) sc o s 31
  ixPSt W64 k aw sc nm i o s = iSt (sis k sc (+ 64)) nm aw (pe (ixIdx (+ suc j) aw i)) sc o s 63

  ifYesS : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then X else HM.Nothing) ≡ HM.Just q → X ≡ HM.Just q
  ifYesS true  e = e
  ifYesS false ()

  ixNmSt : ∀ w k aw t p (mi : HM.Maybe Ix) → HP.maybe HM.Nothing (ixAt c w k aw t) mi ≡ HM.Just p → Static p
  ixNmSt w k aw t p HM.Nothing ()
  ixNmSt w k aw t p (HM.Just (MkIx nm o s)) hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in subst Static (hjust hp2) (ixPSt w k aw (ixSc t) nm (exactP (+ suc j) aw q) o s)

  ixAtMSt : ∀ w k aw t m p (ix : Ix) → ixAtM c w k aw t m ix ≡ HM.Just p → Static p
  ixAtMSt w k aw t m p (MkIx nm o s) hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in subst Static (hjust hp2) (ixPSt w k aw (divI (ixSc t) m) nm (exactP (pib c) aw (mulIx (pib c) aw (widthOf t) m q)) o s)

  ixMulSt : ∀ w k aw t m p → ixMulC c w k aw t m ≡ HM.Just p → Static p
  ixMulSt w k aw t m p hp =
    let (_ , hp1) = hifM (HP.not (eqI aw (+ 1)) HP.&& eqI (ixSc t) (mulI (divI (ixSc t) m) m)) _ p hp
        (ix , _ , hp2) = hbind (si k (divI (ixSc t) m) (wBits w)) _ hp1
    in ixAtMSt w k aw t m p ix hp2

  ixMuls4 : ∀ w k aw t p m4 m8 (r : HM.Maybe P) → ixMulC c w k aw t m4 ≡ r → HP.maybe (ixMulC c w k aw t m8) HM.Just r ≡ HM.Just p → Static p
  ixMuls4 w k aw t p m4 m8 (HM.Just q) er hp = ixMulSt w k aw t m4 p (trans er hp)
  ixMuls4 w k aw t p m4 m8 HM.Nothing er hp = ixMulSt w k aw t m8 p hp

  ixMulsR : ∀ w k aw t p m2 m4 m8 (r : HM.Maybe P) → ixMulC c w k aw t m2 ≡ r →
            HP.maybe (HP.maybe (ixMulC c w k aw t m8) HM.Just (ixMulC c w k aw t m4)) HM.Just r ≡ HM.Just p → Static p
  ixMulsR w k aw t p m2 m4 m8 (HM.Just q) er hp = ixMulSt w k aw t m2 p (trans er hp)
  ixMulsR w k aw t p m2 m4 m8 HM.Nothing er hp = ixMuls4 w k aw t p m4 m8 (ixMulC c w k aw t m4) refl hp

  ixOffAtSt : ∀ w kb aw t sz jj p (ix : Ix) → ixOffAt c w kb aw t sz jj ix ≡ HM.Just p → Static p
  ixOffAtSt w kb aw t sz jj p (MkIx nm o s) hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in subst Static (hjust hp2) (ixPSt w kb aw sz nm (exactP (pib c) aw (offI (pib c) aw (widthOf t) jj q)) o s)

  ixOffAtMSt : ∀ w kb aw t sz m jj p (ix : Ix) → ixOffAtM c w kb aw t sz m jj ix ≡ HM.Just p → Static p
  ixOffAtMSt w kb aw t sz m jj p (MkIx nm o s) hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in subst Static (hjust hp2) (ixPSt w kb aw sz nm (exactP (pib c) aw (offMI (pib c) aw (widthOf t) m jj q)) o s)

  ixOffSelSt : ∀ w kb aw t sz m jj p ix (b : Bool) →
               (HP.if b then ixOffAt c w kb aw t sz jj ix else ixOffAtM c w kb aw t sz m jj ix) ≡ HM.Just p → Static p
  ixOffSelSt w kb aw t sz m jj p ix true  hp = ixOffAtSt w kb aw t sz jj p ix hp
  ixOffSelSt w kb aw t sz m jj p ix false hp = ixOffAtMSt w kb aw t sz m jj p ix hp

  ixOffBSt : ∀ w k aw t p (b : IxB) → ixOffB c w k aw t b ≡ HM.Just p → Static p
  ixOffBSt w k aw t p (MkIxB kb sz) hp =
    let (_ , hp1) = hifM (ixOffOk aw sz (ixSc t) kb k) _ p hp
        (ix , _ , hp2) = hbind (si kb sz (wBits w)) _ hp1
    in ixOffSelSt w kb aw t sz (divI (ixSc t) sz) (divI (subI k kb) sz) p ix (eqI (ixSc t) sz) hp2

  ixOffSt : ∀ w k aw t p → ixOff c w k aw t ≡ HM.Just p → Static p
  ixOffSt w k aw t p hp =
    let (b , _ , hp1) = hbind (ixb k (wBits w)) _ hp in ixOffBSt w k aw t p b hp1

  -- (ixMuls, else ixOff)
  ixOMSt : ∀ w k aw t p (r : HM.Maybe P) → ixMuls c w k aw t ≡ r → HP.maybe (ixOff c w k aw t) HM.Just r ≡ HM.Just p → Static p
  ixOMSt w k aw t p (HM.Just q) er hp = ixMulsR w k aw t p _ _ _ _ refl (trans er hp)
  ixOMSt w k aw t p HM.Nothing er hp = ixOffSt w k aw t p hp

  ixWhSt : ∀ w k aw t p (mi : HM.Maybe Ix) → HP.maybe (HP.maybe (ixOff c w k aw t) HM.Just (ixMuls c w k aw t)) (ixWhole c w k aw t) mi ≡ HM.Just p → Static p
  ixWhSt w k aw t p HM.Nothing hp = ixOMSt w k aw t p (ixMuls c w k aw t) refl hp
  ixWhSt w k aw t p (HM.Just (MkIx nm o s)) hp =
    let (q , hq , hp2) = hbind (prE c t) _ hp
    in subst Static (hjust hp2) (ixPSt w k aw (+ 1) nm (exactP (+ suc j) aw q) o s)

  ixTrySt : ∀ w k aw t p (mi : HM.Maybe Ix) →
            HP.maybe (HP.maybe (HP.maybe (ixOff c w k aw t) HM.Just (ixMuls c w k aw t)) (ixWhole c w k aw t) (si k (+ 1) (wBits w))) (ixAt c w k aw t) mi ≡ HM.Just p → Static p
  ixTrySt w k aw t p HM.Nothing hp = ixWhSt w k aw t p (si k (+ 1) (wBits w)) hp
  ixTrySt w k aw t p (HM.Just ix) hp = ixNmSt w k aw t p (HM.Just ix) hp

  -- (the index scaled by the size of what r points at, or the whole term)
  pixIf : ∀ {Y Z : HM.Maybe P} {R : Set} {p0 : P} (b1 b2 : Bool) → (Y ≡ HM.Just p0 → R) → (Z ≡ HM.Just p0 → R) →
          (HP.if b1 then Y else (HP.if b2 then Z else HM.Nothing)) ≡ HM.Just p0 → R
  pixIf true  b2 ky kz e = ky e
  pixIf false true  ky kz e = kz e
  pixIf false false ky kz ()

  pSt : ∀ b nm aw i sc m → Static (HP.if b then MkP (EPIx nm aw i sc (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                                    else MkP (EPIx nm aw i sc (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  pSt true  nm aw i sc m = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  pSt false nm aw i sc m = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  pixPSt : ∀ w r sc i → Static (pixP c r w sc i)
  pixPSt W1 r sc i = pSt (sas (regName r) (+ 0) (+ 1)) (regName r) (wBits (regW r)) (pe (ixIdx (+ suc j) (wBits (regW r)) i)) sc 0
  pixPSt W8 r sc i = pSt (sas (regName r) (+ 0) (+ 8)) (regName r) (wBits (regW r)) (pe (ixIdx (+ suc j) (wBits (regW r)) i)) sc 7
  pixPSt W16 r sc i = pSt (sas (regName r) (+ 0) (+ 16)) (regName r) (wBits (regW r)) (pe (ixIdx (+ suc j) (wBits (regW r)) i)) sc 15
  pixPSt W32 r sc i = pSt (sas (regName r) (+ 0) (+ 32)) (regName r) (wBits (regW r)) (pe (ixIdx (+ suc j) (wBits (regW r)) i)) sc 31
  pixPSt W64 r sc i = pSt (sas (regName r) (+ 0) (+ 64)) (regName r) (wBits (regW r)) (pe (ixIdx (+ suc j) (wBits (regW r)) i)) sc 63

  pixTrySt : ∀ w r t p → pixTry c w r t ≡ HM.Just p → Static p
  pixTrySt w r t p hp =
    let (sz , _ , hp1) = hbind (elm (regName r)) _
                           (ifYesS (isPtr (regName r) HP.&& HP.maybe false isDeref (sa (regName r) (+ 0) (wBits w))) hp)
    in pixIf (eqI (ixSc t) sz) (eqI sz (+ 1))
         (λ e → let (q , hq , hp2) = hbind (ixSub c t) _ e in subst Static (hjust hp2) (pixPSt w r (ixSc t) (exactP (+ suc j) (wB t) q)))
         (λ e → let (q , hq , hp2) = hbind (prE c t) _ e in subst Static (hjust hp2) (pixPSt w r (+ 1) (exactP (+ suc j) (wB t) q)))
         hp1

  pixRSt : ∀ w t p (mr : HM.Maybe Reg) → HP.maybe HM.Nothing (λ r → pixTry c w r t) mr ≡ HM.Just p → Static p
  pixRSt w t p HM.Nothing ()
  pixRSt w t p (HM.Just r) hp = pixTrySt w r t p hp

  pixMSt : ∀ w t b p (mr : HM.Maybe Reg) → HP.maybe (HP.maybe HM.Nothing (λ r → pixTry c w r t) (regOf b)) (λ r → pixTry c w r b) mr ≡ HM.Just p → Static p
  pixMSt w t b p HM.Nothing hp = pixRSt w t p (regOf b) hp
  pixMSt w t b p (HM.Just r) hp = pixTrySt w r b p hp

  ixCntSt : ∀ w t b p (mk : HM.Maybe ℤ) →
            HP.maybe (pixM c w t b) (λ k → ixTry c w k t) mk ≡ HM.Just p → Static p
  ixCntSt w t b p HM.Nothing hp = pixMSt w t b p (regOf t) hp
  ixCntSt w t b p (HM.Just k) hp = ixTrySt w k (wB t) t p (si k (ixSc t) (wBits w)) hp

  cstAtSt : ∀ w v kb sc jj p (ix : Ix) → cstAt c w v kb sc jj ix ≡ HM.Just p → Static p
  cstAtSt w v kb sc jj p (MkIx nm o s) hp = subst Static (hjust hp) (ixPSt w kb (wBits v) sc nm (exactP (pib c) (wBits v) (constP (pib c) v jj)) o s)

  cstBSt : ∀ w v k p (b : IxB) → cstB c w v k b ≡ HM.Just p → Static p
  cstBSt w v k p (MkIxB kb sc) hp =
    let (_ , hp1) = hifM (jOk (wBits v) sc kb k) _ p hp
        (ix , _ , hp2) = hbind (si kb sc (wBits w)) _ hp1
    in cstAtSt w v kb sc (divI (subI k kb) sc) p ix hp2

  memIxSt : ∀ w a p → memIx c w a ≡ HM.Just p → Static p
  memIxSt w (Bin Add t b) p hp = ixCntSt w t b p (cntOf b) (ifYesS (HP.not (eqI (wBits w) (+ 1))) hp)
  memIxSt w (Bin Sub t b) p ()
  memIxSt w (Bin Mul t b) p ()
  memIxSt w (Bin And t b) p ()
  memIxSt w (Bin Or t b) p ()
  memIxSt w (Bin Xor t b) p ()
  memIxSt w (Bin UDiv t b) p ()
  memIxSt w (Bin UMod t b) p ()
  memIxSt w (Bin SDiv t b) p ()
  memIxSt w (Bin SMod t b) p ()
  memIxSt w (Bin UMulHi t b) p ()
  memIxSt w (Bin SMulHi t b) p ()
  memIxSt w (Bin (Fp _) t b) p ()
  memIxSt w (Const v k) p hp = let (b , _ , hp1) = hbind (ixb k (wBits w)) _ hp in cstBSt w v k p b hp1
  memIxSt w (RegE _) p ()
  memIxSt w (MemE _ _) p ()
  memIxSt w (Shift _ _ _) p ()
  memIxSt w (Rel _ _ _) p ()
  memIxSt w (Logic _ _ _) p ()
  memIxSt w (Not _) p ()
  memIxSt w (Un _ _) p ()
  memIxSt w (ZExt _ _) p ()
  memIxSt w (SExt _ _) p ()
  memIxSt w (Trunc _ _) p ()
  memIxSt w (Sel _ _ _) p ()
  memIxSt w (Unk _ _) p ()

  memIxNS : ∀ w a p (mq : HM.Maybe P) → memIx c w a ≡ mq → HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just mq ≡ HM.Just p → Static p
  memIxNS w a p HM.Nothing eq hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in memSt w (widthOf a) pa p q1
  memIxNS w a p (HM.Just q) eq hp = subst Static (hjust hp) (memIxSt w a q eq)

  memNS : ∀ w a p (mq : HM.Maybe P) → atM c w a ≡ mq → HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just mq ≡ HM.Just p → Static p
  memNS w a p HM.Nothing eq hp = memIxNS w a p (memIx c w a) refl hp
  memNS w a p (HM.Just q) eq hp = subst Static (hjust hp) (atMSt w a q (ptrReg a) (ifNo (eqI (wBits w) (+ 1)) eq))

  gSt : ∀ b m nm → Static (HP.if b HP.&& true
                            then MkP (EGlob nm (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                            else MkP (EGlob nm (Ty b (+ suc m))) (promote (+ suc j) (Ty b (+ suc m))) false (+ suc m))
  gSt true  m nm = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  gSt false m nm = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  globSt : ∀ w nm p → globM c nm w ≡ HM.Just p → Static p
  globSt W1  nm p ()
  globSt W8  nm p hp = subst Static (hjust hp) (gSt (sg nm) 7 nm)
  globSt W16 nm p hp = subst Static (hjust hp) (gSt (sg nm) 15 nm)
  globSt W32 nm p hp = subst Static (hjust hp) (gSt (sg nm) 31 nm)
  globSt W64 nm p hp = subst Static (hjust hp) (gSt (sg nm) 63 nm)

  memMS : ∀ w a p (mn : HM.Maybe HP.String) →
          HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) mn ≡ HM.Just p → Static p
  memMS w a p HM.Nothing hp = memNS w a p (atM c w a) refl hp
  memMS w a p (HM.Just nm) hp = globSt w nm p hp

  memKS : ∀ w a p (mk : HM.Maybe ℤ) →
          HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w)
                   (mk HP.>>= λ k → sy k (wBits w)) ≡ HM.Just p → Static p
  memKS w a p HM.Nothing  hp = memMS w a p HM.Nothing hp
  memKS w a p (HM.Just k) hp = memMS w a p (sy k (wBits w)) hp

  relSB : ∀ o a b p → prRel c o a b ≡ HM.Just p → Static p
  relSB o a b p hp =
    let (os , eo , q1) = hbind (relC o) _ hp
        (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in relSt o os eo (widthOf a) pa pb p q3

  prD-static : ∀ {e w} → e ∶ w → RecSt e
  andRS : ∀ {a u} → a ∶ u → AndRS a
  andRS (tBin hx hb) = prD-static hx
  andRS (tConst lt) = tt
  andRS (tReg) = tt
  andRS (tMem h) = tt
  andRS (tShift ha hc) = tt
  andRS (tRel ha hb) = tt
  andRS (tLogic ha hb) = tt
  andRS (tNot ha) = tt
  andRS (tUn ha) = tt
  andRS (tZExt lt ha) = tt
  andRS (tSExt lt ha) = tt
  andRS (tTrunc lt ha) = tt
  andRS (tSel hc ha hb) = tt
  andRS (tUnk) = tt

  prD-static (tConst {w} {n} lt) d pd p hp = okSt (caseConst w n _ p lt refl hp)
  prD-static (tReg {MkReg nm w}) d pd p hp =
    orE (fltE c (RegE (MkReg nm w))) _ p (fltSt (RegE (MkReg nm w)) p) (λ h → okSt (caseReg nm w _ p refl h)) hp
  prD-static (tMem {w} {a} h) d pd p hp = orE (fltE c (MemE w a)) _ p (fltSt (MemE w a) p) (memKS w a p (cntOf a)) hp
  prD-static (tBin {o} {a} {b} ha hb) .(+ suc m) (m , refl) p hp =
    orE (fltE c (Bin o a b)) _ p (fltSt (Bin o a b) p)
      (binSM o a b m p ha (prD-static ha) (prD-static hb) (andRS ha) (andIn c (minI (+ suc m) (wB a)) o a b) refl) hp
  prD-static (tShift {o} {a} {e} ha hc) d pd p hp =
    shK o a e p (cntOf e) (maskOf e) (λ pa epa → prD-static ha (wB a) (wPosS (widthOf a)) pa epa) hp
  prD-static (tRel {o} {a} {b} ha hb) d pd p hp = orE (fltE c (Rel o a b)) _ p (fltSt (Rel o a b) p) (relSB o a b p) hp
  prD-static (tLogic {LAnd} {a} {b} ha hb) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pb , epb , q2) = hbind (prD c (wB b) b) _ q1
    in subst Static (hjust q2) (intSt _ refl)
  prD-static (tLogic {LOr} {a} {b} ha hb) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pb , epb , q2) = hbind (prD c (wB b) b) _ q1
    in subst Static (hjust q2) (intSt _ refl)
  prD-static (tNot {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in subst Static (hjust q1) (intSt _ refl)
  prD-static (tUn {Neg} {a} ha) .(+ suc m) (m , refl) p hp =
    let (pa , epa , q1) = hbind (prD c (+ suc m) a) _ hp
    in subst Static (hjust q1) (negPSt (+ suc m) pa (prD-static ha _ (m , refl) pa epa))
  prD-static (tUn {Inv} {a} ha) .(+ suc m) (m , refl) p hp =
    let (pa , epa , q1) = hbind (prD c (+ suc m) a) _ hp
    in subst Static (hjust q1) (invPSt (+ suc m) pa (prD-static ha _ (m , refl) pa epa))
  prD-static (tUn {Popcnt} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp in subst Static (hjust q1) (st refl (false , 63 , refl) (7 , refl))
  prD-static (tUn {Ctz} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp in subst Static (hjust q1) (st refl (false , 63 , refl) (7 , refl))
  prD-static (tUn {Clz} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp in subst Static (hjust q1) (st refl (false , 63 , refl) (7 , refl))
  prD-static (tUn {Sat32} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in subst Static (hjust q1) (st refl (false , 63 , refl) (suc (proj₁ (wPosS (widthOf a))) , proj₂ (wPosS (widthOf a))))
  prD-static (tUn {FpTo f} {a} ha) d pd p hp = fltSt (Un (FpTo f) a) p hp
  prD-static (tZExt {a = a} lt ha) .(+ suc m) (m , refl) p hp = zSt a m p (prD-static ha) (leI (+ suc m) (wB a)) hp
  prD-static (tSExt {a = a} lt ha) .(+ suc m) (m , refl) p hp = sSt a m p (prD-static ha) (leI (+ suc m) (wB a)) hp
  prD-static (tTrunc {w} {v} {a} lt ha) d pd p hp = orE (fltE c (Trunc w a)) _ p (fltSt (Trunc w a) p) (prD-static ha d pd p) hp
  prD-static (tSel {x0} {a} {b} hc ha hb) .(+ suc m) (m , refl) p hp =
    let (px , epx , q1) = hbind (prD c (wB x0) x0) _ hp
        (pa , epa , q2) = hbind (prD c (+ suc m) a) _ q1
        (pb , epb , q3) = hbind (prD c (+ suc m) b) _ q2
    in subst Static (hjust q3) (selStT (pe (exactP (+ suc j) (wB x0) px)) m pa pb (prD-static ha _ (m , refl) pa epa) (prD-static hb _ (m , refl) pb epb) (HP.not (pneg pa) HP.&& HP.not (pneg pb)))
  prD-static tUnk d pd p hp = subst Static (hjust hp) (st (sym (promote-eq j false 64)) (promote-sh j false 63) (64 , refl))

  -- (a branch that is not negative: its number and its bound)
  nnB : ∀ {n v} q (o : Ok n v q) (en : pneg q ≡ false) → Bound false (pw q) (+ exX q o en)
  nnB q o en = subst (λ b → Bound b (pw q) (+ exX q o en)) en (subst (Bound (pneg q) (pw q)) (exNumF q o en) (Ok.okBnd o))

  selT : ∀ a b w m x px pa pb vc → Ok 1 vc px → a ∶ w → b ∶ w → suc m ≤ bits w →
         prD c (+ suc m) a ≡ HM.Just pa → prD c (+ suc m) b ≡ HM.Just pb → IHD a w → IHD b w →
         (if IM.nonzero vc then IM.eval a else IM.eval b) ≡ just x → ∀ t → (HP.not (pneg pa) HP.&& HP.not (pneg pb)) ≡ t →
         Ok (suc m) (mod2 (suc m) (+ x))
            (HP.if t then MkP (ESel (pe (exactP (+ suc j) (wBits W1) px)) (pe pa) (pe pb)) (commonTy (pt pa) (pt pb)) false (maxI (pw pa) (pw pb))
             else MkP (ESel (pe (exactP (+ suc j) (wBits W1) px)) (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb)))
                      (commonTy (pt (exactP (+ suc j) (+ suc m) pa)) (pt (exactP (+ suc j) (+ suc m) pb))) false (+ suc m))
  selT a b w m x px pa pb zero oc ha hb le epa epb iha ihb r false e =
    sel-b (suc m) _ _ _ _ (exAt W1 0 px oc) (exactSt m pa (prD-static ha _ (m , refl) pa epa)) (exact-ok j1 m _ pb (ihb m le x pb r epb))
  selT a b w m x px pa pb (suc c1) oc ha hb le epa epb iha ihb r false e =
    sel-a (suc m) c1 _ _ _ _ (exAt W1 (suc c1) px oc) (exact-ok j1 m _ pa (iha m le x pa r epa)) (exactSt m pb (prD-static hb _ (m , refl) pb epb))
  selT a b w m x px pa pb zero oc ha hb le epa epb iha ihb r true e =
    let ob = ihb m le x pb r epb
        enb = notF (pneg pb) (handR (HP.not (pneg pa)) _ e)
        sa = prD-static ha _ (m , refl) pa epa
        (bw , pw2) = maxB (pw pa) (pw pb) (exX pb ob enb) (Static.stPos sa) (Ok.okPos ob) (inj₂ (nnB pb ob enb))
    in selL-b (suc m) _ (exX pb ob enb) _ pa pb (maxI (pw pa) (pw pb)) (exAt W1 0 px oc) sa ob (exNumF pb ob enb) bw pw2
  selT a b w m x px pa pb (suc c1) oc ha hb le epa epb iha ihb r true e =
    let oa = iha m le x pa r epa
        ena = notF (pneg pa) (hand-l (HP.not (pneg pa)) _ e)
        sb = prD-static hb _ (m , refl) pb epb
        (bw , pw2) = maxB (pw pa) (pw pb) (exX pa oa ena) (Ok.okPos oa) (Static.stPos sb) (inj₁ (nnB pa oa ena))
    in selL-a (suc m) c1 _ (exX pa oa ena) _ pa pb (maxI (pw pa) (pw pb)) (exAt W1 (suc c1) px oc) oa sb (exNumF pa oa ena) bw pw2

  selV : ∀ a b w m x px pa pb vc → Ok 1 vc px → a ∶ w → b ∶ w → suc m ≤ bits w →
         prD c (+ suc m) a ≡ HM.Just pa → prD c (+ suc m) b ≡ HM.Just pb → IHD a w → IHD b w →
         (if IM.nonzero vc then IM.eval a else IM.eval b) ≡ just x → Ok (suc m) (mod2 (suc m) (+ x)) (SelP W1 (+ suc m) px pa pb)
  selV a b w m x px pa pb vc oc ha hb le epa epb iha ihb r = selT a b w m x px pa pb vc oc ha hb le epa epb iha ihb r _ refl

  caseSel : ∀ x0 a b w m x p → x0 ∶ W1 → a ∶ w → b ∶ w → suc m ≤ bits w → IHF x0 W1 → IHD a w → IHD b w →
            IM.eval (Sel x0 a b) ≡ just x → prD c (+ suc m) (Sel x0 a b) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseSel x0 a b w m x p hc ha hb le ihc iha ihb he hp =
    let (px , epx , q1) = hbind (prD c (wB x0) x0) _ hp
        (pa , epa , q2) = hbind (prD c (+ suc m) a) _ q1
        (pb , epb , q3) = hbind (prD c (+ suc m) b) _ q2
        (vc , ec , r1) = bind-just (IM.eval x0) _ he
    in subst (Ok (suc m) (mod2 (suc m) (+ x)))
             (trans (cong (λ u → SelP u (+ suc m) px pa pb) (sym (widthOf-sound hc))) (hjust q3))
             (selV a b w m x px pa pb vc (ihc vc px ec epx) ha hb le epa epb iha ihb r1)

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

  -- (a load at the address's exact value)
  memOld : ∀ w a u x p → a ∶ u → IHF a u → IM.eval (MemE w a) ≡ just x →
           (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) ≡ HM.Just p → Ok (bits w) x p
  memOld w a u x p ha iha he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval a) he
    in memAt w u va pa p x (exAt u va pa (iha va pa ea epa)) (trans (mem (bits w) va) ex)
             (subst (λ v → memP (+ suc j) (wBits w) (wBits v) pa ≡ HM.Just p) (widthOf-sound ha) q1)

  -- A load through a pointer variable: its address is the variable plus the
  -- offset, at the variable's width.
  wAbs : ∀ w → ℤ.∣ wBits w ∣ ≡ bits w
  wAbs W1  = refl
  wAbs W8  = refl
  wAbs W16 = refl
  wAbs W32 = refl
  wAbs W64 = refl

  regOfE : ∀ {a u} r → a ∶ u → regOf a ≡ HM.Just r → (IM.eval a ≡ just (var ρ (regName r))) ⊗ (widthOf a ≡ regW r)
  regOfE r (tConst lt) ()
  regOfE r (tReg {MkReg nm w}) e =
    subst (λ r2 → (IM.eval (RegE (MkReg nm w)) ≡ just (var ρ (regName r2))) ⊗ (w ≡ regW r2)) (hjust e)
          (cong just (sym (regs (MkReg nm w))) , refl)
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

  regAddr : ∀ nm w y → IM.eval (RegE (MkReg nm w)) ≡ just y → y ≡ mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ + 0)
  regAddr nm w y ey =
    trans (trans (sym (just-inj ey)) (sym (regs (MkReg nm w))))
          (trans (sym (mod2-id (bits w) (subst (_< 2 ^ bits w) (sym (regs (MkReg nm w))) (mod2-< (bits w) (Machine.reg M nm)))))
                 (cong₂ mod2 (sym (wAbs w)) (sym (ℤP.+-identityʳ (+ var ρ nm)))))

  addK : ∀ {a1 b1 w} r → a1 ∶ w → b1 ∶ w → ∀ mk → cntOf b1 ≡ mk → HP.maybe HM.Nothing (λ _ → regOf a1) mk ≡ HM.Just r →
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

  subK : ∀ {a1 b1 w} r → a1 ∶ w → b1 ∶ w → ∀ mk → cntOf b1 ≡ mk → HP.maybe HM.Nothing (λ _ → regOf a1) mk ≡ HM.Just r →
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

  addrR : ∀ {a u} r → a ∶ u → ptrReg a ≡ HM.Just r → ∀ y → IM.eval a ≡ just y →
          y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff a)
  addrR r (tConst lt) ()
  addrR r (tReg {MkReg nm w}) e y ey =
    subst (λ r2 → y ≡ mod2 ℤ.∣ wBits (regW r2) ∣ (+ var ρ (regName r2) ℤ.+ + 0)) (hjust e) (regAddr nm w y ey)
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

  atRb : ∀ w r o q x → mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o))) ≡ x →
         ∀ (b : Bool) (ms : HM.Maybe AtS) → (HP.if b then HP.maybe HM.Nothing (λ s → HM.Just (atP c r o s w)) ms else HM.Nothing) ≡ HM.Just q →
         Ok (bits w) x q
  atRb w r o q x X false ms        ()
  atRb w r o q x X true  HM.Nothing ()
  atRb w r o q x X true  (HM.Just s) e = subst (Ok (bits w) x) (hjust e) (atPOk w r o s x X)

  atMb : ∀ w a u x q → a ∶ u → IM.eval (MemE w a) ≡ just x → ∀ mr → ptrReg a ≡ mr →
         HP.maybe HM.Nothing (atR c w (ptrOff a)) mr ≡ HM.Just q → Ok (bits w) x q
  atMb w a u x q ha he HM.Nothing  er ()
  atMb w a u x q ha he (HM.Just r) er e =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval a) he
    in atRb w r (ptrOff a) q x
            (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) (sym (addrR r ha er va ea))) (trans (mem (bits w) va) ex))
            (isPtr (regName r)) (sa (regName r) (ptrOff a) (wBits w)) e

  atOk : ∀ w a u x q → a ∶ u → IM.eval (MemE w a) ≡ just x → atM c w a ≡ HM.Just q → Ok (bits w) x q
  atOk w a u x q ha he e = atMb w a u x q ha he (ptrReg a) refl (ifNo (eqI (wBits w) (+ 1)) e)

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

  -- (the object found, the index printed)
  -- An indexed load found, from the index's value: scaled by sc, as q prints it.
  ixFoundG : ∀ w t b u x p k n nm o s sc q → t ∶ u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
             k ≡ + n → IM.eval b ≡ just n → si k sc (wBits w) ≡ HM.Just (MkIx nm o s) →
             (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* sc)))) →
             HM.Just (ixP c w k (wBits u) sc nm (exactP (+ suc j) (wBits u) q) o s) ≡ HM.Just p → Ok (bits w) x p
  ixFoundG w t b u x p k n nm o s sc q ht he kn eb eix fact hp2 =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval (Bin Add t b)) he
        (tv , et , r1) = bind-just (IM.eval t) _ ea
        r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Add (bits (widthOf t)) tv y) eb)) r1
        (xv , oq , te) = fact tv et
        (oi , ni) = exAt u xv q oq
        va2 = trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ tv ℤ.+ + n)) (cong bits (widthOf-sound ht)))
        ad = trans (ixAddr (bits u) (+ addr ρ nm) o k sc xv n tv (+ xv) (ixs k sc (wBits w) nm o s eix) kn te refl) (sym va2)
    in subst (Ok (bits w) x) (hjust hp2)
         (ixPOk2 w u k sc nm (exactP (+ suc j) (wBits u) q) o s x xv oi
                (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad) (trans (mem (bits w) va) ex)))

  -- As ixFoundG, the object's elements at kb: the index's value and the
  -- constant's place the load as kb plus sc times it (fact).
  ixFoundB : ∀ w t b u x p k n kb nm o s sc q → t ∶ u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
             k ≡ + n → IM.eval b ≡ just n → si kb sc (wBits w) ≡ HM.Just (MkIx nm o s) →
             (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ yv → Ok (bits u) yv q ⊗ (mod2 (bits u) (+ tv ℤ.+ k) ≡ mod2 (bits u) (kb ℤ.+ sc ℤ.* + yv)))) →
             HM.Just (ixP c w kb (wBits u) sc nm (exactP (pib c) (wBits u) q) o s) ≡ HM.Just p → Ok (bits w) x p
  ixFoundB w t b u x p k n kb nm o s sc q ht he kn eb eix fact hp2 =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval (Bin Add t b)) he
        (tv , et , r1) = bind-just (IM.eval t) _ ea
        r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Add (bits (widthOf t)) tv y) eb)) r1
        (yv , oq , F) = fact tv et
        (oi , ni) = exAt u yv q oq
        va2 = trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ tv ℤ.+ + n)) (cong bits (widthOf-sound ht)))
        ad = trans (cong (λ K → mod2 (bits u) (K ℤ.+ sc ℤ.* + yv)) (ixs kb sc (wBits w) nm o s eix))
               (trans (sym F) (trans (cong (λ K → mod2 (bits u) (+ tv ℤ.+ K)) kn) (sym va2)))
    in subst (Ok (bits w) x) (hjust hp2)
         (ixPOk2 w u kb sc nm (exactP (+ suc j) (wBits u) q) o s x yv oi
                (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad) (trans (mem (bits w) va) ex)))

  ixFound : ∀ w t b u x p k n nm o s → t ∶ u → b ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
            k ≡ + n → IM.eval b ≡ just n → si k (ixSc t) (wBits w) ≡ HM.Just (MkIx nm o s) →
            ixAt c w k (wBits u) t (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixFound w t b u x p k n nm o s ht hb sih he kn eb eix hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in ixFoundG w t b u x p k n nm o s (ixSc t) q ht he kn eb eix (λ tv et → ixSubOk ht sih q tv hq et) hp2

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

  ixMulFound : ∀ w t b u x p k n mn nm o s → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
               mn < 256 → HP.not (eqI (wBits u) (+ 1)) ≡ true → ixSc t ≡ divI (ixSc t) (+ mn) ℤ.* + mn →
               si k (divI (ixSc t) (+ mn)) (wBits w) ≡ HM.Just (MkIx nm o s) →
               ixAtM c w k (wBits u) t (+ mn) (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixMulFound w t b u x p k n mn nm o s ht sih he kn eb lt n1 esc eix hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
        oc = subst (λ v → Ok (bits v) (mod2 (bits v) (+ mn)) (constP (+ suc j) (widthOf t) (+ mn))) (widthOf-sound ht)
                   (cmOk (widthOf t) mn lt (subst (λ v → HP.not (eqI (wBits v) (+ 1)) ≡ true) (sym (widthOf-sound ht)) n1))
    in ixFoundG w t b u x p k n nm o s (divI (ixSc t) (+ mn)) (mulIx (pib c) (wBits u) (widthOf t) (+ mn) q) ht he kn eb eix
         (λ tv et → ixMulFact ht sih q mn (divI (ixSc t) (+ mn)) esc hq oc tv et) hp2

  ixMulIx : ∀ w t b u x p k n mn → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
            mn < 256 → HP.not (eqI (wBits u) (+ 1)) ≡ true → ixSc t ≡ divI (ixSc t) (+ mn) ℤ.* + mn →
            ∀ ix → si k (divI (ixSc t) (+ mn)) (wBits w) ≡ HM.Just ix → ixAtM c w k (wBits u) t (+ mn) ix ≡ HM.Just p → Ok (bits w) x p
  ixMulIx w t b u x p k n mn ht sih he kn eb lt n1 esc (MkIx nm o s) eix hp = ixMulFound w t b u x p k n mn nm o s ht sih he kn eb lt n1 esc eix hp

  ixMulOk : ∀ w t b u x p k n m mn → m ≡ + mn → mn < 256 → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
            ixMulC c w k (wBits u) t m ≡ HM.Just p → Ok (bits w) x p
  ixMulOk w t b u x p k n m mn em lt ht sih he kn eb hp =
    let hp0 = subst (λ M → ixMulC c w k (wBits u) t M ≡ HM.Just p) em hp
        (bc , hp1) = hifM (HP.not (eqI (wBits u) (+ 1)) HP.&& eqI (ixSc t) (mulI (divI (ixSc t) (+ mn)) (+ mn))) _ p hp0
        (n1 , e2) = hAnd _ _ bc
        (ix , eix , hp2) = hbind (si k (divI (ixSc t) (+ mn)) (wBits w)) _ hp1
    in ixMulIx w t b u x p k n mn ht sih he kn eb lt n1 (eqIT _ _ e2) ix eix hp2

  ixMuls4V : ∀ w t b u x p k n m4 m8 mn4 mn8 → m4 ≡ + mn4 → m8 ≡ + mn8 → mn4 < 256 → mn8 < 256 → t ∶ u → SubIH t u →
             IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
             ∀ (r : HM.Maybe P) → ixMulC c w k (wBits u) t m4 ≡ r → HP.maybe (ixMulC c w k (wBits u) t m8) HM.Just r ≡ HM.Just p → Ok (bits w) x p
  ixMuls4V w t b u x p k n m4 m8 mn4 mn8 e4 e8 l4 l8 ht sih he kn eb (HM.Just q) er hp = ixMulOk w t b u x p k n m4 mn4 e4 l4 ht sih he kn eb (trans er hp)
  ixMuls4V w t b u x p k n m4 m8 mn4 mn8 e4 e8 l4 l8 ht sih he kn eb HM.Nothing er hp = ixMulOk w t b u x p k n m8 mn8 e8 l8 ht sih he kn eb hp

  ixMulsV : ∀ w t b u x p k n m2 m4 m8 mn2 mn4 mn8 → m2 ≡ + mn2 → m4 ≡ + mn4 → m8 ≡ + mn8 → mn2 < 256 → mn4 < 256 → mn8 < 256 →
            t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
            ∀ (r : HM.Maybe P) → ixMulC c w k (wBits u) t m2 ≡ r →
            HP.maybe (HP.maybe (ixMulC c w k (wBits u) t m8) HM.Just (ixMulC c w k (wBits u) t m4)) HM.Just r ≡ HM.Just p → Ok (bits w) x p
  ixMulsV w t b u x p k n m2 m4 m8 mn2 mn4 mn8 e2 e4 e8 l2 l4 l8 ht sih he kn eb (HM.Just q) er hp = ixMulOk w t b u x p k n m2 mn2 e2 l2 ht sih he kn eb (trans er hp)
  ixMulsV w t b u x p k n m2 m4 m8 mn2 mn4 mn8 e2 e4 e8 l2 l4 l8 ht sih he kn eb HM.Nothing er hp =
    ixMuls4V w t b u x p k n m4 m8 mn4 mn8 e4 e8 l4 l8 ht sih he kn eb (ixMulC c w k (wBits u) t m4) refl hp

  -- The constant jj steps of the index's scale sz past kb: the index plus
  -- jj, of the object at kb.
  ixOffAtL : ∀ w t b u x p k n kb sz jj jn nm o s → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
             si kb sz (wBits w) ≡ HM.Just (MkIx nm o s) → ixSc t ≡ sz → jj ≡ + jn → kb ℤ.+ jj ℤ.* sz ≡ k →
             Ok (bits u) jn (constP (+ suc j) (widthOf t) jj) →
             ixOffAt c w kb (wBits u) t sz jj (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixOffAtL w t b u x p k n kb sz jj jn nm o s ht sih he kn eb eix esz ejn E ocj hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
        E2 = subst (λ J → kb ℤ.+ J ℤ.* sz ≡ k) ejn E
    in ixFoundB w t b u x p k n kb nm o s sz (offI (pib c) (wBits u) (widthOf t) jj q) ht he kn eb eix
         (λ tv et → let (xv , oq , te) = ixSubOk ht sih q tv hq et
                    in mod2 (bits u) (+ xv ℤ.+ + jn) , offIOk u (widthOf t) xv jn jj q oq ocj , offAd (bits u) tv k xv jn kb sz (ixSc t) te esz E2)
         hp2

  -- (the scale m steps of sz: the index times m plus jj)
  ixOffAtML : ∀ w t b u x p k n kb sz m mn jj jn nm o s → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              si kb sz (wBits w) ≡ HM.Just (MkIx nm o s) → m ≡ + mn → m ℤ.* sz ≡ ixSc t → jj ≡ + jn → kb ℤ.+ jj ℤ.* sz ≡ k →
              Ok (bits u) mn (constP (+ suc j) (widthOf t) m) → Ok (bits u) jn (constP (+ suc j) (widthOf t) jj) →
              ixOffAtM c w kb (wBits u) t sz m jj (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixOffAtML w t b u x p k n kb sz m mn jj jn nm o s ht sih he kn eb eix emn emz ejn E ocm ocj hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
        E2 = subst (λ J → kb ℤ.+ J ℤ.* sz ≡ k) ejn E
        emz2 = subst (λ M → M ℤ.* sz ≡ ixSc t) emn emz
    in ixFoundB w t b u x p k n kb nm o s sz (offMI (pib c) (wBits u) (widthOf t) m jj q) ht he kn eb eix
         (λ tv et → let (xv , oq , te) = ixSubOk ht sih q tv hq et
                    in mod2 (bits u) (+ mod2 (bits u) (+ xv ℤ.* + mn) ℤ.+ + jn) , offMIOk u (widthOf t) xv mn jn m jj q oq ocm ocj ,
                       offAdM (bits u) tv k xv mn jn kb sz (ixSc t) te emz2 E2)
         hp2

  ixOffSelL : ∀ w t b u x p k n kb sz nm o s → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
              si kb sz (wBits w) ≡ HM.Just (MkIx nm o s) → ixOffOk (wBits u) sz (ixSc t) kb k ≡ true →
              ∀ bb → eqI (ixSc t) sz ≡ bb →
              (HP.if bb then ixOffAt c w kb (wBits u) t sz (divI (subI k kb) sz) (MkIx nm o s)
               else ixOffAtM c w kb (wBits u) t sz (divI (ixSc t) sz) (divI (subI k kb) sz) (MkIx nm o s)) ≡ HM.Just p → Ok (bits w) x p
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

  ixOffIx : ∀ w t b u x p k n kb sz → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
            ixOffOk (wBits u) sz (ixSc t) kb k ≡ true → ∀ ix → si kb sz (wBits w) ≡ HM.Just ix →
            (HP.if eqI (ixSc t) sz then ixOffAt c w kb (wBits u) t sz (divI (subI k kb) sz) ix
             else ixOffAtM c w kb (wBits u) t sz (divI (ixSc t) sz) (divI (subI k kb) sz) ix) ≡ HM.Just p → Ok (bits w) x p
  ixOffIx w t b u x p k n kb sz ht sih he kn eb oc (MkIx nm o s) eix hp =
    ixOffSelL w t b u x p k n kb sz nm o s ht sih he kn eb eix oc (eqI (ixSc t) sz) refl hp

  ixOffBL : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
            ∀ (bh : IxB) → ixOffB c w k (wBits u) t bh ≡ HM.Just p → Ok (bits w) x p
  ixOffBL w t b u x p k n ht sih he kn eb (MkIxB kb sz) hp =
    let (oc , hp1) = hifM (ixOffOk (wBits u) sz (ixSc t) kb k) _ p hp
        (ix , eix , hp2) = hbind (si kb sz (wBits w)) _ hp1
    in ixOffIx w t b u x p k n kb sz ht sih he kn eb oc ix eix hp2

  ixOffL : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
           ixOff c w k (wBits u) t ≡ HM.Just p → Ok (bits w) x p
  ixOffL w t b u x p k n ht sih he kn eb hp =
    let (bh , _ , hp1) = hbind (ixb k (wBits w)) _ hp in ixOffBL w t b u x p k n ht sih he kn eb bh hp1

  -- (ixMuls, else ixOff)
  ixOMOk : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
           ∀ (r : HM.Maybe P) → ixMuls c w k (wBits u) t ≡ r → HP.maybe (ixOff c w k (wBits u) t) HM.Just r ≡ HM.Just p → Ok (bits w) x p
  ixOMOk w t b u x p k n ht sih he kn eb (HM.Just q) er hp =
    ixMulsV w t b u x p k n _ _ _ 2 4 8 refl refl refl (≤ᵇ⇒≤ 3 256 tt) (≤ᵇ⇒≤ 5 256 tt) (≤ᵇ⇒≤ 9 256 tt) ht sih he kn eb _ refl (trans er hp)
  ixOMOk w t b u x p k n ht sih he kn eb HM.Nothing er hp = ixOffL w t b u x p k n ht sih he kn eb hp

  ixWhFound : ∀ w t b u x p k n nm o s → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
              k ≡ + n → IM.eval b ≡ just n → si k (+ 1) (wBits w) ≡ HM.Just (MkIx nm o s) →
              ixWhole c w k (wBits u) t (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixWhFound w t b u x p k n nm o s ht sih he kn eb eix hp =
    let (q , hq , hp2) = hbind (prE c t) _ hp
    in ixFoundG w t b u x p k n nm o s (+ 1) q ht he kn eb eix (λ tv et → ixDef ht (subF ht sih) q tv hq et) hp2

  ixWhN : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
          ∀ mi → si k (+ 1) (wBits w) ≡ mi → HP.maybe (HP.maybe (ixOff c w k (wBits u) t) HM.Just (ixMuls c w k (wBits u) t)) (ixWhole c w k (wBits u) t) mi ≡ HM.Just p → Ok (bits w) x p
  ixWhN w t b u x p k n ht sih he kn eb HM.Nothing ei hp = ixOMOk w t b u x p k n ht sih he kn eb (ixMuls c w k (wBits u) t) refl hp
  ixWhN w t b u x p k n ht sih he kn eb (HM.Just (MkIx nm o s)) ei hp = ixWhFound w t b u x p k n nm o s ht sih he kn eb ei hp

  ixNm : ∀ w t b u x p k n → t ∶ u → b ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
         ∀ mi → si k (ixSc t) (wBits w) ≡ mi →
         HP.maybe (HP.maybe (HP.maybe (ixOff c w k (wBits u) t) HM.Just (ixMuls c w k (wBits u) t)) (ixWhole c w k (wBits u) t) (si k (+ 1) (wBits w))) (ixAt c w k (wBits u) t) mi ≡ HM.Just p → Ok (bits w) x p
  ixNm w t b u x p k n ht hb sih he kn eb HM.Nothing ei hp = ixWhN w t b u x p k n ht sih he kn eb (si k (+ 1) (wBits w)) refl hp
  ixNm w t b u x p k n ht hb sih he kn eb (HM.Just (MkIx nm o s)) ei hp = ixFound w t b u x p k n nm o s ht hb sih he kn eb ei hp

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

  -- A load through a pointer variable r at an index term t: the index's
  -- value (from fact), scaled by sc, plus the address r holds.
  pixFoundG : ∀ w r t u x p va tv sc q → t ∶ u → regW r ≡ u → mod2 (bits w) (IM.load (bits w) va) ≡ x →
              IM.eval t ≡ just tv → va ≡ mod2 (bits u) (+ var ρ (regName r) ℤ.+ + tv) →
              (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* sc)))) →
              HM.Just (pixP c r w sc (exactP (+ suc j) (wBits u) q)) ≡ HM.Just p → Ok (bits w) x p
  pixFoundG w r t u x p va tv sc q ht ru ex et ev fact hp2 =
    let (xv , oq , te) = fact tv et
        (oi , ni) = exAt u xv q oq
        V = + var ρ (regName r)
        ad = trans (cong (λ B → mod2 B (V ℤ.+ sc ℤ.* + xv)) (cong bits ru))
               (trans (cong (λ z → mod2 (bits u) (V ℤ.+ z)) (ℤP.*-comm sc (+ xv)))
                 (trans (sym (mod2-+ʳ (bits u) V (+ xv ℤ.* sc)))
                   (trans (cong (λ T → mod2 (bits u) (V ℤ.+ + T)) (sym te)) (sym ev))))
    in subst (Ok (bits w) x) (hjust hp2)
         (pixPOk2 w r sc (exactP (+ suc j) (wBits u) q) x xv (subst (λ v → Ok (bits v) xv (exactP (+ suc j) (wBits u) q)) (sym ru) oi)
                 (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad) (trans (mem (bits w) va) ex)))

  pixTryOk : ∀ w r t u x p va tv → t ∶ u → SubIH t u → regW r ≡ u → mod2 (bits w) (IM.load (bits w) va) ≡ x →
             IM.eval t ≡ just tv → va ≡ mod2 (bits u) (+ var ρ (regName r) ℤ.+ + tv) → pixTry c w r t ≡ HM.Just p → Ok (bits w) x p
  pixTryOk w r t u x p va tv ht sih ru ex et ev hp =
    let (sz , _ , hp1) = hbind (elm (regName r)) _
                           (ifYes (isPtr (regName r) HP.&& HP.maybe false isDeref (sa (regName r) (+ 0) (wBits w))) hp)
        wu = cong wBits (widthOf-sound ht)
    in pixIf (eqI (ixSc t) sz) (eqI sz (+ 1))
         (λ e → let (q , hq , hp2) = hbind (ixSub c t) _ e
                in pixFoundG w r t u x p va tv (ixSc t) q ht ru ex et ev (λ tv2 et2 → ixSubOk ht sih q tv2 hq et2)
                     (subst (λ B → HM.Just (pixP c r w (ixSc t) (exactP (+ suc j) B q)) ≡ HM.Just p) wu hp2))
         (λ e → let (q , hq , hp2) = hbind (prE c t) _ e
                in pixFoundG w r t u x p va tv (+ 1) q ht ru ex et ev (λ tv2 et2 → ixDef ht (subF ht sih) q tv2 hq et2)
                     (subst (λ B → HM.Just (pixP c r w (+ 1) (exactP (+ suc j) B q)) ≡ HM.Just p) wu hp2))
         hp1

  pixMR : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
          ∀ mr → regOf b ≡ mr → HP.maybe HM.Nothing (λ r → pixTry c w r t) mr ≡ HM.Just p → Ok (bits w) x p
  pixMR w t b u x p ht hb sih he HM.Nothing er ()
  pixMR w t b u x p ht hb sih he (HM.Just r) er hp =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval (Bin Add t b)) he
        (eb , wb) = regOfE r hb er
        (tv , et , r1) = bind-just (IM.eval t) _ ea
        r2 = trans (sym (cong (λ m → m >>= λ z → IM.binOp Add (bits (widthOf t)) tv z) eb)) r1
        ru = trans (sym wb) (widthOf-sound hb)
    in pixTryOk w r t u x p va tv ht sih ru ex et
         (trans (sym (just-inj r2)) (cong₂ mod2 (cong bits (widthOf-sound ht)) (ℤP.+-comm (+ tv) (+ var ρ (regName r))))) hp

  -- (which operand is the pointer variable: the left one, else the right)
  pixMOk : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → SubIH b u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
           ∀ mr → regOf t ≡ mr → HP.maybe (HP.maybe HM.Nothing (λ r → pixTry c w r t) (regOf b)) (λ r → pixTry c w r b) mr ≡ HM.Just p →
           Ok (bits w) x p
  pixMOk w t b u x p ht hb siht sihb he (HM.Just r) er hp =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval (Bin Add t b)) he
        (et , wt) = regOfE r ht er
        r1 = trans (sym (cong (λ m → m >>= λ y → IM.eval b >>= λ z → IM.binOp Add (bits (widthOf t)) y z) et)) ea
        (tv , eb , r2) = bind-just (IM.eval b) _ r1
        ru = trans (sym wt) (widthOf-sound ht)
    in pixTryOk w r b u x p va tv hb sihb ru ex eb
         (trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ var ρ (regName r) ℤ.+ + tv)) (cong bits (widthOf-sound ht)))) hp
  pixMOk w t b u x p ht hb siht sihb he HM.Nothing er hp = pixMR w t b u x p ht hb siht he (regOf b) refl hp

  ixCnt : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → SubIH b u → IM.eval (MemE w (Bin Add t b)) ≡ just x → ∀ mk → cntOf b ≡ mk →
          HP.maybe (pixM c w t b) (λ k → ixTry c w k t) mk ≡ HM.Just p → Ok (bits w) x p
  ixCnt w t b u x p ht hb sih sihb he HM.Nothing ek hp = pixMOk w t b u x p ht hb sih sihb he (regOf t) refl hp
  ixCnt w t b u x p ht hb sih sihb he (HM.Just k) ek hp =
    let (n , kn , eb) = cntConst k hb ek
    in ixNm w t b u x p k n ht hb sih he kn eb (si k (ixSc t) (wBits w)) refl
            (subst (λ v → HP.maybe (HP.maybe (HP.maybe (ixOff c w k (wBits v) t) HM.Just (ixMuls c w k (wBits v) t)) (ixWhole c w k (wBits v) t) (si k (+ 1) (wBits w))) (ixAt c w k (wBits v) t) (si k (ixSc t) (wBits w)) ≡ HM.Just p) (widthOf-sound ht) hp)

  -- A load at a fixed address jj steps of sc past kb: element jj of the
  -- object at kb.
  cstAtL : ∀ w u x p n kb sc jj jn nm o s → n < 2 ^ bits u → IM.eval (MemE w (Const u (+ n))) ≡ just x →
           si kb sc (wBits w) ≡ HM.Just (MkIx nm o s) → jj ≡ + jn → kb ℤ.+ jj ℤ.* sc ≡ + n →
           Ok (bits u) jn (constP (+ suc j) u jj) → cstAt c w u kb sc jj (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  cstAtL w u x p n kb sc jj jn nm o s lt he eix ejn E ocj hp =
    let (oi , ni) = exAt u jn (constP (+ suc j) u jj) ocj
        ea = cong just (mod2-id (bits u) lt)
        ad = trans (cong (λ K → mod2 (bits u) (K ℤ.+ sc ℤ.* + jn)) (ixs kb sc (wBits w) nm o s eix))
               (trans (cong (λ Z → mod2 (bits u) (kb ℤ.+ Z)) (ℤP.*-comm sc (+ jn)))
                 (trans (cong (mod2 (bits u)) (subst (λ J → kb ℤ.+ J ℤ.* sc ≡ + n) ejn E)) (mod2-id (bits u) lt)))
    in subst (Ok (bits w) x) (hjust hp)
         (ixPOk2 w u kb sc nm (exactP (+ suc j) (wBits u) (constP (+ suc j) u jj)) o s x jn oi
                 (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad)
                        (trans (mem (bits w) n)
                               (just-inj (trans (sym (cong (map (λ y → mod2 (bits w) (IM.load (bits w) y))) ea)) he)))))

  cstIxL : ∀ w u x p n kb sc → n < 2 ^ bits u → IM.eval (MemE w (Const u (+ n))) ≡ just x →
           jOk (wBits u) sc kb (+ n) ≡ true → ∀ ix → si kb sc (wBits w) ≡ HM.Just ix →
           cstAt c w u kb sc (divI (subI (+ n) kb) sc) ix ≡ HM.Just p → Ok (bits w) x p
  cstIxL w u x p n kb sc lt he jc (MkIx nm o s) eix hp =
    let J = divI (subI (+ n) kb) sc
        (jr , je) = hAnd (leI (+ 0) J HP.&& ltI J (pow2 (wBits u))) (eqI (addI kb (mulI J sc)) (+ n)) jc
        (j0 , jl) = hAnd (leI (+ 0) J) (ltI J (pow2 (wBits u))) jr
        (jn , ejn , ltj , ocj) = jConst (Const u (+ n)) u J (tConst lt) j0 jl
    in cstAtL w u x p n kb sc J jn nm o s lt he eix ejn (eqIT (addI kb (mulI J sc)) (+ n) je) ocj hp

  cstBL : ∀ w u x p n → n < 2 ^ bits u → IM.eval (MemE w (Const u (+ n))) ≡ just x → ∀ (bh : IxB) → cstB c w u (+ n) bh ≡ HM.Just p → Ok (bits w) x p
  cstBL w u x p n lt he (MkIxB kb sc) hp =
    let (jc , hp1) = hifM (jOk (wBits u) sc kb (+ n)) _ p hp
        (ix , eix , hp2) = hbind (si kb sc (wBits w)) _ hp1
    in cstIxL w u x p n kb sc lt he jc ix eix hp2

  memIxOk : ∀ w a u x p → a ∶ u → IxIH a u → IM.eval (MemE w a) ≡ just x → memIx c w a ≡ HM.Just p → Ok (bits w) x p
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

  memIxNo : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → ∀ mq → memIx c w a ≡ mq →
            HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just mq ≡ HM.Just p → Ok (bits w) x p
  memIxNo w a u x p ha iha ixa he HM.Nothing  eq hp = memOld w a u x p ha iha he hp
  memIxNo w a u x p ha iha ixa he (HM.Just q) eq hp = subst (Ok (bits w) x) (hjust hp) (memIxOk w a u x q ha ixa he eq)

  memNo : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → ∀ mq → atM c w a ≡ mq →
          HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just mq ≡ HM.Just p → Ok (bits w) x p
  memNo w a u x p ha iha ixa he HM.Nothing  eq hp = memIxNo w a u x p ha iha ixa he (memIx c w a) refl hp
  memNo w a u x p ha iha ixa he (HM.Just q) eq hp = subst (Ok (bits w) x) (hjust hp) (atOk w a u x q ha he eq)

  memJ : ∀ w a u x p n → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → IM.eval a ≡ just n → ∀ mn → sy (+ n) (wBits w) ≡ mn →
         HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) mn ≡ HM.Just p → Ok (bits w) x p
  memJ w a u x p n ha iha ixa he ea HM.Nothing    e hp = memNo w a u x p ha iha ixa he (atM c w a) refl hp
  memJ w a u x p n ha iha ixa he ea (HM.Just nm) e hp =
    globAt w nm x p
      (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) (syms n (wBits w) nm e))
             (trans (mem (bits w) n)
                    (just-inj (trans (sym (cong (map (λ y → mod2 (bits w) (IM.load (bits w) y))) ea)) he))))
      hp

  memK : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → ∀ mk → cntOf a ≡ mk →
         HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w)
                  (mk HP.>>= λ k → sy k (wBits w)) ≡ HM.Just p → Ok (bits w) x p
  memK w a u x p ha iha ixa he HM.Nothing  ek hp = memNo w a u x p ha iha ixa he (atM c w a) refl hp
  memK w a u x p ha iha ixa he (HM.Just k) ek hp =
    let (n , kn , ea) = cntConst k ha ek
    in memJ w a u x p n ha iha ixa he ea (sy (+ n) (wBits w)) refl
            (subst (λ z → HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) (sy z (wBits w)) ≡ HM.Just p) kn hp)

  caseMem : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u →
            IM.eval (MemE w a) ≡ just x → prMem c w a ≡ HM.Just p → Ok (bits w) x p
  caseMem w a u x p ha iha ixa he hp = memK w a u x p ha iha ixa he (cntOf a) refl hp

  -- ---------------------------------------------------------------------------
  -- A shift by a count masked by a constant k below the width: the count is
  -- below it (c & k ≤ k; each width is a power of two)

  andCase : ∀ o b k → HP.if_then_else_ (isAnd o) (cntOf b) HM.Nothing ≡ HM.Just k → (o ≡ And) ⊗ (cntOf b ≡ HM.Just k)
  andCase And b k h = refl , h
  andCase Add b k ()
  andCase Sub b k ()
  andCase Mul b k ()
  andCase Or b k ()
  andCase Xor b k ()
  andCase UDiv b k ()
  andCase UMod b k ()
  andCase SDiv b k ()
  andCase SMod b k ()
  andCase UMulHi b k ()
  andCase SMulHi b k ()
  andCase (Fp _) b k ()

  lg : W → ℕ
  lg W1  = 0
  lg W8  = 3
  lg W16 = 4
  lg W32 = 5
  lg W64 = 6

  powW : ∀ w → bits w ≡ 2 ^ lg w
  powW W1  = refl
  powW W8  = refl
  powW W16 = refl
  powW W32 = refl
  powW W64 = refl

  andLt : ∀ w wd x n → n < bits w → mod2 wd (+ andN x n) < bits w
  andLt w wd x n h =
    subst (mod2 wd (+ andN x n) <_) (sym (powW w))
      (subst (_< 2 ^ lg w) (sym (mod2-andN wd (andN x n)))
             (andN-<ˡ (lg w) (andN x n) _ (andN-<ʳ (lg w) x n (subst (n <_) (powW w) h))))

  maskBin : ∀ d b n vc w → IM.eval b ≡ just n → IM.eval (Bin And d b) ≡ just vc → n < bits w → vc < bits w
  maskBin d b n vc w eb ev h =
    let (x , ed , r) = bind-just (IM.eval d) _ ev
    in subst (_< bits w) (just-inj (trans (sym (cong (λ m → m >>= λ y → IM.binOp And (bits (widthOf d)) x y) eb)) r))
             (andLt w (bits (widthOf d)) x n h)

  maskCnt : ∀ {e u} k vc → e ∶ u → maskOf e ≡ HM.Just k → IM.eval e ≡ just vc →
            Σ ℕ (λ n → (k ≡ + n) ⊗ (∀ w → n < bits w → vc < bits w))
  maskCnt k vc (tBin {o} {d} {b} hd hb) mk ev =
    let (oe , cb) = andCase o b k mk
        (n , kn , eb) = cntConst k hb cb
    in n , kn , λ w h → maskBin d b n vc w eb (subst (λ o2 → IM.eval (Bin o2 d b) ≡ just vc) oe ev) h
  maskCnt k vc (tConst lt) () ev
  maskCnt k vc tReg () ev
  maskCnt k vc (tMem h) () ev
  maskCnt k vc (tShift ha hc) () ev
  maskCnt k vc (tRel ha hb) () ev
  maskCnt k vc (tLogic ha hb) () ev
  maskCnt k vc (tNot ha) () ev
  maskCnt k vc (tUn ha) () ev
  maskCnt k vc (tZExt lt ha) () ev
  maskCnt k vc (tSExt lt ha) () ev
  maskCnt k vc (tTrunc lt ha) () ev
  maskCnt k vc (tSel hc ha hb) () ev
  maskCnt k vc tUnk () ev

  -- (the shift by a printed count of value vc)
  varAt : ∀ o w va vc pa B y p → Ok (bits w) va pa → CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + vc → vc < bits w →
          shiftB (+ suc j) o (wBits w) B pa ≡ HM.Just p → Ok (bits w) (IM.shOp o (bits w) va vc) p
  varAt Shl W1 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W1)) (sym (shlV (bits W1) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W1) va pa vc B y (≤ᵇ⇒≤ 1 32 tt) h eB nB o)
  varAt Shl W8 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W8)) (sym (shlV (bits W8) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W8) va pa vc B y (≤ᵇ⇒≤ 8 32 tt) h eB nB o)
  varAt Shl W16 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W16)) (sym (shlV (bits W16) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W16) va pa vc B y (≤ᵇ⇒≤ 16 32 tt) h eB nB o)
  varAt Shl W32 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W32)) (sym (shlV (bits W32) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W32) va pa vc B y (≤ᵇ⇒≤ 32 32 tt) h eB nB o)
  varAt Shl W64 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W64)) (sym (shlV (bits W64) va vc h)) (hjust hp) (ModU.shl-okB 64 pT64 (false , 63 , refl) (bits W64) va pa vc B y (≤ᵇ⇒≤ 64 64 tt) h eB nB o)
  varAt Shr W1 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W1)) (sym (shrV (bits W1) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W1) va _ vc B y (≤ᵇ⇒≤ 1 32 tt) h eB nB (exact-ok j1 0 va pa o))
  varAt Shr W8 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W8)) (sym (shrV (bits W8) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W8) va _ vc B y (≤ᵇ⇒≤ 8 32 tt) h eB nB (exact-ok j1 7 va pa o))
  varAt Shr W16 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W16)) (sym (shrV (bits W16) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W16) va _ vc B y (≤ᵇ⇒≤ 16 32 tt) h eB nB (exact-ok j1 15 va pa o))
  varAt Shr W32 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W32)) (sym (shrV (bits W32) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W32) va _ vc B y (≤ᵇ⇒≤ 32 32 tt) h eB nB (exact-ok j1 31 va pa o))
  varAt Shr W64 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W64)) (sym (shrV (bits W64) va vc h)) (hjust hp) (ModU.shr-okB 64 pT64 (false , 63 , refl) (bits W64) va _ vc B y (≤ᵇ⇒≤ 64 64 tt) h eB nB (exact-ok j1 63 va pa o))
  varAt Sar W1  va vc pa B y p o eB nB h ()
  varAt Sar W8 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W8)) (sym (sarV (bits W8) va vc h)) (hjust hp) (sar-okB 7 va pa vc B y h eB nB o)
  varAt Sar W16 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W16)) (sym (sarV (bits W16) va vc h)) (hjust hp) (sar-okB 15 va pa vc B y h eB nB o)
  varAt Sar W32 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W32)) (sym (sarV (bits W32) va vc h)) (hjust hp) (sar-okB 31 va pa vc B y h eB nB o)
  varAt Sar W64 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W64)) (sym (sarV (bits W64) va vc h)) (hjust hp) (sar-okB 63 va pa vc B y h eB nB o)

  caseShiftV : ∀ o a e w x p k → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → maskOf e ≡ HM.Just k →
               (prE c a HP.>>= λ pa → prE c e HP.>>= λ pc → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k pc pa) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftV o a e w x p k ha {u} hc iha ihe he mk hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
        (va , ea , r1) = bind-just (IM.eval a) _ he
        (vc , ec , ex) = map-just (IM.shOp o (bits w) va) (IM.eval e)
                                  (subst (λ u2 → map (IM.shOp o (bits u2) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)
        (n , kn , bnd) = maskCnt k vc hc mk ec
        q3 = subst (λ kk → shiftVP (+ suc j) o (wBits w) (wBits u) kk pc pa ≡ HM.Just p) kn
               (subst (λ u2 → shiftVP (+ suc j) o (wBits w) (wBits u2) k pc pa ≡ HM.Just p) (widthOf-sound hc)
                 (subst (λ u2 → shiftVP (+ suc j) o (wBits u2) (wBits (widthOf e)) k pc pa ≡ HM.Just p) (widthOf-sound ha) q2))
        (b , xp) = hifM (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits w)) _ p q3
        xc = exAt u vc pc (ihe vc pc ec epc)
    in subst (λ y → Ok (bits w) y p) ex
             (varAt o w va vc pa (pe (exactP (+ suc j) (wBits u) pc)) (Ok.okX (proj₁ xc)) p (iha va pa ea epa) (Ok.okEv (proj₁ xc))
                    (trans (cong (λ U → num U (Ok.okX (proj₁ xc))) (Ok.okTy (proj₁ xc))) (proj₂ xc))
                    (bnd w (cnt< w n b)) xp)

  -- (a shift a helper prints: the IR's shift, cut to the width it is below)
  shKeq : ∀ o W x y → shvOf (shKC o) W x y ≡ IM.shOp o W x y
  shKeq Shl W x y = refl
  shKeq Shr W x y = refl
  shKeq Sar W x y = refl

  shvCase : ∀ o a e w x p pa pc → a ∶ w → ∀ {u} → e ∶ u →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
            IM.eval (Shift o a e) ≡ just x → prE c a ≡ HM.Just pa → prE c e ≡ HM.Just pc →
            shvQ (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) pa pc ≡ p → Ok (bits w) x p
  shvCase o a e w x p pa pc ha {u} hc iha ihe he epa epc hs =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (vc , ec , ex) = map-just (IM.shOp o (bits w) va) (IM.eval e)
                                  (subst (λ u2 → map (IM.shOp o (bits u2) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)
    in subst₂ (Ok (bits w))
              (trans (cong (λ v → mod2 (bits w) (+ v)) (shKeq o (bits w) va vc))
                     (trans (cong (λ v → mod2 (bits w) (+ v)) ex) (mod2-id (bits w) (range M (tShift {o} {a} {e} {w} ha hc) he))))
              (subst₂ (λ U V → shvQ (+ suc j) o (wBits U) (wBits V) pa pc ≡ p) (widthOf-sound ha) (widthOf-sound hc) hs)
              (shvQW j1 o w u va vc pa pc (iha va pa ea epa) (ihe vc pc ec epc) (range M ha ea))

  caseShiftR : ∀ o a e w x p k pa pc → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → maskOf e ≡ HM.Just k → prE c a ≡ HM.Just pa → prE c e ≡ HM.Just pc →
               ∀ r → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k pc pa ≡ r →
               HP.maybe (HM.Just (shvQ (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) pa pc)) HM.Just r ≡ HM.Just p → Ok (bits w) x p
  caseShiftR o a e w x p k pa pc ha hc iha ihe he mk epa epc (HM.Just p2) er q =
    caseShiftV o a e w x p k ha hc iha ihe he mk
      (trans (cong (λ m → m HP.>>= λ qa → prE c e HP.>>= λ qc → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k qc qa) epa)
             (trans (cong (λ m → m HP.>>= λ qc → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k qc pa) epc)
                    (trans er q)))
  caseShiftR o a e w x p k pa pc ha hc iha ihe he mk epa epc HM.Nothing er q =
    shvCase o a e w x p pa pc ha hc iha ihe he epa epc (hjust q)

  caseShiftM : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → ∀ mm → maskOf e ≡ mm →
               shiftE (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) HM.Nothing mm (prE c a) (prE c e) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftM o a e w x p ha hc iha ihe he (HM.Just k) mk hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
    in caseShiftR o a e w x p k pa pc ha hc iha ihe he mk epa epc
                  (shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k pc pa) refl q2
  caseShiftM o a e w x p ha hc iha ihe he HM.Nothing mk hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
    in shvCase o a e w x p pa pc ha hc iha ihe he epa epc (hjust q2)

  caseShiftKR : ∀ o a e w x p k pa → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → cntOf e ≡ HM.Just k → prE c a ≡ HM.Just pa →
               ∀ r → shiftP (+ suc j) o (wBits (widthOf a)) k pa ≡ r →
               HP.maybe (prE c e HP.>>= λ pc → HM.Just (shvQ (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) pa pc)) HM.Just r ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftKR o a e w x p k pa ha hc iha ihe he ek epa HM.Nothing er q =
    let (pc , epc , q2) = hbind (prE c e) _ q
    in shvCase o a e w x p pa pc ha hc iha ihe he epa epc (hjust q2)
  caseShiftKR o a e w x p k pa ha hc iha ihe he ek epa (HM.Just p2) er q0 =
    let q2 = trans er q0
        (n , kn , ec) = cntConst k hc ek
        (va , ea , r1) = bind-just (IM.eval a) _ he
    in subst (λ y → Ok (bits w) y p)
             (just-inj (trans (sym (cong (map (IM.shOp o (bits w) va)) ec))
                              (subst (λ u → map (IM.shOp o (bits u) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)))
             (shiftAt o w n va pa p (iha va pa ea epa)
                      (subst (λ u → shiftP (+ suc j) o (wBits u) (+ n) pa ≡ HM.Just p) (widthOf-sound ha)
                             (subst (λ kk → shiftP (+ suc j) o (wBits (widthOf a)) kk pa ≡ HM.Just p) kn q2)))

  caseShiftK : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → ∀ mk → cntOf e ≡ mk →
               shiftE (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) mk (maskOf e) (prE c a) (prE c e) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftK o a e w x p ha hc iha ihe he HM.Nothing ek hp = caseShiftM o a e w x p ha hc iha ihe he (maskOf e) refl hp
  caseShiftK o a e w x p ha hc iha ihe he (HM.Just k) ek hp =
    let (pa , epa , q2) = hbind (prE c a) _ hp
    in caseShiftKR o a e w x p k pa ha hc iha ihe he ek epa (shiftP (+ suc j) o (wBits (widthOf a)) k pa) refl q2


  caseShift : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
              (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
              (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
              IM.eval (Shift o a e) ≡ just x → prE c (Shift o a e) ≡ HM.Just p → Ok (bits w) x p
  caseShift o a e w x p ha hc iha ihe he hp = caseShiftK o a e w x p ha hc iha ihe he (cntOf e) refl hp


  -- ---------------------------------------------------------------------------
  -- The printer is right

  subIH : ∀ {t u} → t ∶ u → SubIH t u
  andIH : ∀ {a u} → a ∶ u → AndIH a u
  ixIH : ∀ {a u} → a ∶ u → IxIH a u

  prD-ok : ∀ {e w} → e ∶ w → IHD e w
  prD-ok (tConst {w} {n} lt) m le x p he hp = trunc-ok (caseConst w n x p lt he hp) (suc m) le
  prD-ok (tReg {MkReg nm w}) m le x p he hp =
    trunc-ok (orE (fltE c (RegE (MkReg nm w))) _ p (fltOk (RegE (MkReg nm w)) w x p tReg he) (caseReg nm w x p he) hp) (suc m) le
  prD-ok (tMem {w} {a} {u} h) m le x p he hp =
    trunc-ok (orE (fltE c (MemE w a)) _ p (fltOk (MemE w a) w x p (tMem h) he) (caseMem w a u x p h (full h (prD-ok h)) (ixIH h) he) hp) (suc m) le
  prD-ok (tBin {o} {a} {b} {w} ha hb) m le x p he hp =
    orE (fltE c (Bin o a b)) _ p (λ h → trunc-ok (fltOk (Bin o a b) w x p (tBin ha hb) he h) (suc m) le)
      (caseBin o a b w m x p ha hb le (prD-ok ha) (prD-ok hb) (andIH ha) he) hp
  prD-ok (tShift {o} {a} {e} {w} ha hc) m le x p he hp = trunc-ok (caseShift o a e w x p ha hc (full ha (prD-ok ha)) (full hc (prD-ok hc)) he hp) (suc m) le
  prD-ok (tRel {o} {a} {b} {w} ha hb) m le x p he hp =
    trunc-ok (orE (fltE c (Rel o a b)) _ p (fltOk (Rel o a b) W1 x p (tRel ha hb) he) (caseRel o a b w x p ha hb (full ha (prD-ok ha)) (full hb (prD-ok hb)) he) hp) (suc m) le
  prD-ok (tLogic {LAnd} {a} {b} ha hb) m le x p he hp = trunc-ok (caseAnd a b x p ha hb (full ha (prD-ok ha)) (full hb (prD-ok hb)) he hp) (suc m) le
  prD-ok (tLogic {LOr} {a} {b} ha hb) m le x p he hp = trunc-ok (caseOr a b x p ha hb (full ha (prD-ok ha)) (full hb (prD-ok hb)) he hp) (suc m) le
  prD-ok (tNot {a} ha) m le x p he hp = trunc-ok (caseNot a x p ha (full ha (prD-ok ha)) he hp) (suc m) le
  prD-ok (tUn {Neg} {a} {w} ha) m le x p he hp = caseNeg a w m x p ha le (prD-ok ha) he hp
  prD-ok (tUn {Inv} {a} {w} ha) m le x p he hp = caseInv a w m x p ha le (prD-ok ha) he hp
  prD-ok (tUn {Popcnt} {a} {w} ha) m le x p he hp =
    trunc-ok (caseBitG CPop popcnt popcnt-≤ (λ n e → refl) (λ n e → refl) Popcnt a (widthOf a) w x p (λ n v → refl)
                       (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {Ctz} {a} {w} ha) m le x p he hp =
    trunc-ok (caseBitG CCtz ctz ctz-≤ (λ n e → refl) (λ n e → refl) Ctz a (widthOf a) w x p (λ n v → refl)
                       (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {Clz} {a} {w} ha) m le x p he hp =
    trunc-ok (caseBitG CClz clz clz-≤ (λ n e → refl) (λ n e → refl) Clz a (widthOf a) w x p (λ n v → refl)
                       (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {Sat32} {a} {w} ha) m le x p he hp = trunc-ok (caseSat a (widthOf a) w x p (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {FpTo f} {a} {w} ha) m le x p he hp = trunc-ok (fltOk (Un (FpTo f) a) w x p (tUn ha) he hp) (suc m) le
  prD-ok (tZExt {w} {v} {a} lt ha) m le x p he hp = caseZExt v w a m x p lt ha le (prD-ok ha) (full ha (prD-ok ha)) he hp
  prD-ok (tSExt {w} {v} {a} lt ha) m le x p he hp = caseSExt v w a m x p ha le (prD-ok ha) (full ha (prD-ok ha)) he hp
  prD-ok (tTrunc {w} {v} {a} lt ha) m le x p he hp =
    orE (fltE c (Trunc w a)) _ p (λ h → trunc-ok (fltOk (Trunc w a) w x p (tTrunc lt ha) he h) (suc m) le)
      (caseTrunc v w a m x p lt ha le (prD-ok ha) he) hp
  prD-ok (tSel {x0} {a} {b} {w} hc ha hb) m le x p he hp = caseSel x0 a b w m x p hc ha hb le (full hc (prD-ok hc)) (prD-ok ha) (prD-ok hb) he hp
  prD-ok tUnk m le x p () hp

  subIH hh@(tBin hx hb) = full hh (prD-ok hh) , full hx (prD-ok hx)
  subIH hh@(tConst lt) = full hh (prD-ok hh)
  subIH hh@(tReg) = full hh (prD-ok hh)
  subIH hh@(tMem h) = full hh (prD-ok hh)
  subIH hh@(tShift ha hc) = full hh (prD-ok hh) , full ha (prD-ok ha)
  subIH hh@(tRel ha hb) = full hh (prD-ok hh)
  subIH hh@(tLogic ha hb) = full hh (prD-ok hh)
  subIH hh@(tNot ha) = full hh (prD-ok hh)
  subIH hh@(tUn ha) = full hh (prD-ok hh)
  subIH hh@(tZExt lt ha) = full hh (prD-ok hh)
  subIH hh@(tSExt lt ha) = full hh (prD-ok hh)
  subIH hh@(tTrunc lt ha) = full hh (prD-ok hh)
  subIH hh@(tSel hc ha hb) = full hh (prD-ok hh)
  subIH hh@(tUnk) = full hh (prD-ok hh)

  ixIH (tBin ht hb) = subIH ht , subIH hb
  ixIH (tConst lt) = tt
  ixIH (tReg) = tt
  ixIH (tMem h) = tt
  ixIH (tShift ha hc) = tt
  ixIH (tRel ha hb) = tt
  ixIH (tLogic ha hb) = tt
  ixIH (tNot ha) = tt
  ixIH (tUn ha) = tt
  ixIH (tZExt lt ha) = tt
  ixIH (tSExt lt ha) = tt
  ixIH (tTrunc lt ha) = tt
  ixIH (tSel hc ha hb) = tt
  ixIH (tUnk) = tt

  andIH (tBin hx hb) = prD-ok hx
  andIH (tConst lt) = tt
  andIH (tReg) = tt
  andIH (tMem h) = tt
  andIH (tShift ha hc) = tt
  andIH (tRel ha hb) = tt
  andIH (tLogic ha hb) = tt
  andIH (tNot ha) = tt
  andIH (tUn ha) = tt
  andIH (tZExt lt ha) = tt
  andIH (tSExt lt ha) = tt
  andIH (tTrunc lt ha) = tt
  andIH (tSel hc ha hb) = tt
  andIH (tUnk) = tt

  -- All of its bits: x itself
  prE-ok : ∀ {e w} → e ∶ w → ∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits w) x p
  prE-ok h = full h (prD-ok h)

  prE-static : ∀ {e w} p → e ∶ w → prE c e ≡ HM.Just p → Static p
  prE-static {e} p h hp = prD-static h (wB e) (wPosS (widthOf e)) p hp

  -- ---------------------------------------------------------------------------
  -- What a pointer variable is given: the address the expression is

  -- (an offset one back of all the addresses is the same)
  dropM : ∀ w z → mod2 w (z ℤ.- + modulus w) ≡ mod2 w z
  dropM w z = trans (cong (λ v → mod2 w (z ℤ.+ v)) (sym (ℤP.-1*i≡-i (+ modulus w)))) (%ℕ-+ℤkd z (ℤ.- + 1) (modulus w) ⦃ m^n≢0 2 w ⦄)

  pw2 : ∀ w → pow2 (wBits w) ≡ + modulus (bits w)
  pw2 W1  = refl
  pw2 W8  = refl
  pw2 W16 = refl
  pw2 W32 = refl
  pw2 W64 = refl

  normB : ∀ w z k (b : Bool) → mod2 (bits w) (z ℤ.+ (HP.if b then subI k (pow2 (wBits w)) else k)) ≡ mod2 (bits w) (z ℤ.+ k)
  normB w z k false = refl
  normB w z k true  =
    trans (cong (λ v → mod2 (bits w) (z ℤ.+ (k ℤ.- v))) (pw2 w))
          (trans (cong (mod2 (bits w)) (sym (ℤP.+-assoc z k (ℤ.- + modulus (bits w))))) (dropM (bits w) (z ℤ.+ k)))

  eq0 : ∀ z → eqI z (+ 0) ≡ true → z ≡ + 0
  eq0 (+ zero)  e = refl
  eq0 (+ suc m) ()
  eq0 -[1+ m ]  ()

  andIf : ∀ {A : Set} (b1 b2 : Bool) {X : HM.Maybe A} {q : A} → (HP.if (b1 HP.&& b2) then X else HM.Nothing) ≡ HM.Just q → (b2 ≡ true) ⊗ (X ≡ HM.Just q)
  andIf true  true  e = refl , e
  andIf true  false ()
  andIf false b2    ()

  -- (whole elements on)
  stepJOk : ∀ q aw k sz pe → stepJ q aw k sz ≡ HM.Just pe → (pe ≡ PStep q aw (divI k sz) sz) ⊗ (divI k sz ℤ.* sz ≡ k)
  stepJOk q aw k sz pe e =
    let (m0 , e2) = andIf (ltI (+ 0) sz) (eqI (modI k sz) (+ 0)) e
    in sym (hjust e2) , trans (ℤP.*-comm (divI k sz) sz) (sym (ℤP.i-j≡0⇒i≡j k (sz ℤ.* divI k sz) (eq0 (modI k sz) m0)))

  -- (the size of p's elements)
  stepE : ∀ nm w k x pe → x ≡ mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ k) → ∀ (ms : HM.Maybe ℤ) →
          HP.maybe HM.Nothing (stepJ nm (wBits w) (normOff (wBits w) k)) ms ≡ HM.Just pe → CS.evalP pe ≡ just x
  stepE nm w k x pe X HM.Nothing ()
  stepE nm w k x pe X (HM.Just sz) hp =
    let (epe , dk) = stepJOk nm (wBits w) (normOff (wBits w) k) sz pe hp
    in trans (cong (λ q → CS.evalP q) epe)
             (cong just (sym (trans X (trans (cong (λ B → mod2 B (+ var ρ nm ℤ.+ k)) (wAbs w))
                  (sym (trans (cong (λ B → mod2 B (+ var ρ nm ℤ.+ divI (normOff (wBits w) k) sz ℤ.* sz)) (wAbs w))
                              (trans (cong (λ K → mod2 (bits w) (+ var ρ nm ℤ.+ K)) dk)
                                     (normB w (+ var ρ nm) k (leI (pow2 (subI (wBits w) (+ 1))) k)))))))))

  stepOk : ∀ p r k x pe → x ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ k) → ∀ (b : Bool) → eqI k (+ 0) ≡ b →
           (HP.if b then HM.Just (PVar (regName r))
            else HP.maybe HM.Nothing (stepJ (regName r) (wBits (regW r)) (normOff (wBits (regW r)) k)) (elm p)) ≡ HM.Just pe →
           CS.evalP pe ≡ just x
  stepOk p (MkReg nm w) k x pe X true eb hp =
    trans (cong (λ q → CS.evalP q) (sym (hjust hp)))
          (cong just (sym (trans X (trans (cong (λ K → mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ K)) (eq0 k eb))
                                          (sym (regAddr nm w (var ρ nm) (cong just (sym (regs (MkReg nm w))))))))))
  stepOk p (MkReg nm w) k x pe X false eb hp = stepE nm w k x pe X (elm p) hp


  -- (else the number, converted)
  castOk : ∀ {e w} p → e ∶ w → ∀ x pq → IM.eval e ≡ just x → castPE c p e ≡ HM.Just pq → CS.evalP pq ≡ just x
  castOk {e} {w} p h x pq ex hp =
    let (a , ea , hp2) = hbind (prE c e) _ hp
        o = subst (λ v → Ok (bits v) x a) (sym (widthOf-sound h)) (prE-ok h x a ex ea)
        (oi , ni) = exAt (widthOf e) x a o
        nx = trans (cong (λ T → num T (Ok.okX oi)) (Ok.okTy oi)) ni
        lt = subst (λ v → x < 2 ^ bits v) (sym (widthOf-sound h)) (range M h ex)
    in trans (cong (λ q → CS.evalP q) (sym (hjust hp2)))
             (trans (cong (λ m → m >>= λ v → just (mod2 ℤ.∣ wBits (widthOf e) ∣ (num (CS.tyOf (pe (exactP (+ suc j) (wBits (widthOf e)) a))) v))) (Ok.okEv oi))
                    (cong just (trans (cong₂ mod2 (wAbs (widthOf e)) nx) (mod2-id (bits (widthOf e)) lt))))

  ptrSm : ∀ {e w} p → e ∶ w → ∀ x pe → IM.eval e ≡ just x → ∀ r → ptrReg e ≡ HM.Just r → ∀ (b : Bool) (ms : HM.Maybe PE) → stepP c p r (ptrOff e) ≡ ms →
         HP.maybe (castPE c p e) HM.Just (HP.if b then ms else HM.Nothing) ≡ HM.Just pe → CS.evalP pe ≡ just x
  ptrSm p h x pe ex r er false ms es hp = castOk p h x pe ex hp
  ptrSm p h x pe ex r er true HM.Nothing es hp = castOk p h x pe ex hp
  ptrSm {e} p h x pe ex r er true (HM.Just q) es hp =
    trans (cong (λ z → CS.evalP z) (sym (hjust hp)))
          (stepOk p r (ptrOff e) x q (addrR r h er x ex) (eqI (ptrOff e) (+ 0)) refl es)

  ptrOk : ∀ {e w} p → e ∶ w → ∀ x pe → IM.eval e ≡ just x → ∀ (mr : HM.Maybe Reg) → ptrReg e ≡ mr →
          HP.maybe (castPE c p e) HM.Just (mr HP.>>= λ q → HP.if same p (regName q) then stepP c p q (ptrOff e) else HM.Nothing) ≡ HM.Just pe →
          CS.evalP pe ≡ just x
  ptrOk p h x pe ex HM.Nothing er hp = castOk p h x pe ex hp
  ptrOk {e} p h x pe ex (HM.Just r) er hp = ptrSm p h x pe ex r er (same p (regName r)) (stepP c p r (ptrOff e)) refl hp


  -- So what a pointer variable is given gives the expression's address.
  prP-ok : ∀ {e w} p → e ∶ w → ∀ x pe → IM.eval e ≡ just x → prP c p e ≡ HM.Just pe → CS.evalP pe ≡ just x
  prP-ok {e} p h x pe ex hp = ptrOk p h x pe ex (ptrReg e) refl hp
