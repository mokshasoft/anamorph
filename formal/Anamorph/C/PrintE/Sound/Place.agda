-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The places the expression printer prints (plan 0.16, section 4, C6c): a
-- load PrintE prints (prMem) of an address the IR evaluates to y is, as a
-- place (Anamorph.C.Place), at y, of a type of the load's bits. Mem's
-- generic loads, at this conclusion: a store to the place stores where
-- the IR stores (Anamorph.C.PrintS.Store).
module Anamorph.C.PrintE.Sound.Place where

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
open import Anamorph.C.Syntax using (ELoad; CUop; CClz; CCtz; CPop; CE; PE; PVar; PStep; PCast; ELit; EGlob; EPAt; EPIx; EIx; AtS; CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CEq; CNe; CLt; CGt; CLe; CGe; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; CDiv; CMod; EBin; EUn; ECast; ESel)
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
open import Anamorph.C.PrintE.Sound.Mem using (module Mem)
open import Anamorph.C.PrintE.Sound.Top using (module Top)
open import Anamorph.C.Place using (placeIn)

module Place (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool) (sy : ℤ → ℤ → HM.Maybe HP.String) (isPtr : HP.String → Bool)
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
  open Mem M j ρ sg sy isPtr sa sas si sis same elm pty vw j6 j31 regs mem syms ixs fl flts ixb using (module MemG; wAbs; adCong; idxOk)
  open Top M j ρ sg sy isPtr sa sas si sis same elm pty vw j6 j31 regs mem syms ixs fl flts ixb using (prE-ok; ixIH)

  -- p is printed for a w-bit access at va: as a place, it is at va, of a
  -- type of w bits.
  PlG : W → ℕ → P → Set
  PlG w va p = Σ CTy (λ t → placeIn (suc j) ρ (pe p) ≡ just (va , t) ⊗ tbits t ≡ wBits w)

  -- (a load of the address's exact value, of 8 bits or more)
  pLoadB : ∀ w u va pa p → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) → ∀ b → eqI (wBits w) (+ 1) ≡ b →
           (HP.if b then HM.Nothing else HM.Just (MkP (ELoad (Ty false (wBits w)) (pe (exactP (+ suc j) (wBits u) pa)))
                                                    (promote (+ suc j) (Ty false (wBits w))) false (wBits w))) ≡ HM.Just p → PlG w va p
  pLoadB w u va pa p xa false eb hp =
    subst (PlG w va) (hjust hp)
      (Ty false (wBits w) , cong (λ m → m >>= λ x → just (x , Ty false (wBits w))) (exEv (exactP (+ suc j) (wBits u) pa) xa) , refl)
  pLoadB w u va pa p xa true eb ()

  pLoad : ∀ w u va pa p → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → PlG w va p
  pLoad w u va pa p xa hp = pLoadB w u va pa p xa (eqI (wBits w) (+ 1)) refl hp

  -- (an object by its name, of either sign)
  gPl : ∀ w nm va n → addr ρ nm ≡ va → n ≡ wBits w → ∀ (b1 b2 : Bool) X Y →
        PlG w va (HP.if b1 then MkP (EGlob nm (Ty true n)) X true (wBits w) else MkP (EGlob nm (Ty b2 n)) Y false (wBits w))
  gPl w nm va n A nw true  b2 X Y = Ty true n , cong (λ z → just (z , Ty true n)) A , nw
  gPl w nm va n A nw false b2 X Y = Ty b2 n , cong (λ z → just (z , Ty b2 n)) A , nw

  pGlob : ∀ w nm va p → addr ρ nm ≡ va → globM c nm w ≡ HM.Just p → PlG w va p
  pGlob W1  nm va p A ()
  pGlob W8  nm va p A hp = subst (PlG W8 va) (hjust hp) (gPl W8 nm va (+ 8) A refl (sg nm HP.&& true) (sg nm) _ _)
  pGlob W16 nm va p A hp = subst (PlG W16 va) (hjust hp) (gPl W16 nm va (+ 16) A refl (sg nm HP.&& true) (sg nm) _ _)
  pGlob W32 nm va p A hp = subst (PlG W32 va) (hjust hp) (gPl W32 nm va (+ 32) A refl (sg nm HP.&& true) (sg nm) _ _)
  pGlob W64 nm va p A hp = subst (PlG W64 va) (hjust hp) (gPl W64 nm va (+ 64) A refl (sg nm HP.&& true) (sg nm) _ _)

  -- (what a pointer variable points at, at an offset)
  aPl : ∀ w nm aw o s va → va ≡ mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ o) → ∀ (b : Bool) X Y →
        PlG w va (HP.if b then MkP (EPAt nm aw o s (Ty true (wBits w))) X true (wBits w)
                  else MkP (EPAt nm aw o s (Ty false (wBits w))) Y false (wBits w))
  aPl w nm aw o s va A true  X Y = Ty true (wBits w) , cong (λ z → just (z , Ty true (wBits w))) (sym A) , refl
  aPl w nm aw o s va A false X Y = Ty false (wBits w) , cong (λ z → just (z , Ty false (wBits w))) (sym A) , refl

  pAt : ∀ w r o s va → va ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o) → PlG w va (atP c r o s w)
  pAt w r o s va A = aPl w (regName r) (wBits (regW r)) o s va A (sas (regName r) o (wBits w)) _ _

  -- (an element of an object by its name: the index printed, its low bits
  -- the index's, scaled)
  iPl : ∀ w nm aw e sc o s va t → CS.eval e ≡ just t → mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf e) t) ≡ va →
        ∀ (b : Bool) X Y →
        PlG w va (HP.if b then MkP (EIx nm aw e sc o s (Ty true (wBits w))) X true (wBits w)
                  else MkP (EIx nm aw e sc o s (Ty false (wBits w))) Y false (wBits w))
  iPl w nm aw e sc o s va t ev ad true  X Y =
    Ty true (wBits w) , trans (cong (λ m → m >>= λ x → just (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf e) x) , Ty true (wBits w))) ev)
                              (cong (λ z → just (z , Ty true (wBits w))) ad) , refl
  iPl w nm aw e sc o s va t ev ad false X Y =
    Ty false (wBits w) , trans (cong (λ m → m >>= λ x → just (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf e) x) , Ty false (wBits w))) ev)
                               (cong (λ z → just (z , Ty false (wBits w))) ad) , refl

  pIx : ∀ w u k sc nm i o s va xv → Ok (bits u) xv i → mod2 (bits u) ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* + xv) ≡ va →
        PlG w va (ixP c w k (wBits u) sc nm i o s)
  pIx w u k sc nm i o s va xv oi ad =
    let oq = idxOk u xv i oi
        A = + addr ρ nm ℤ.+ o
        e = pe (ixIdx (+ suc j) (wBits u) i)
    in iPl w nm (wBits u) e sc o s va (Ok.okX oq) (Ok.okEv oq)
         (trans (cong (λ B → mod2 B (A ℤ.+ sc ℤ.* num (CS.tyOf e) (Ok.okX oq))) (wAbs u))
           (trans (cong (λ T → mod2 (bits u) (A ℤ.+ sc ℤ.* num T (Ok.okX oq))) (Ok.okTy oq))
             (trans (adCong (bits u) A sc _ xv (Ok.okLow oq)) ad)))
         (sis k sc (wBits w)) _ _

  -- (an element through a pointer variable)
  xPl : ∀ w nm aw e sc va t → CS.eval e ≡ just t → mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf e) t) ≡ va →
        ∀ (b : Bool) X Y →
        PlG w va (HP.if b then MkP (EPIx nm aw e sc (Ty true (wBits w))) X true (wBits w)
                  else MkP (EPIx nm aw e sc (Ty false (wBits w))) Y false (wBits w))
  xPl w nm aw e sc va t ev ad true  X Y =
    Ty true (wBits w) , trans (cong (λ m → m >>= λ x → just (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf e) x) , Ty true (wBits w))) ev)
                              (cong (λ z → just (z , Ty true (wBits w))) ad) , refl
  xPl w nm aw e sc va t ev ad false X Y =
    Ty false (wBits w) , trans (cong (λ m → m >>= λ x → just (mod2 ℤ.∣ aw ∣ (+ var ρ nm ℤ.+ sc ℤ.* num (CS.tyOf e) x) , Ty false (wBits w))) ev)
                               (cong (λ z → just (z , Ty false (wBits w))) ad) , refl

  pPix : ∀ w r sc i va xv → Ok (bits (regW r)) xv i → mod2 (bits (regW r)) (+ var ρ (regName r) ℤ.+ sc ℤ.* + xv) ≡ va →
         PlG w va (pixP c r w sc i)
  pPix w r sc i va xv oi ad =
    let oq = idxOk (regW r) xv i oi
        V = + var ρ (regName r)
        e = pe (ixIdx (+ suc j) (wBits (regW r)) i)
    in xPl w (regName r) (wBits (regW r)) e sc va (Ok.okX oq) (Ok.okEv oq)
         (trans (cong (λ B → mod2 B (V ℤ.+ sc ℤ.* num (CS.tyOf e) (Ok.okX oq))) (wAbs (regW r)))
           (trans (cong (λ T → mod2 (bits (regW r)) (V ℤ.+ sc ℤ.* num T (Ok.okX oq))) (Ok.okTy oq))
             (trans (adCong (bits (regW r)) V sc _ xv (Ok.okLow oq)) ad)))
         (sas (regName r) (+ 0) (wBits w)) _ _

  module MP = MemG PlG pLoad pGlob pAt pIx pPix

  -- A load PrintE prints, of an address the IR evaluates to y: as a place,
  -- at y, of the load's bits.
  place-ok : ∀ {a u} w → a ∶ u → ∀ y p → IM.eval a ≡ just y → prMem c w a ≡ HM.Just p → PlG w y p
  place-ok {a} {u} w h y p ea hp = MP.caseMem w a u y p h (prE-ok h) (ixIH h) ea hp
