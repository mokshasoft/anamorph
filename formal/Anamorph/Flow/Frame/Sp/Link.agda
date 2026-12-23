-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's first step, for the whole program (plan 0.16, section 3, the
-- whole program, item 3): each function's stack pointer updates dropped and
-- its frame addresses written sp0 + k where the check passes, else the
-- function as it was. A call from a rewritten function says its depth
-- (`@sp`), so the callee in the output starts from the input callee's very
-- state (the call rule's base is sp0 plus the depth); what a call gives
-- back is put together name by name, its clobbers and returns the input's,
-- the rest the caller's own (Sem.CallDep). At a jump out of a rewritten
-- function the stack pointer is at the entry's depth (the check), so the
-- two states agree on every machine register: on what overlaps the stack
-- pointer by a law of the register file (a state is its registers' bits).
module Anamorph.Flow.Frame.Sp.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; _<_; _≤_; _^_; _<ᵇ_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (Maybe; just; _>>=_)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar)
import Haskell.Prim.Maybe as HM
open import Haskell.Prim.Maybe using () renaming (Maybe to Maybe′)
import Haskell.Prim.Tuple as HT
import Haskell.Prim.List as HL

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI using (mod2I)
open import Anamorph.IR.EvalI.Model using (mod2I-ok)
open import Anamorph.Word using (mod2; signed; modulus)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; mod2-mod2ℤ; mod2-signed)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ) renaming (mod2-mod2 to mod2-idem)
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcClobbers; lcOverlaps; lcParts; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (World; done; cut; St; st; regs; bytes; Floats; RegFile; module RegFile; Name; mach; Event; ECall)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Compose using (MemKept; Good; Pass)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fRet; fEnd; fOut; fCut)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Link
open import Anamorph.Flow.Sem.SameLink using (module SameLink)
open import Anamorph.Flow.Sem.Worlds using (module ProgKeep)
open import Anamorph.Flow.Sem.CallDep using (module CallDep)
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Frame.Sp hiding (sp0Name)
open import Anamorph.Flow.Frame.Sp.Sound using (module SpRels; module SpSound; el-++-l; el-++-r)
open import Anamorph.Flow.Cases.Sound.Base using (all-in; b-&&-l; b-&&-r)
open import Anamorph.Prim.Names using (lookupM; AddrMap)
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; not-T)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

module SpLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
              (progP progQ : List Func) (sc : SpCfg) (mi≡ : scMachine sc ≡ lcMachine cfg)
              (ov≡ : scOver sc ≡ lcOverlaps cfg (regName (scSp sc))) (offsOf : Func → AddrMap SpAt)
              (spEq : scSp sc ≡ pSp P)
              -- the stack pointer: a machine register every interface has
              (spMachP : regName (pSp P) ∈N lcAll cfg) (spNVP : pVirtual P (regName (pSp P)) ≡ False) where
  open RegFile RF
  open SpRels cfg RF sc
  module PP = Prog cfg F RF P E progP
  module PQ = Prog cfg F RF P E progQ
  module SL = SameLink cfg F RF P E progP progQ spMachP spNVP

  -- framePass's first step, of one function: checked and rewritten, or as it was
  spFun : Func → Func
  spFun f = HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f))

  -- -------------------------------------------------------------------------
  -- The relations

  -- at a function's entry: the same state (SameLink's), sp0 at the stack pointer
  EntryR : St → St → Set
  EntryR σ τ = SL.EqvOk σ τ × (mod2 B (regs σ sp0Name) ≡ mod2 B (regs σ spN))

  -- a call from a rewritten function: alike but for the stack pointer, and
  -- told its depth; from one as it was: the same
  CallSp : St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallSp σ gs avs τ gs′ avs′ =
    Σ ℕ (λ s0 → Σ ℤ (λ o → SpRel0 s0 o σ τ × ((gs′ ≡ gs ++ˡ (spArgR ∷ [])) × ((avs′ ≡ avs ++ˡ (depthV o ∷ [])) × (NoSp gs × SameLen gs avs)))))

  CallSm : St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallSm σ gs avs τ gs′ avs′ = SL.CallE σ gs avs τ gs′ avs′ × Ok (regs τ)

  CallR : St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallR σ gs avs τ gs′ avs′ = CallSp σ gs avs τ gs′ avs′ ⊎ CallSm σ gs avs τ gs′ avs′

  -- after a call: each name the two callers agreed on, the two agree on;
  -- the stack pointer and sp0 kept
  AfterR : Conv → St → St → St → St → Set
  AfterR c σ τ σ′ τ′ =
    (∀ n → regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ′ n)
    × ((regs σ′ spN ≡ regs σ spN) × ((regs τ′ spN ≡ regs τ spN) × ((regs τ′ sp0Name ≡ regs τ sp0Name)
    × (SameMem σ′ τ′ × (Ok (regs σ′) × Ok (regs τ′))))))

  open Link cfg F RF P E progP progQ CallR EntryR SL.OutE SL.RetE SL.RetFE AfterR public hiding (module PP; module PQ)

  -- as the passes compose (Sem.Compose): a caller related to itself
  -- (the program calling itself as it was); memory after a call the same
  callR-refl : ∀ σ gs avs → Ok (regs σ) → CallR σ gs avs σ gs avs
  callR-refl σ gs avs o = inj₂ (SL.callE-refl σ gs avs , o)

  memR : MemKept AfterR
  memR a = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ a))))

  -- -------------------------------------------------------------------------
  -- Lemmas of no premise

  nw : spN ≡ regName (pSp P)
  nw = cong regName spEq

  bw : B ≡ PP.spW
  bw = cong (λ r → bits (regW r)) spEq

  toP : ∀ {x y : ℤ} → mod2 B x ≡ mod2 B y → mod2 PP.spW x ≡ mod2 PP.spW y
  toP {x} {y} h = subst (λ w → mod2 w x ≡ mod2 w y) bw h

  fromP : ∀ {x y : ℤ} → mod2 PP.spW x ≡ mod2 PP.spW y → mod2 B x ≡ mod2 B y
  fromP {x} {y} h = subst (λ w → mod2 w x ≡ mod2 w y) (sym bw) h

  spOfN : ∀ σ → regs σ spN ≡ PP.spOf σ
  spOfN σ = cong (regs σ) nw

  tf : ∀ {b : Bool} → b ≡ True → b ≡ False → ⊥
  tf refl ()

  -- the arguments, none the depth's
  nosp-hd : ∀ g gs → NoSp (g ∷ gs) → (regName g == "@sp") ≡ False
  nosp-hd g gs h = not-T (b-&&-l (not (regName g == "@sp")) (all (λ x → not (regName x == "@sp")) gs) h)

  nosp-tl : ∀ g gs → NoSp (g ∷ gs) → NoSp gs
  nosp-tl g gs h = b-&&-r (not (regName g == "@sp")) (all (λ x → not (regName x == "@sp")) gs) h

  depth-none : ∀ gs avs → NoSp gs → depthOf gs avs ≡ HM.Nothing
  depth-none []       avs      h = refl
  depth-none (g ∷ gs) []       h = refl
  depth-none (g ∷ gs) (v ∷ vs) h =
    trans (cong (λ b → if b then HM.Just v else depthOf gs vs) (nosp-hd g gs h)) (depth-none gs vs (nosp-tl g gs h))

  depth-sp : ∀ gs avs d → NoSp gs → SameLen gs avs → depthOf (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (d ∷ [])) ≡ HM.Just d
  depth-sp []       []       d h sl-nil      = refl
  depth-sp (g ∷ gs) (v ∷ vs) d h (sl-cons l) =
    trans (cong (λ b → if b then HM.Just v else depthOf (gs ++ˡ (spArgR ∷ [])) (vs ++ˡ (d ∷ []))) (nosp-hd g gs h))
          (depth-sp gs vs d (nosp-tl g gs h) l)

  real-sp : ∀ gs avs d → NoSp gs → SameLen gs avs → realArgs gs avs ≡ realArgs (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (d ∷ []))
  real-sp []       []       d h sl-nil      = refl
  real-sp (g ∷ gs) (v ∷ vs) d h (sl-cons l) =
    trans (cong (λ b → if b then realArgs gs vs else v ∷ realArgs gs vs) (nosp-hd g gs h))
      (trans (cong (v ∷_) (real-sp gs vs d (nosp-tl g gs h) l))
             (sym (cong (λ b → if b then realArgs (gs ++ˡ (spArgR ∷ [])) (vs ++ˡ (d ∷ [])) else v ∷ realArgs (gs ++ˡ (spArgR ∷ [])) (vs ++ˡ (d ∷ []))) (nosp-hd g gs h))))

  args-sp : ∀ gs avs d σ → SameLen gs avs → PP.ArgsIn gs avs σ → PQ.ArgsIn (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (d ∷ [])) σ
  args-sp []       []       d σ sl-nil      _       = tt , tt
  args-sp (g ∷ gs) (v ∷ vs) d σ (sl-cons l) (a , r) = a , args-sp gs vs d σ l r

  -- what a return reads, alike where each value is
  evR-in : ∀ {σ τ} (xs : List Arg) → (∀ x → In x xs → Meaning.eval (mach F σ) (argVal x) ≡ Meaning.eval (mach F τ) (argVal x))
         → PP.evalR σ (HL.map argVal xs) ≡ PP.evalR τ (HL.map argVal xs)
  evR-in []       h = refl
  evR-in (x ∷ xs) h =
    cong₂ (λ a r → a >>= λ v → r >>= λ vs → just (v ∷ vs)) (h x in-here) (evR-in xs (λ y i → h y (in-there i)))

  -- a register file's names: what a callee left
  leaveB-keep : ∀ (b1 b2 : Bool) {σc σe σ′} n → b1 ≡ False → b2 ≡ False → PP.LeaveB b1 b2 σc σe σ′ n → regs σ′ n ≡ regs σc n
  leaveB-keep False False n refl refl l = l

  mix-F : ∀ (S : Name → Bool) σ₁ σ₂ n → S n ≡ False → regs (st (λ m → DB.if S m then regs σ₁ m else regs σ₂ m) (bytes σ₁)) n ≡ regs σ₂ n
  mix-F S σ₁ σ₂ n h = cong (λ b → DB.if b then regs σ₁ n else regs σ₂ n) h

  or-FF : ∀ {a b : Bool} → a ≡ False → b ≡ False → (a || b) ≡ False
  or-FF refl refl = refl

  or4 : ∀ {a b c d : Bool} → a ≡ False → c ≡ False → (b || d) ≡ False → ((a || b) || (c || d)) ≡ False
  or4 refl refl h = h

  and3 : ∀ {a b c d : Bool} → (a && (b && (c && d))) ≡ True → d ≡ True
  and3 {True} {True} {True} h = h

  args-ok : ∀ entry offs bs → spOk cfg sc entry offs bs ≡ True → argsOk bs ≡ True
  args-ok entry offs bs h = and3 {entryOk offs entry} {all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs} {outsOk offs bs} h

  -- the depth, read as a signed 64-bit value, at the stack pointer's width
  s64-sig : ∀ d → s64 d ≡ signed 64 d
  s64-sig d = refl

  -- -------------------------------------------------------------------------
  -- The premises: of the register file and the convention, and the frame

  module Linked
    (okMix : ∀ (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
           → Ok ρ₁ → Ok ρ₂ → Ok (λ m → DB.if S m then ρ₁ m else ρ₂ m))
    (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → PP.clobB c n ≡ PP.clobB c m)
    (retsClosed : ∀ tv f c → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
                → (elem n (fRets f) || PP.clobB c n) ≡ (elem m (fRets f) || PP.clobB c m))
    (modesClob : ∀ c r v → In (r HT., v) (pModes P) → PP.clobB c (regName r) ≡ True)
    (retsClob : ∀ tv f c → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True → PP.clobB c n ≡ True)
    -- liveness's overlaps: a name overlaps itself and its parts
    (ovSelf : ∀ n → n ∈N lcOverlaps cfg n)
    (partsOv : ∀ n m → m ∈N lcParts cfg n → m ∈N lcOverlaps cfg n)
    -- no call clobbers the stack pointer or sp0; what a function returns
    -- overlaps neither
    (spKept : ∀ c → PP.clobB c spN ≡ False) (sp0Kept : ∀ c → PP.clobB c sp0Name ≡ False)
    (retsPlain : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True → plainN n ≡ True)
    -- sp0 is no machine register
    (sp0Out : sp0Name ∉N lcAll cfg)
    -- a state is its registers' bits: what overlaps the stack pointer is
    -- fixed by its bits and the other registers (a law of the register
    -- file, item 6)
    (spCanon : ∀ ρ ρ′ → Ok ρ → Ok ρ′ → mod2 B (ρ spN) ≡ mod2 B (ρ′ spN) → (∀ n → plainN n ≡ True → ρ n ≡ ρ′ n)
             → ∀ n → elem n (scOver sc) ≡ True → ρ n ≡ ρ′ n)
    -- the depth's argument holds the stack pointer
    (B64 : B ≤ 64)
    -- the frame does not wrap (plan 0.16: InFrame, open)
    (frameIn : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ s0 → s0 < 2 ^ B
             → ∀ x → In x (spPoints (offsOf f) (fBlocks f)) → InFrame s0 x) where
    open ProgOk cfg F RF P E progP using () renaming (done-ok to done-okP)
    open ProgKeep cfg F RF P E progP retsClob using () renaming (keep-done to keepP)
    open CallDep cfg F RF P E progP okMix clobClosed retsClosed modesClob
      using (leave-dep; ext-dep; mix; Dep; d-regs; d-mem; d-ok₁; d-ok₂; es-b; store-b)

    spOver : elem spN (scOver sc) ≡ True
    spOver = subst (λ (l : List Name) → elem spN l ≡ True) (sym ov≡) (ovSelf spN)

    plain-sp : plainN spN ≡ False
    plain-sp = cong (λ b → not (b || (spN == sp0Name))) spOver

    or-T : ∀ (a : Bool) → (a || True) ≡ True
    or-T True  = refl
    or-T False = refl

    plain-sp0 : plainN sp0Name ≡ False
    plain-sp0 = cong not (trans (cong (λ b → elem sp0Name (scOver sc) || b) (eqReflexivity sp0Name)) (or-T (elem sp0Name (scOver sc))))

    -- what a function returns is neither
    not-ret-b : ∀ tv f n → lookupM (+ tv) PP.byEntry ≡ HM.Just f → plainN n ≡ False → (b : Bool) → elem n (fRets f) ≡ b → elem n (fRets f) ≡ False
    not-ret-b tv f n h p True  e = ⊥-elim (tf (retsPlain tv f h n e) p)
    not-ret-b tv f n h p False e = e

    retF : ∀ {tv f} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ n → plainN n ≡ False → elem n (fRets f) ≡ False
    retF {tv} {f} h n p = not-ret-b tv f n h p (elem n (fRets f)) refl

    -- what a call keeps: all but its clobbers' and results' overlaps
    eq-F : ∀ n x → elem n (lcOverlaps cfg x) ≡ False → (b : Bool) → (n == x) ≡ b → (n == x) ≡ False
    eq-F n x h True  e = ⊥-elim (tf (subst (λ z → elem z (lcOverlaps cfg x) ≡ True) (sym (equality n x e)) (ovSelf x)) h)
    eq-F n x h False e = e

    part-F : ∀ n x → elem n (lcOverlaps cfg x) ≡ False → (b : Bool) → elem n (lcParts cfg x) ≡ b → elem n (lcParts cfg x) ≡ False
    part-F n x h True  e = ⊥-elim (tf (partsOv x n e) h)
    part-F n x h False e = e

    gc : ∀ (xs ys : List Name) n → elem n (concatMap (lcOverlaps cfg) (xs HL.++ ys)) ≡ False → (elem n xs || PP.partOfAny n xs) ≡ False
    gc []       ys n h = refl
    gc (x ∷ xs) ys n h =
      or4 (eq-F n x (el-++-l n (lcOverlaps cfg x) (concatMap (lcOverlaps cfg) (xs HL.++ ys)) h) (n == x) refl)
          (part-F n x (el-++-l n (lcOverlaps cfg x) (concatMap (lcOverlaps cfg) (xs HL.++ ys)) h) (elem n (lcParts cfg x)) refl)
          (gc xs ys n (el-++-r n (lcOverlaps cfg x) (concatMap (lcOverlaps cfg) (xs HL.++ ys)) h))

    gone-clob : ∀ c rs n → elem n (callGone cfg c rs) ≡ False → PP.clobB c n ≡ False
    gone-clob c rs n h = gc (lcClobbers cfg c) (map (λ x → regName (resVar x)) rs) n h

    -- -----------------------------------------------------------------------
    -- The call: the base it gives, its arguments, the memory it is given

    depth-B : ∀ o → mod2 B (s64 (depthV o)) ≡ mod2 B o
    depth-B o =
      trans (cong (mod2 B) (s64-sig (depthV o)))
        (trans (mod2-signed B64 (depthV o))
          (trans (mod2-mod2ℤ B64 (mod2I 64 o)) (trans (cong (mod2 B) (mod2I-ok 64 o)) (mod2-mod2ℤ B64 o))))

    add-B : ∀ s0 o y → mod2 B y ≡ s0 → mod2 B (y ℤ.+ s64 (depthV o)) ≡ mod2 B (+ s0 ℤ.+ o)
    add-B s0 o y h =
      trans (sym (mod2-+ˡ B y (s64 (depthV o))))
        (trans (cong (λ z → mod2 B (+ z ℤ.+ s64 (depthV o))) h)
          (trans (sym (mod2-+ʳ B (+ s0) (s64 (depthV o))))
            (trans (cong (λ z → mod2 B (+ s0 ℤ.+ + z)) (depth-B o)) (mod2-+ʳ B (+ s0) o))))

    base-sp : ∀ σ τ gs avs s0 o → SpRel0 s0 o σ τ → NoSp gs → SameLen gs avs
            → mod2 B (PP.callerBase σ gs avs) ≡ mod2 B (PQ.callerBase τ (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (depthV o ∷ [])))
    base-sp σ τ gs avs s0 o R nsp sl =
      trans (cong (λ m → mod2 B (HM.maybe (PP.spOf σ) (λ d → regs σ sp0Name ℤ.+ s64 d) m)) (depth-none gs avs nsp))
        (trans (cong (mod2 B) (sym (spOfN σ)))
          (trans (z-sp R)
            (trans (sym (add-B s0 o (regs τ sp0Name) (z-sp0 R)))
              (sym (cong (λ m → mod2 B (HM.maybe (PQ.spOf τ) (λ d → regs τ sp0Name ℤ.+ s64 d) m)) (depth-sp gs avs (depthV o) nsp sl))))))

    base-of : ∀ {σ τ gs avs gs′ avs′} → CallR σ gs avs τ gs′ avs′ → mod2 PP.spW (PP.callerBase σ gs avs) ≡ mod2 PP.spW (PQ.callerBase τ gs′ avs′)
    base-of {σ} {τ} {gs} {avs} (inj₁ (s0 , o , R , refl , refl , nsp , sl)) = toP {PP.callerBase σ gs avs} {PQ.callerBase τ (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (depthV o ∷ []))} (base-sp σ τ gs avs s0 o R nsp sl)
    base-of {σ} {τ} {gs} {avs} (inj₂ (((hr , hm) , refl , refl) , _))       = cong (mod2 PP.spW) (SL.callerBase-same {σ} {τ} gs avs hr)

    memC : ∀ {σ τ gs avs gs′ avs′} → CallR σ gs avs τ gs′ avs′ → SameMem σ τ
    memC (inj₁ (s0 , o , R , _)) = z-mem R
    memC (inj₂ (((hr , hm) , _) , _)) = hm

    okq : ∀ {σ τ gs avs gs′ avs′} → CallR σ gs avs τ gs′ avs′ → Ok (regs τ)
    okq (inj₁ (s0 , o , R , _)) = z-okq R
    okq (inj₂ (_ , ok))         = ok

    real-of : ∀ {σ τ gs avs gs′ avs′} → CallR σ gs avs τ gs′ avs′ → realArgs gs avs ≡ realArgs gs′ avs′
    real-of {gs = gs} {avs} (inj₁ (s0 , o , R , refl , refl , nsp , sl)) = real-sp gs avs (depthV o) nsp sl
    real-of (inj₂ ((_ , refl , refl) , _)) = refl

    args-of : ∀ {σ τ gs avs gs′ avs′ σi} → CallR σ gs avs τ gs′ avs′ → PP.ArgsIn gs avs σi → PQ.ArgsIn gs′ avs′ σi
    args-of {gs = gs} {avs} {σi = σi} (inj₁ (s0 , o , R , refl , refl , nsp , sl)) a = args-sp gs avs (depthV o) σi sl a
    args-of (inj₂ ((_ , refl , refl) , _)) a = a

    es-of : ∀ {σ τ gs avs gs′ avs′} c → CallR σ gs avs τ gs′ avs′ → PP.entrySp σ gs avs c ≡ PQ.entrySp τ gs′ avs′ c
    es-of {σ} {τ} {gs} {avs} {gs′} {avs′} c R = es-b (pDown P) {PP.callerBase σ gs avs} {PQ.callerBase τ gs′ avs′} (+ pPush P c) (base-of R)

    em-of : ∀ {σ τ gs avs gs′ avs′} tv c → CallR σ gs avs τ gs′ avs′ → ∀ a → PP.enterMem tv σ gs avs c a ≡ PQ.enterMem tv τ gs′ avs′ c a
    em-of tv c R a = store-b (0 <ᵇ pPush P c) (8 ℕ.* pPush P c) (raOf E tv) (es-of c R) (memC R) a

    -- -----------------------------------------------------------------------
    -- The premises of the linking theorem

    sp0-at : ∀ {σi e} → PP.ReadsAs (pSp P) e σi → PP.ReadsAs PP.sp0R e σi → mod2 B (regs σi sp0Name) ≡ mod2 B (regs σi spN)
    sp0-at {σi} rs r0 = subst (λ m → mod2 B (regs σi sp0Name) ≡ mod2 B (regs σi m)) (sym nw) (fromP {regs σi sp0Name} {regs σi (regName (pSp P))} (trans r0 (sym rs)))

    enterR : ∀ {tv args avs args′ avs′ c σ τ σi} → CallR σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
           → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi)
    enterR {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} R (eb , ok , ai , rs , r0 , li , mi) =
      σi , ((λ a → trans (eb a) (em-of tv c R a)) , ok , args-of {σi = σi} R ai ,
            subst (λ x → PQ.ReadsAs (pSp P) x σi) (es-of c R) rs ,
            subst (λ x → PQ.ReadsAs PQ.sp0R x σi) (es-of c R) r0 , li , mi) ,
      ((((λ _ → refl) , (λ _ → refl)) , ok , ok , mi) , sp0-at {σi} rs r0)

    -- a callee's end, the output's: returned registers and memory alike
    lb-e : ∀ {rs τ σe τe τ′} → SL.RetE rs σe τe → ∀ n (b1 b2 : Bool) → elem n rs ≡ b1
         → PP.LeaveB b1 b2 τ σe τ′ n → PP.LeaveB b1 b2 τ τe τ′ n
    lb-e (hr , hm) n True  b2    e l = trans l (hr n e)
    lb-e (hr , hm) n False True  e l = tt
    lb-e (hr , hm) n False False e l = l

    leave-e : ∀ {c rs b τ σe τe τ′} → SL.RetE rs σe τe → PQ.Leave c rs b τ σe τ′ → PQ.Leave c rs b τ τe τ′
    leave-e {c} {rs} {b} {τ} {σe} {τe} {τ′} RE (m , ok , at , mi) =
      (λ a q → trans (m a q) (proj₂ RE a)) , ok , (λ n → lb-e {rs} {τ} {σe} {τe} {τ′} RE n (elem n rs) (PP.clobB c n) refl (at n)) , mi

    leaveR : ∀ {tv f args avs args′ avs′ c σ τ σe τe σ′} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
           → CallR σ args avs τ args′ avs′ → SL.RetE (fRets f) σe τe → PP.Leave c (fRets f) (PP.callerBase σ args avs) σ σe σ′
           → Σ St (λ τ′ → PQ.Leave c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR c σ τ σ′ τ′)
    leaveR {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′} h R RE L =
      mix (λ m → elem m (fRets f) || PP.clobB c m) σ′ τ ,
      leave-e {c} {fRets f} {PQ.callerBase τ args′ avs′} {τ} {σe} {τe} RE
        (proj₁ (leave-dep {tv} {f} {c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σe} {σ′} h (base-of R) (okq R) L)) ,
      (λ m e → d-regs (proj₂ (leave-dep {tv} {f} {c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σe} {σ′} h (base-of R) (okq R) L)) m (inj₂ e)) ,
      leaveB-keep (elem spN (fRets f)) (PP.clobB c spN) spN (retF h spN plain-sp) (spKept c) (proj₁ (proj₂ (proj₂ L)) spN) ,
      mix-F (λ m → elem m (fRets f) || PP.clobB c m) σ′ τ spN (or-FF (retF h spN plain-sp) (spKept c)) ,
      mix-F (λ m → elem m (fRets f) || PP.clobB c m) σ′ τ sp0Name (or-FF (retF h sp0Name plain-sp0) (sp0Kept c)) ,
      d-mem (proj₂ (leave-dep {tv} {f} {c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σe} {σ′} h (base-of R) (okq R) L)) ,
      d-ok₁ (proj₂ (leave-dep {tv} {f} {c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σe} {σ′} h (base-of R) (okq R) L)) ,
      d-ok₂ (proj₂ (leave-dep {tv} {f} {c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σe} {σ′} h (base-of R) (okq R) L))

    ext-after : ∀ {c tv xs s μ b σ τ σ′} → PP.ExtLeave c (ext E tv xs s μ) b σ σ′
              → Dep c σ τ σ′ (mix (PP.clobB c) σ′ τ) → AfterR c σ τ σ′ (mix (PP.clobB c) σ′ τ)
    ext-after {c} {σ = σ} {τ} {σ′} X D =
      (λ m e → d-regs D m (inj₂ e)) , proj₁ (proj₂ (proj₂ (proj₂ X))) spN (spKept c) ,
      mix-F (PP.clobB c) σ′ τ spN (spKept c) , mix-F (PP.clobB c) σ′ τ sp0Name (sp0Kept c) , d-mem D , d-ok₁ D , d-ok₂ D

    extR : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallR σ args avs τ args′ avs′
         → PP.ExtDone tv args avs c σ σ′ ev → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
         → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)
    extR {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σ′} {ev} R (hn , X , he) hq =
      mix (PP.clobB c) σ′ τ ,
      (hq , subst (λ xs → PQ.ExtLeave c (ext E tv xs (PQ.entrySp τ args′ avs′ c) (PQ.enterMem tv τ args′ avs′ c)) (PQ.callerBase τ args′ avs′) τ (mix (PP.clobB c) σ′ τ))
                  (real-of R)
                  (proj₁ (ext-dep {c} {tv} {realArgs args avs} {PP.entrySp σ args avs c} {PQ.entrySp τ args′ avs′ c}
                                  {PP.enterMem tv σ args avs c} {PQ.enterMem tv τ args′ avs′ c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σ′}
                                  (es-of c R) (em-of tv c R) (base-of R) (okq R) X)) ,
       trans he (cong (λ xs → ECall tv xs ∷ []) (real-of R))) ,
      ext-after {c} {tv} {realArgs args avs} {PP.entrySp σ args avs c} {PP.enterMem tv σ args avs c} {PP.callerBase σ args avs} {σ} {τ} {σ′} X
        (proj₂ (ext-dep {c} {tv} {realArgs args avs} {PP.entrySp σ args avs c} {PQ.entrySp τ args′ avs′ c}
                        {PP.enterMem tv σ args avs c} {PQ.enterMem tv τ args′ avs′ c} {PP.callerBase σ args avs} {PQ.callerBase τ args′ avs′} {σ} {τ} {σ′}
                        (es-of c R) (em-of tv c R) (base-of R) (okq R) X))

    extTail : ∀ {tv σ τ σe} → EntryR σ τ → PP.ExtLeave (Std []) (ext E tv [] (mod2 PP.spW (PP.spOf σ)) (bytes σ)) (PP.spOf σ) σ σe
            → Σ St (λ τe → PQ.ExtLeave (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × SL.RetE (lcClobbers cfg (Std [])) σe τe)
    extTail {tv} {σ} {τ} {σe} R X = SL.extTail {tv} {σ} {τ} {σe} (proj₁ R) X

    sp0-tail : ∀ {σ σ′} → PP.TailEnter σ σ′ → mod2 B (regs σ′ sp0Name) ≡ mod2 B (regs σ′ spN)
    sp0-tail {σ} {σ′} (mb , ok , rg , r0 , mi) =
      subst (λ m → mod2 B (regs σ′ sp0Name) ≡ mod2 B (regs σ′ m)) (sym nw)
        (fromP {regs σ′ sp0Name} {regs σ′ (regName (pSp P))} (trans r0 (cong (mod2 PP.spW) (sym (rg (regName (pSp P)) spMachP spNVP)))))

    tl : ∀ {τ σ′} → Σ St (λ τ′ → PQ.TailEnter τ τ′ × SL.EqvOk σ′ τ′) → mod2 B (regs σ′ sp0Name) ≡ mod2 B (regs σ′ spN)
       → Σ St (λ τ′ → PQ.TailEnter τ τ′ × EntryR σ′ τ′)
    tl (τ′ , t , q) s = τ′ , t , q , s

    tailE : ∀ {σ τ σ′} → SL.OutE σ τ → PP.TailEnter σ σ′ → Σ St (λ τ′ → PQ.TailEnter τ τ′ × EntryR σ′ τ′)
    tailE {σ} {τ} {σ′} R T = tl {τ} {σ′} (SL.tailE {σ} {τ} {σ′} R T) (sp0-tail {σ} {σ′} T)

    -- -----------------------------------------------------------------------
    -- After a call, as the two callers were

    after0 : ∀ {s0 o c σ τ σ′ τ′} → SpRel0 s0 o σ τ → AfterR c σ τ σ′ τ′ → SpRel0 s0 o σ′ τ′
    after0 R (ag , kσ , kτ , k0 , mem , o₁ , o₂) =
      rel0 (λ n p → sym (ag n (sym (z-regs R n p)))) mem (trans (cong (mod2 B) kσ) (z-sp R))
           (trans (cong (mod2 B) k0) (z-sp0 R)) (trans (cong (mod2 B) kτ) (z-spq R)) o₁ o₂

    told-of : ∀ {X : St → Set} {s0 o c σ τ σ′} → SpRel0 s0 o σ τ → Σ St (λ τ′ → X τ′ × AfterR c σ τ σ′ τ′)
            → Σ St (λ τ′ → X τ′ × SpRel0 s0 o σ′ τ′)
    told-of {X} {s0} {o} {c} {σ} {τ} {σ′} R (τ′ , x , A) = τ′ , x , after0 {s0} {o} {c} {σ} {τ} {σ′} {τ′} R A

    -- -----------------------------------------------------------------------
    -- One function, at a depth of the calls

    module AtDepth (n : ℕ) (cs : CallsSim n) (cc : CallsCut n) where
      module SW = SpSound cfg F RF (PP.callsAt n) (PQ.callsAt n) FO sc mi≡ ov≡
      open SameW cfg F RF (PP.callsAt n) (PQ.callsAt n) using (Sm; same-ok; s-regs; s-mem; s-ok₁; s-ok₂; SameWorld; FinSm; fsRet; fsEnd; fsOut; fsCut; runs-world)

      told : ∀ c → SW.Told c
      told c {s0} {o} {tv} {gs} {avs} {σ} {τ} {σ′} {ev} nsp sl R d =
        told-of {λ τ′ → done (PQ.callsAt n) tv (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (depthV o ∷ [])) c τ τ′ ev} {c = c} R
          (cs {tv} {gs} {avs} {gs ++ˡ (spArgR ∷ [])} {avs ++ˡ (depthV o ∷ [])} {c} {σ} {τ} {σ′} {ev} (inj₁ (s0 , o , R , refl , refl , nsp , sl)) d)

      toldCut : ∀ c → SW.ToldCut c
      toldCut c {s0} {o} {tv} {gs} {avs} {σ} {τ} {ev} nsp sl R k =
        cc {tv} {gs} {avs} {gs ++ˡ (spArgR ∷ [])} {avs ++ˡ (depthV o ∷ [])} {c} {σ} {τ} {ev} (inj₁ (s0 , o , R , refl , refl , nsp , sl)) k

      keeps : ∀ c rs → SW.Keeps c rs
      keeps c rs d m h = keepP n m d (gone-clob c rs m h)

      okc : ∀ c → SW.OkC c
      okc c d _ = done-okP n d

      allF : ∀ (ss : List Stmt) → all noSpArgs ss ≡ True → SW.AllFrame ss
      allF []                     h = tt
      allF (Call t c args rs ∷ ss) h =
        (b-&&-l (noSpArgs (Call t c args rs)) (all noSpArgs ss) h , told c , toldCut c , keeps c rs , okc c) ,
        allF ss (b-&&-r (noSpArgs (Call t c args rs)) (all noSpArgs ss) h)
      allF (Assign _ _ ∷ ss)      h = allF ss h
      allF (Store _ _ ∷ ss)       h = allF ss h
      allF (Ret ∷ ss)             h = allF ss h
      allF (Goto _ ∷ ss)          h = allF ss h
      allF (IfGoto _ _ ∷ ss)      h = allF ss h
      allF (Switch _ _ ∷ ss)      h = allF ss h
      allF (Intrinsic _ ∷ ss)     h = allF ss h
      allF (Comment _ ∷ ss)       h = allF ss h
      allF (Todo _ _ ∷ ss)        h = allF ss h

      -- at a jump out, the stack pointer at the entry's: every machine register alike
      sp00 : ∀ {s0 σ τ} → SpRel0 s0 (+ 0) σ τ → mod2 B (+ s0 ℤ.+ + 0) ≡ s0
      sp00 {s0} {σ} {τ} R =
        trans (cong (mod2 B) (ℤP.+-identityʳ (+ s0))) (mod2-id B (subst (λ k → k < modulus B) (z-spq R) (mod2-< B (regs τ spN))))

      out-b : ∀ {s0 σ τ} → SpRel0 s0 (+ 0) σ τ → ∀ m (b1 b2 : Bool) → elem m (scOver sc) ≡ b1 → (m == sp0Name) ≡ b2
            → m ∈N lcAll cfg → regs σ m ≡ regs τ m
      out-b R m b1    True  e1 e2 i = ⊥-elim (tf (subst (λ z → z ∈N lcAll cfg) (equality m sp0Name e2) i) sp0Out)
      out-b {σ = σ} {τ} R m True  False e1 e2 i =
        spCanon (regs σ) (regs τ) (z-ok R) (z-okq R) (trans (z-sp R) (trans (sp00 R) (sym (z-spq R)))) (λ k p → sym (z-regs R k p)) m e1
      out-b R m False False e1 e2 i = sym (z-regs R m (cong₂ (λ a b → not (a || b)) e1 e2))

      fin-sp : ∀ {tv f s0 fin fin′} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → SW.FinSp s0 fin fin′ → FinR (fRets f) fin fin′
      fin-sp h SW.f-cut         = fr-cut
      fin-sp h (SW.f-end o R)   = fr-end
      fin-sp h (SW.f-out R)     = fr-out ((λ m i _ → out-b R m (elem m (scOver sc)) (m == sp0Name) refl refl i) , z-mem R)
      fin-sp {tv} {f} h (SW.f-ret {xs} o R ev) =
        fr-ret (refl , (λ vs e → trans (sym (evR-in xs ev)) e) , (λ m i → inj₂ (sym (z-regs R m (retsPlain tv f h m i)))) , z-mem R)

      -- the entry: the stack pointer s0, sp0 at it in the output
      Z : ∀ {σ τ} → EntryR σ τ → SpRel0 (mod2 B (regs σ spN)) (+ 0) σ τ
      Z {σ} {τ} (((hr , hm) , o₁ , o₂ , mi) , s0f) =
        rel0 (λ m _ → sym (hr m)) hm
             (sym (trans (cong (mod2 B) (ℤP.+-identityʳ (+ mod2 B (regs σ spN)))) (mod2-idem B (regs σ spN))))
             (trans (cong (mod2 B) (sym (hr sp0Name))) s0f) (cong (mod2 B) (sym (hr spN))) o₁ o₂

      conv : ∀ {tv f us τ e s0 fin} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
           → Σ (List Event) (λ e′ → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) us (fEntry f) τ e′ fin′ × ((e ≡ e′) × SW.FinSp s0 fin fin′)))
           → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) us (fEntry f) τ e fin′ × FinR (fRets f) fin fin′)
      conv h (e′ , fin′ , r′ , refl , w) = fin′ , r′ , fin-sp h w

      -- a function rewritten
      sim-sp : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ us → spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f) ≡ HM.Just us
             → ∀ {σ τ e fin} → EntryR σ τ → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e fin
             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) us (fEntry f) τ e fin′ × FinR (fRets f) fin fin′)
      sim-sp tv f h us e {σ} {τ} R r =
        conv {tv} {f} {us} {τ} h
          (SW.sp-sound (fEntry f) (offsOf f) (fBlocks f) us e
            (λ b i → allF (bStmts b) (all-in (λ (b′ : Block) → all noSpArgs (bStmts b′)) (fBlocks f)
                                        (args-ok (fEntry f) (offsOf f) (fBlocks f) (proj₁ (SW.rw-b (spOk cfg sc (fEntry f) (offsOf f) (fBlocks f)) e))) b i))
            (mod2 B (regs σ spN)) (mod2-< B (regs σ spN)) (frameIn tv f h (mod2 B (regs σ spN)) (mod2-< B (regs σ spN)))
            (Z R) (proj₁ (proj₂ (proj₁ R))) r)

      -- a function as it was: calls with the same states give the same
      sm-of : ∀ {X : St → Set} {c σ τ σ′} → Sm σ τ → Σ St (λ τ′ → X τ′ × AfterR c σ τ σ′ τ′) → Σ St (λ τ′ → X τ′ × Sm σ′ τ′)
      sm-of q (τ′ , x , (ag , _ , _ , _ , mem , o₁ , o₂)) = τ′ , x , same-ok (λ m → ag m (s-regs q m)) mem o₁ o₂

      same-world : SameWorld
      same-world = record
        { w-step = λ {tv} {gs} {avs} {c} {σ} {τ} {σ′} {ev} q d →
            sm-of {λ τ′ → done (PQ.callsAt n) tv gs avs c τ τ′ ev} {c} q
              (cs {tv} {gs} {avs} {gs} {avs} {c} {σ} {τ} {σ′} {ev} (inj₂ (((s-regs q , s-mem q) , refl , refl) , s-ok₂ q)) d)
        ; w-cut  = λ {tv} {gs} {avs} {c} {σ} {τ} {ev} q k →
            cc {tv} {gs} {avs} {gs} {avs} {c} {σ} {τ} {ev} (inj₂ (((s-regs q , s-mem q) , refl , refl) , s-ok₂ q)) k }

      fin-sm : ∀ {rs fin fin′} → FinSm fin fin′ → FinR rs fin fin′
      fin-sm (fsRet {xs} q) = fr-ret (refl , (λ vs e → trans (sym (evR-in xs (λ x _ → SameW.ev-same cfg F RF (PP.callsAt n) (PQ.callsAt n) q (argVal x)))) e) ,
                                      (λ m _ → inj₂ (s-regs q m)) , s-mem q)
      fin-sm (fsEnd q)      = fr-end
      fin-sm (fsOut q)      = fr-out ((λ m _ _ → s-regs q m) , s-mem q)
      fin-sm fsCut          = fr-cut

      sm-fin : ∀ {rs bs a τ e fin} → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) bs a τ e f′ × FinSm fin f′)
             → Σ Final (λ f′ → Graph.Runs cfg F RF (PQ.callsAt n) bs a τ e f′ × FinR rs fin f′)
      sm-fin (f′ , r , w) = f′ , r , fin-sm w

      sim-same : ∀ f {σ τ e fin} → EntryR σ τ → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e fin
               → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks f) (fEntry f) τ e fin′ × FinR (fRets f) fin fin′)
      sim-same f (((hr , hm) , o₁ , o₂ , _) , _) r = sm-fin (runs-world same-world (fBlocks f) (same-ok hr hm o₁ o₂) r)

    -- -----------------------------------------------------------------------
    -- Each function, and the whole program

    sim-m : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → (m : Maybe′ (List Block))
          → spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f) ≡ m → FunSim f (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m)
    sim-m tv f h HM.Nothing    e n cs cc R r = AtDepth.sim-same n cs cc f R r
    sim-m tv f h (HM.Just us) e n cs cc R r = AtDepth.sim-sp n cs cc tv f h us e R r

    ent-m : ∀ f (m : Maybe′ (List Block)) → fEntry (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m) ≡ fEntry f
    ent-m f HM.Nothing   = refl
    ent-m f (HM.Just us) = refl

    rets-m : ∀ f (m : Maybe′ (List Block)) → fRets (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m) ≡ fRets f
    rets-m f HM.Nothing   = refl
    rets-m f (HM.Just us) = refl

    module Whole (prog-eq : progQ ≡ map spFun progP)
      -- a tail call returns at least what its caller returns (checked)
      (tailSub : ∀ {n tv f σ e a σ1} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
               → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
               → ∀ m → elem m (fRets f) ≡ True → elem m (PP.bodyRets a) ≡ True) where
      open Mapped spFun (λ f → ent-m f (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f))) prog-eq

      funs : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Found tv f
      funs tv f e = found (spFun f) (found-at tv f e) (sim-m tv f e (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f)) refl)
                          (rets-m f (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f)))

      tailR : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
            → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
            → SL.RetE (PP.bodyRets a) σe τe → SL.RetE (fRets f) σe τe
      tailR {n} h r (hr , hm) = (λ m i → hr m (tailSub {n} h r m i)) , hm

      open Theorem funs outside-map enterR leaveR extR extTail
        (λ {rs} {xs} {xs′} {σ} {τ} {vs} → SL.retR {rs} {xs} {xs′} {σ} {τ} {vs}) tailE
        (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public

      -- one pass of the pipeline (Sem.Compose): its callers' states can be
      asPass : ∀ (G : Good) → (∀ σ (args : List Reg) (avs : List ℕ) → G σ args avs → Ok (regs σ)) → Pass G _ _ _ _
      asPass G g = record { p-call = CallR ; p-after = AfterR ; p-keeps = callKeeps
                          ; p-mem = λ {c} {σ} {τ} {σ′} {τ′} → memR {c} {σ} {τ} {σ′} {τ′}
                          ; p-refl = λ σ (args : List Reg) (avs : List ℕ) h → callR-refl σ args avs (g σ args avs h) }
