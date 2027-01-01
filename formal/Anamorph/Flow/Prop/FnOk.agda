-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Where Prop.FnB's check passes a function's blocks, propagation's premise
-- of them holds (Pipeline.Head's FnsOK, of Prop.Link's FnOK).
module Anamorph.Flow.Prop.FnOk where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; either; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Haskell.Law.Eq.Def using (eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Data.Bool.Base as DB
import Data.List.Base as DL
import Haskell.Prim as HPr
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Env using (all-R)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Live using (LiveCfg; byAddr; lcAll; lcSigs)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Pipeline.Head using (PropPrem; module PropStage)
open import Anamorph.Flow.Prop using (PropCfg; pcVirtual; pcOverlaps; pcModesAtCalls; pcRegAt; regsOf; assigned; changedOf; modesReal)
open import Anamorph.Flow.Prop.FnB
open import Anamorph.Flow.Prop.Link using (module PropLink)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Prop.Seeds using (NoDupK; nd-nil; nd-cons; rev-out)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt; callRegs; slotRegs; CallP)
open import Anamorph.Flow.Sem.FactsB using (all-in; all-name; not-F; or-two; T≠F)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameP using (module ReadsOf)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; lookup-in)
import Anamorph.Prim.Names.NameMaps as NM

once-ok : ∀ (bs : List Block) → onceB bs ≡ True → NoDupK bStart bs
once-ok []       h = nd-nil
once-ok (b ∷ bs) h =
  nd-cons (λ c i e → differ c e (not-F (all-in (λ c → not (bStart c == bStart b)) bs (&&-l (all (λ c → not (bStart c == bStart b)) bs) _ h) i)))
          (once-ok bs (&&-r (all (λ c → not (bStart c == bStart b)) bs) _ h))
  where
    differ : ∀ c → bStart c ≡ bStart b → (bStart c == bStart b) ≡ False → HPr.⊥
    differ c e n = T≠F (trans (cong (λ a → a == bStart b) e) (eqReflexivity (bStart b))) n

slot-in : ∀ gs vs r → In r (slotRegs gs vs) → In r gs
slot-inB : ∀ (c : Bool) g gs vs r → In r (DB.if c then g ∷ slotRegs gs vs else slotRegs gs vs) → In r (g ∷ gs)
slot-in []       vs       r ()
slot-in (g ∷ gs) []       r ()
slot-in (g ∷ gs) (v ∷ vs) r i = slot-inB _ g gs vs r i
slot-inB True  g gs vs .g in-here      = in-here
slot-inB True  g gs vs r  (in-there i) = in-there (slot-in gs vs r i)
slot-inB False g gs vs r  i            = in-there (slot-in gs vs r i)

-- (the semantics' lists are joined by the standard library's)
in-app : ∀ {A : Set} (xs ys : List A) {x} → In x (xs DL.++ ys) → In x xs ⊎ In x ys
in-app []       ys i            = inj₂ i
in-app (x ∷ xs) ys in-here      = inj₁ in-here
in-app (x ∷ xs) ys (in-there i) = in-app1 (in-app xs ys i)
  where
    in-app1 : ∀ {z} → In z xs ⊎ In z ys → In z (x ∷ xs) ⊎ In z ys
    in-app1 (inj₁ j) = inj₁ (in-there j)
    in-app1 (inj₂ j) = inj₂ j

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (progP progQ : List Func) (pc : PropCfg)
         (selfPart : SelfPart cfg) (spAll : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
         (FO : FloatsOK cfg F) (pp : PropPrem cfg F RFof P E progP progQ pc selfPart spAll spNV FO) where
  open PropPrem pp

  NF : String → Set
  NF n = Rels.Fresh cfg pc F (RFof 0) n → HPr.⊥

  nf : ∀ n → nfB n ≡ True → NF n
  nf n h = Rels.not-shaped cfg pc F (RFof 0) n (not-F h)

  reads : ∀ e → inB e ≡ True → ∀ n → n ∈N namesE e → NF n
  reads e h n i = nf n (all-name nfB (namesE e) n (names-nf e h) i)

  args-nf : ∀ args → argsB args ≡ True → ∀ r → In r (map argReg args) → NF (regName r)
  args-nf args h r i = at (in-map argReg args i)
    where
      at : Σ Arg (λ a → In a args × (r ≡ argReg a)) → NF (regName r)
      at (a , j , refl) = nf (regName (argReg a)) (&&-r (tyB (argVal a)) _ (all-in (λ a → tyB (argVal a) && nfB (regName (argReg a))) args h j))

  -- a call reads its arguments' registers, or the target's parameters
  call-nf : ∀ t args → argsB args ≡ True → CallP NF cfg t args
  call-nf t args h tv avs _ r i = at (sigAt (lcSigs cfg) tv) refl i
    where
      at : ∀ m → sigAt (lcSigs cfg) tv ≡ m → In r (callRegs m (map argReg args) avs) → NF (regName r)
      at HM.Nothing   e j = args-nf args h r j
      at (HM.Just ps) e j = either (in-app (params ps) _ j)
        where
          either : In r (params ps) ⊎ In r (slotRegs (map argReg args) avs) → NF (regName r)
          either (inj₁ k) = proj₂ (sigsNV tv ps r e k)
          either (inj₂ k) = args-nf args h r (slot-in (map argReg args) avs r k)

  module R = ReadsOf cfg NF using (ReadsOK; TermP)

  stmt-reads : ∀ pq asg s → stmtB pq asg s ≡ True → R.ReadsOK s
  stmt-reads pq asg (Assign r e) h = reads e (&&-l (inB e) _ (&&-r (typedE e && eqW (widthOf e) (regW r)) _ h))
  stmt-reads pq asg (Store a e)  h = reads a (&&-r (typedE a) _ (&&-l (tyB a) _ h)) , reads e (&&-r (typedE e) _ (&&-r (tyB a) _ h))
  stmt-reads pq asg (Call t c args rs) h =
    reads t (&&-r (typedE t) _ (&&-l (tyB t) _ h)) , (λ e i → arg e (in-map argVal args i)) , call-nf t args ha , res
    where
      ha = &&-l (argsB args) _ (&&-r (tyB t) _ h)
      hr = &&-r (argsB args) _ (&&-r (tyB t) _ h)
      arg : ∀ e → Σ Arg (λ a → In a args × (e ≡ argVal a)) → ∀ n → n ∈N namesE e → NF n
      arg .(argVal a) (a , j , refl) =
        reads (argVal a) (&&-r (typedE (argVal a)) _ (&&-l (tyB (argVal a)) _ (all-in (λ a → tyB (argVal a) && nfB (regName (argReg a))) args ha j)))
      res : ∀ x → In x rs → NF (regName (resReg x))
      res x i = nf (regName (resReg x)) (&&-r (all (λ n → not (pcVirtual pq n) && nfB n) (pcOverlaps pq (regName (resVar x)))) _
        (&&-r (all (λ nv → not (elem (HT.fst nv) (pcOverlaps pq (regName (resVar x))))) (pcModesAtCalls pq)) _
          (&&-r (elem (regName (resReg x)) (changedOf pq c rs)) _ (all-in (resB pq (changedOf pq c rs)) rs hr i))))
  stmt-reads pq asg Ret           h = tt
  stmt-reads pq asg (Goto _)      h = tt
  stmt-reads pq asg (IfGoto _ _)  h = tt
  stmt-reads pq asg (Switch _ _)  h = tt
  stmt-reads pq asg (Intrinsic _) h = tt
  stmt-reads pq asg (Comment _)   h = tt
  stmt-reads pq asg (Todo _ _)    h = tt

  block-reads : ∀ pq bs → fnB pq bs ≡ True → ∀ b → In b bs → (∀ s → In s (bStmts b) → R.ReadsOK s) × R.TermP (bTerm b)
  block-reads pq bs h b i =
      (λ s j → stmt-reads pq (assigned pq bs) s (all-in (stmtB pq (assigned pq bs)) (bStmts b) (&&-l (all (stmtB pq (assigned pq bs)) (bStmts b)) _ hb) j))
    , (λ e j → reads e (&&-r (typedE e) _ (all-in tyB (termExprs (bTerm b)) (&&-r (all (stmtB pq (assigned pq bs)) (bStmts b)) _ hb) j)))
    where
      hb = all-in (blockB pq (assigned pq bs)) bs (&&-r (onceB bs) _ h) i

  -- the typing, in a configuration of propagation (its own, or the one
  -- with the modes real)
  module Ty (pq : PropCfg) (pm′ : _) where
    module T = PropLink.Typing cfg F RFof P E progP progQ pc selfPart flags flagsAll freshOwn flagInj flagFit spNF linkNF modesNF allNF spAll spNV pq FO pm′
      using (TypedW; AssignW; ResW; ArgsW; ResAW; StmtW; TermW; FnTy)

    typed : ∀ e → tyB e ≡ True → T.TypedW e
    typed e h = record
      { tw-w = widthOf e ; tw-ty = typedE-ok e (&&-l (typedE e) _ h)
      ; tw-input = λ r i → nf (regName r) (all-R (λ r → nfB (regName r)) (regsOf e) (&&-r (typedE e) _ h) r i) }

    wid : ∀ (m : HM.Maybe Reg) r → widB m r ≡ True → ∀ q → m ≡ HM.Just q → regW r ≡ regW q
    wid (HM.Just q) r h .q refl = eqW-sound (regW r) (regW q) h

    virt-in : ∀ (v e : Bool) → (not v || e) ≡ True → v ≡ True → e ≡ True
    virt-in True e h refl = h

    stmt-ty : ∀ asg s → stmtB pq asg s ≡ True → T.StmtW asg s
    stmt-ty asg (Assign r e) h = record
      { aw-ty = subst (e ∶_) (eqW-sound (widthOf e) (regW r) (&&-r (typedE e) _ h1)) (typedE-ok e (&&-l (typedE e) _ h1))
      ; aw-input = λ q i → nf (regName q) (all-R (λ r → nfB (regName r)) (regsOf e) (&&-l (inB e) _ h2) q i)
      ; aw-nf = nf (regName r) (&&-l (nfB (regName r)) _ h3)
      ; aw-nr = λ b → no-ret (regName r) b
      ; aw-asg = virt-in (pcVirtual pq (regName r)) _ (&&-l (not (pcVirtual pq (regName r)) || elem (regName r) asg) _ h4)
      ; aw-w = λ q _ e → wid (pcRegAt pq (regName r)) r (&&-r (not (pcVirtual pq (regName r)) || elem (regName r) asg) _ h4) q e }
      where
        h1 = &&-l (typedE e && eqW (widthOf e) (regW r)) _ h
        h2 = &&-r (typedE e && eqW (widthOf e) (regW r)) _ h
        h3 = &&-r (inB e) _ h2
        h4 = &&-r (nfB (regName r)) _ h3
    stmt-ty asg (Store a e)  h = typed a (&&-l (tyB a) _ h) , typed e (&&-r (tyB a) _ h)
    stmt-ty asg (Call t c args rs) h =
      typed t (&&-l (tyB t) _ h) , (λ e i → arg e (nm-map argVal args i)) , over , (λ r i → areg r (nm-map argReg args i)) , from , fixed
      where
        ha = &&-l (argsB args) _ (&&-r (tyB t) _ h)
        hr = &&-r (argsB args) _ (&&-r (tyB t) _ h)
        ch = changedOf pq c rs
        ov : Res → List String
        ov x = pcOverlaps pq (regName (resVar x))
        r1 : ∀ x → NM.In x rs → resB pq ch x ≡ True
        r1 x i = all-nm (resB pq ch) rs hr i
        r2 : ∀ x → NM.In x rs → _
        r2 x i = &&-r (elem (regName (resReg x)) ch) _ (r1 x i)
        arg : ∀ e → Σ Arg (λ a → In a args × (e ≡ argVal a)) → T.TypedW e
        arg .(argVal a) (a , j , refl) = typed (argVal a) (&&-l (tyB (argVal a)) _ (all-in (λ a → tyB (argVal a) && nfB (regName (argReg a))) args ha j))
        areg : ∀ r → Σ Arg (λ a → In a args × (r ≡ argReg a)) → NF (regName r)
        areg .(argReg a) (a , j , refl) = nf (regName (argReg a)) (&&-r (tyB (argVal a)) _ (all-in (λ a → tyB (argVal a) && nfB (regName (argReg a))) args ha j))
        over : T.ResW rs
        over x i n m = not-F (&&-l (not (pcVirtual pq n)) _ hn) , nf n (&&-r (not (pcVirtual pq n)) _ hn)
          where
            hn = all-name (λ n → not (pcVirtual pq n) && nfB n) (ov x) n
                   (&&-l (all (λ n → not (pcVirtual pq n) && nfB n) (ov x)) _
                     (&&-r (all (λ nv → not (elem (HT.fst nv) (ov x))) (pcModesAtCalls pq)) _ (r2 x i))) m
        from : ∀ x → NM.In x rs → elem (regName (resReg x)) ch ≡ True
        from x i = &&-l (elem (regName (resReg x)) ch) _ (r1 x i)
        fixed : ∀ x → NM.In x rs → ∀ nv → NM.In nv (pcModesAtCalls pq) → elem (HT.fst nv) (ov x) ≡ False
        fixed x i nv j = not-F (all-nm (λ nv → not (elem (HT.fst nv) (ov x))) (pcModesAtCalls pq) (&&-l (all (λ nv → not (elem (HT.fst nv) (ov x))) (pcModesAtCalls pq)) _ (r2 x i)) j)
    stmt-ty asg Ret           h = tt
    stmt-ty asg (Goto _)      h = tt
    stmt-ty asg (IfGoto _ _)  h = tt
    stmt-ty asg (Switch _ _)  h = tt
    stmt-ty asg (Intrinsic _) h = tt
    stmt-ty asg (Comment _)   h = tt
    stmt-ty asg (Todo _ _)    h = tt

    fn-ty : ∀ bs → fnB pq bs ≡ True → T.FnTy bs
    fn-ty bs h = record
      { ft-nodup = once-ok bs (&&-l (onceB bs) _ h)
      ; ft-stmts = λ b i s j → stmt-ty asg s (all-nm (stmtB pq asg) (bStmts b) (&&-l (all (stmtB pq asg) (bStmts b)) _ (hb b i)) j)
      ; ft-term  = λ b i e j → typed e (all-nm tyB (termExprs (bTerm b)) (&&-r (all (stmtB pq asg) (bStmts b)) _ (hb b i)) j) }
      where
        asg = assigned pq bs
        hb : ∀ b → In b bs → blockB pq asg b ≡ True
        hb b i = all-in (blockB pq asg) bs (&&-r (onceB bs) _ h) i

  -- a function that passes in both configurations
  fn-ok : ∀ bs → fnB pc bs ≡ True → fnB (modesReal pc) bs ≡ True → PropStage.Fn.FnOK cfg F RFof P E progP progQ pc selfPart spAll spNV FO pp bs
  fn-ok bs h h′ = record
    { fo-ty₁  = Ty.fn-ty pc pm bs h
    ; fo-ty₂  = Ty.fn-ty (modesReal pc) pm bs h′
    ; fo-read = λ a b l → block-reads pc bs h b (found a b l) }
    where
      found : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → In b bs
      found a b l = lookup-in bStart a bs b l
