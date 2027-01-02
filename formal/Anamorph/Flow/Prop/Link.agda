-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Propagation, linked:
-- its relations at the call rule's ends, and that the rule keeps them.
--
-- The output reads a kept flag's copy where the input reads the flag, and
-- keeps flags in their copies: so the two runs are related where the
-- names are not propagation's (Fresh), and the copies hold the flags
-- (InvF). At a call: the stack pointer, sp0 and memory alike (what a call
-- depends on, Sem.CallDep), the arguments' registers not propagation's;
-- after it, each name the convention clobbers, or that was alike, alike
-- (CallDep's Dep). At a callee's entry: alike but at propagation's names,
-- the copies holding the flags (the output's run starts with them
-- written: Entry), the modes as the convention fixes them. At a jump out:
-- memory and the machine's registers but those no interface has (flags);
-- at a return, its registers.
module Anamorph.Flow.Prop.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_)
open import Haskell.Prim using (magic)
import Haskell.Prelude as HP
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_)
import Data.Bool.Base as DB
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers; lcAll; lcOverlaps)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; RegFile; module RegFile; Name; done)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Compose using (Back; EndKept; Good; Pass; same-end)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Link
open import Anamorph.Flow.Sem.CallDep using (module CallDep)
open import Anamorph.Flow.Sem.CallSpecs using (or-l)
open import Anamorph.Flow.Sem.Ret using (SameLen; writes-or; retR-len)
open import Anamorph.Flow.Prop using (PropCfg; pcRegAt; keptFlag)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Prop.Entry using (module EntryCopies)
open import Anamorph.Prim.Names using (lookupM; memberN)
open import Anamorph.Prim.Names.Laws using (_∈N_; &&-T; if-T; if-F)
open import Anamorph.Flow.Prop using (propagateModes; propagateChecked; modesReal; pcModes)
open import Anamorph.Flow.Prop.GraphSim using (m→n; n→m)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fRet; fEnd; fOut; fCut)
open import Anamorph.Flow.Sem.SameP using (module SameP; module ReadsOf)
open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)
open import Anamorph.Flow.Prop using (notElem) renaming (Env to PEnv)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
import Anamorph.Prim.Names.NameMaps as NM
open import Anamorph.Flow.Live using (lcMachine; byAddr; lcSigs)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (World; sigAt)
open import Anamorph.IR.Stmt using (Res; resVar)
open import Anamorph.Flow.Prop using (pcClobbers; pcOverlaps; pcVirtual; pcModesAtCalls; pcMachine; changedOf; callChanges)
open import Anamorph.Flow.Prop.Stmts using (in-cm-intro)
open import Anamorph.Flow.Prop.Flags using (in-++ˡ)
open import Anamorph.Flow.Prop.Rel using (T≢F′)
open import Anamorph.Flow.Prop.Copy using (module Copy)
open import Anamorph.Flow.Prop.Assign using (Links; l-overlaps)
open import Anamorph.Flow.Prop.Splits using (module Splits)
open import Anamorph.Flow.Prop.Stmts using (module Stmts; in-elem; elem-in; in-concatMap)
open import Anamorph.Flow.Prop.Flags using (in-++-inv; in-map-inv)
open import Anamorph.Flow.Sem.Worlds using (module ProgKeep)
open import Anamorph.IR.Simplify using (cnst)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.IR.Simplify.Typing using (cnst-t)
open import Anamorph.Flow.Prop using (modesAtCalls; assigned; MkBind; widthsOK; modesOK; cleanOut; propagateAll)
open import Anamorph.Flow.Prop.Values using (module PropValues)
open import Anamorph.Flow.Prop.Stmts using (in-fromList; one-in; hjust-inj)
open import Anamorph.Flow.Prop.Seeds using (NoDupK)
import Anamorph.Flow.Prop.Theorem as PT
open import Anamorph.Prim.Names using (emptyNM; AddrMap)
open import Data.Maybe.Base using (Maybe; nothing; _>>=_)

module PropLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (progP progQ : List Func) (pc : PropCfg)
  -- what a call depends on (CallDep's laws of the model), of the input
  (selfPart : SelfPart cfg)
  -- the kept flags, listed; FreshOK's laws of propagation's names (Entry)
  (flags    : List String)
  (flagsAll : ∀ k → keptFlag pc k ≡ True → In k flags)
  (freshOwn : ∀ n m → Rels.Fresh cfg pc F (RFof 0) m → n ∈N lcOverlaps cfg m → n ≡ m)
  (flagInj  : ∀ a b → keptFlag pc a ≡ True → Anamorph.Flow.Prop.flagVar a ≡ Anamorph.Flow.Prop.flagVar b → a ≡ b)
  (flagFit  : ∀ t k q → pcRegAt pc k ≡ HM.Just q → RegFile.Fits (RFof t) (MkReg (Anamorph.Flow.Prop.flagVar k) (regW q)))
  -- the interface's names, and the machine's: not propagation's
  (spNF   : Rels.Fresh cfg pc F (RFof 0) (regName (pSp P)) → ⊥)
  (linkNF : ∀ l → pLink P ≡ HM.Just l → Rels.Fresh cfg pc F (RFof 0) (regName l) → ⊥)
  (modesNF : ∀ r v → In (r HT., v) (pModes P) → Rels.Fresh cfg pc F (RFof 0) (regName r) → ⊥)
  (allNF  : ∀ n → n ∈N lcAll cfg → Rels.Fresh cfg pc F (RFof 0) n → ⊥)
  -- the stack pointer is a machine register some interface has
  (spAll : regName (pSp P) ∈N lcAll cfg)
  (spNV  : pVirtual P (regName (pSp P)) ≡ False) where
  -- (what is of no file: the names propagation makes, the copies' values)
  RF₀ : RegFile cfg
  RF₀ = RFof 0
  open ProgEval cfg F using (evalR; coveredB)
  open Rels cfg pc F RF₀ using (Fresh; InVar; not-shaped)
  open CallDep cfg F RFof P E progP selfPart
    using (Agree; agree; Dep; d-mem; d-regs; d-ok₁; d-ok₂; enter-agree; base-agree; leave-dep; extDone-dep; ext-dep)
  open LeaveSame cfg F RFof P E progP using (leave-same)
  -- (the copies, in the file of the function at t)
  open module EC (t : ℕ) = EntryCopies cfg pc F (RFof t) flags flagsAll freshOwn flagInj (flagFit t) using (copies; copies-ok; copies-nf; copies-inv)
  module P₀ = Prog cfg F RFof P E progP
  module Q₀ = Prog cfg F RFof P E progQ
  open P₀ using (OkAt)

  -- Not a name propagation makes.
  NF : Name → Set
  NF n = Fresh n → ⊥

  sp0NF : NF sp0Name
  sp0NF = not-shaped sp0Name refl

  ArgsNF : List Reg → Set
  ArgsNF gs = ∀ r → NM.In r gs → Fresh (regName r) → ⊥

  -- The copies hold the flags.
  InvP : St → St → Set
  InvP σ τ = ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → InVar σ τ k q

  -- -------------------------------------------------------------------------
  -- The relations

  CallP : ℕ → St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallP k σ args avs τ args′ avs′ = Agree σ τ × (OkAt k (regs τ) × (ArgsNF args × ((args ≡ args′) × (avs ≡ avs′))))

  EntryP : ℕ → St → St → Set
  EntryP k σ τ = OkAt k (regs σ) × (OkAt k (regs τ) × (SameMem σ τ × ((∀ n → NF n → regs σ n ≡ regs τ n) × (InvP σ τ × P₀.ModesIn σ))))

  OutP : ℕ → St → St → Set
  OutP _ σ τ = SameMem σ τ × (∀ n → n ∈N lcAll cfg → pVirtual P n ≡ False → regs σ n ≡ regs τ n)

  RetP : ℕ → List Name → St → St → Set
  RetP _ rs σ τ = (∀ n → elem n rs ≡ True → regs σ n ≡ regs τ n) × SameMem σ τ

  RetFP : ℕ → List Name → List Arg → St → List Arg → St → Set
  RetFP _ rs xs σ xs′ τ =
    (map argReg xs ≡ map argReg xs′)
    × ((∀ vs → evalR σ (map argVal xs) ≡ just vs → evalR τ (map argVal xs′) ≡ just vs)
    × ((∀ n → elem n rs ≡ True → coveredB (map argReg xs) n ≡ True ⊎ regs σ n ≡ regs τ n)
    × SameMem σ τ))

  AfterP : ℕ → Conv → St → St → St → St → Set
  AfterP k c σ τ σ′ τ′ = Dep k c σ τ σ′ τ′

  open Link cfg F RFof P E progP progQ CallP EntryP OutP RetP RetFP AfterP public

  -- as the passes compose (Sem.Compose)
  callP-refl : ∀ k σ args avs → OkAt k (regs σ) → ArgsNF args → CallP k σ args avs σ args avs
  callP-refl k σ args avs o an = agree refl refl (λ a → refl) , o , an , refl , refl

  endP : ∀ {B} → (∀ c n → B c n ≡ True → P₀.clobB c n ≡ True) → EndKept B AfterP
  endP hB {c = c} d = same-end (d-mem d) (λ n h → d-regs d n (inj₁ (hB c n h)))

  -- -------------------------------------------------------------------------
  -- What is read at an entry reads alike where the copies are written.

  reads-nf : ∀ r v σ τ → NF (regName r) → (∀ n → NF n → regs τ n ≡ regs σ n) → P₀.ReadsAs r v σ → P₀.ReadsAs r v τ
  reads-nf r v σ τ nf h q = trans (cong (mod2 (bits (regW r))) (h (regName r) nf)) q

  arg-b : ∀ (b : Bool) g v σ τ → NF (regName g) → (∀ n → NF n → regs τ n ≡ regs σ n)
        → DB.if b then ⊤ else P₀.ReadsAs g v σ → DB.if b then ⊤ else P₀.ReadsAs g v τ
  arg-b True  g v σ τ nf h q = tt
  arg-b False g v σ τ nf h q = reads-nf g v σ τ nf h q

  args-nf : ∀ gs vs σ τ → ArgsNF gs → (∀ n → NF n → regs τ n ≡ regs σ n) → P₀.ArgsIn gs vs σ → P₀.ArgsIn gs vs τ
  args-nf []       _        σ τ an h q        = tt
  args-nf (g ∷ gs) []       σ τ an h q        = tt
  args-nf (g ∷ gs) (v ∷ vs) σ τ an h (q , qs) =
    arg-b (regName g == "@sp") g v σ τ (an g NM.in-here) h q , args-nf gs vs σ τ (λ r i → an r (NM.in-there i)) h qs

  link-nf : ∀ tv (m : HM.Maybe Reg) σ τ → pLink P ≡ m → (∀ n → NF n → regs τ n ≡ regs σ n)
          → HM.maybe ⊤ (λ l → P₀.ReadsAs l (raOf E tv) σ) m → HM.maybe ⊤ (λ l → P₀.ReadsAs l (raOf E tv) τ) m
  link-nf tv HM.Nothing  σ τ e h q = tt
  link-nf tv (HM.Just l) σ τ e h q = reads-nf l (raOf E tv) σ τ (linkNF l e) h q

  modes-nf : ∀ σ τ → (∀ n → NF n → regs τ n ≡ regs σ n) → P₀.ModesIn σ → P₀.ModesIn τ
  modes-nf σ τ h mi r v i = reads-nf r v σ τ (modesNF r v i) h (mi r v i)

  copies-at : ∀ t σ n → NF n → regs (copies t σ) n ≡ regs σ n
  copies-at t σ n nf = copies-nf t σ n nf

  enter-copies : ∀ {tv τ args avs c σi} → ArgsNF args → P₀.Enter tv τ args avs c σi → Q₀.Enter tv τ args avs c (copies tv σi)
  enter-copies {tv} {τ} {args} {avs} {c} {σi} an (eb , ok , ai , rs , r0 , li , mi , ps) =
    eb , copies-ok tv σi ok , args-nf args avs σi (copies tv σi) an (copies-at tv σi) ai ,
    reads-nf (pSp P) _ σi (copies tv σi) spNF (copies-at tv σi) rs , reads-nf P₀.sp0R _ σi (copies tv σi) sp0NF (copies-at tv σi) r0 ,
    link-nf tv (pLink P) σi (copies tv σi) refl (copies-at tv σi) li , modes-nf σi (copies tv σi) (copies-at tv σi) mi , ps

  entry-copies : ∀ t σ → OkAt t (regs σ) → P₀.ModesIn σ → EntryP t σ (copies t σ)
  entry-copies t σ ok mi = ok , copies-ok t σ ok , (λ a → refl) , (λ n nf → sym (copies-nf t σ n nf)) , copies-inv t σ ok , mi

  -- -------------------------------------------------------------------------
  -- The call rule keeps the relations.

  enterR : ∀ {k tv args avs args′ avs′ c σ τ σi} → CallP k σ args avs τ args′ avs′ → P₀.Enter tv σ args avs c σi
         → Σ St (λ τi → Q₀.Enter tv τ args′ avs′ c τi × EntryP tv σi τi)
  enterR {k} {tv} {args} {avs} {c = c} {σ} {τ} {σi} (A , ok₂ , an , refl , refl) Ei =
    copies tv σi ,
    enter-copies {tv} {τ} {args} {avs} {c} {σi} an (enter-agree {tv} {args} {avs} {c} {σ} {τ} {σi} A Ei) ,
    entry-copies tv σi (proj₁ (proj₂ Ei)) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ Ei)))))))

  leaveR : ∀ {k tv f args avs args′ avs′ c σ τ σe τe σ′} → lookupM (+ tv) P₀.byEntry ≡ HM.Just f
         → CallP k σ args avs τ args′ avs′ → RetP tv (fRets f) σe τe → P₀.Leave k c (fRets f) (P₀.callerBase σ args avs) σ σe σ′
         → Σ St (λ τ′ → Q₀.Leave k c (fRets f) (Q₀.callerBase τ args′ avs′) τ τe τ′ × AfterP k c σ τ σ′ τ′)
  leaveR {k} {tv} {f} {args} {avs} {c = c} {σ} {τ} {σe} {τe} {σ′} h (A , ok₂ , _ , refl , refl) (hr , hm) L =
    leave-dep {k} {tv} {f} {c} {P₀.callerBase σ args avs} {P₀.callerBase τ args avs} {σ} {τ} {τe} {σ′} h (base-agree args avs A) ok₂
      (leave-same {k} {c} {fRets f} {P₀.callerBase σ args avs} {P₀.callerBase σ args avs} {σ} {σ} {σe} {τe} {σ′} refl (λ n → refl) hr hm L)

  ext-fin : ∀ {k tv args avs c σ τ σ′ ev} → lookupM (+ tv) Q₀.byEntry ≡ HM.Nothing
          → Σ St (λ τ′ → P₀.ExtDone k tv args avs c τ τ′ ev × Dep k c σ τ σ′ τ′)
          → Σ St (λ τ′ → Q₀.ExtDone k tv args avs c τ τ′ ev × Dep k c σ τ σ′ τ′)
  ext-fin hq (τ′ , (_ , X , e) , D) = τ′ , (hq , X , e) , D

  extR : ∀ {k tv args avs args′ avs′ c σ τ σ′ ev} → CallP k σ args avs τ args′ avs′ → P₀.ExtDone k tv args avs c σ σ′ ev
       → lookupM (+ tv) Q₀.byEntry ≡ HM.Nothing → Σ St (λ τ′ → Q₀.ExtDone k tv args′ avs′ c τ τ′ ev × AfterP k c σ τ σ′ τ′)
  extR {k} {tv} {args} {avs} {c = c} {σ} {τ} {σ′} {ev} (A , ok₂ , _ , refl , refl) d hq =
    ext-fin {k} {tv} {args} {avs} {c} {σ} {τ} {σ′} {ev} hq (extDone-dep {k} {tv} {args} {avs} {c} {σ} {τ} {σ′} {ev} A ok₂ d)

  entry-agree : ∀ {t σ τ} → EntryP t σ τ → Agree σ τ
  entry-agree (_ , _ , hm , hr , _ , _) = agree (cong (mod2 P₀.spW) (hr _ spNF)) (cong (mod2 P₀.spW) (hr sp0Name sp0NF)) hm

  et-up : ∀ {tv b τ σe} {r : List (Reg HT.× ℕ) HT.× (ℕ → ℤ)} {σ}
        → Σ St (λ τe → Q₀.ExtLeave tv (Std []) r b τ τe × Dep tv (Std []) σ τ σe τe)
        → Σ St (λ τe → Q₀.ExtLeave tv (Std []) r b τ τe × RetP tv (lcClobbers cfg (Std [])) σe τe)
  et-up (τe , X , D) = τe , X , (λ n h → d-regs D n (inj₁ (or-l {elem n (lcClobbers cfg (Std []))} {P₀.partOfAny n (lcClobbers cfg (Std []))} h))) , d-mem D

  extTail : ∀ {tv σ τ σe} → EntryP tv σ τ → P₀.ExtLeave tv (Std []) (ext E tv [] (mod2 P₀.spW (P₀.spOf σ)) (bytes σ)) (P₀.spOf σ) σ σe
          → Σ St (λ τe → Q₀.ExtLeave tv (Std []) (ext E tv [] (mod2 Q₀.spW (Q₀.spOf τ)) (bytes τ)) (Q₀.spOf τ) τ τe × RetP tv (lcClobbers cfg (Std [])) σe τe)
  extTail {tv} {σ} {τ} {σe} R X =
    et-up {tv} {Q₀.spOf τ} {τ} {σe} {ext E tv [] (mod2 Q₀.spW (Q₀.spOf τ)) (bytes τ)} {σ}
      (ext-dep {tv} {Std []} {tv} {[]} {mod2 P₀.spW (P₀.spOf σ)} {mod2 P₀.spW (P₀.spOf τ)} {bytes σ} {bytes τ} {P₀.spOf σ} {P₀.spOf τ} {σ} {τ} {σe}
               (cong (mod2 P₀.spW) (proj₁ (proj₂ (proj₂ (proj₂ R))) _ spNF)) (proj₁ (proj₂ (proj₂ R)))
               (cong (mod2 P₀.spW) (proj₁ (proj₂ (proj₂ (proj₂ R))) _ spNF)) (proj₁ (proj₂ R)) X)

  ret-regs : ∀ t (rs : List Name) (gs gs′ : List Reg) (vs : List ℕ) {σ τ : St} → gs ≡ gs′ → SameLen gs vs
           → (∀ n → elem n rs ≡ True → coveredB gs n ≡ True ⊎ regs σ n ≡ regs τ n)
           → ∀ n → elem n rs ≡ True → regs (P₀.retSt t gs vs σ) n ≡ regs (Q₀.retSt t gs′ vs τ) n
  ret-regs t rs gs .gs vs {σ} {τ} refl l hc n h = writes-or cfg F (RFof t) gs vs (regs σ) (regs τ) n l (hc n h)

  retR : ∀ {t rs xs xs′ σ τ vs} → RetFP t rs xs σ xs′ τ → evalR σ (map argVal xs) ≡ just vs
       → Σ (List ℕ) (λ vs′ → evalR τ (map argVal xs′) ≡ just vs′ × RetP t rs (P₀.retSt t (map argReg xs) vs σ) (Q₀.retSt t (map argReg xs′) vs′ τ))
  retR {t} {rs} {xs} {xs′} {σ} {τ} {vs} (hg , hv , hc , hm) ev =
    vs , hv vs ev , ret-regs t rs (map argReg xs) (map argReg xs′) vs {σ} {τ} hg (retR-len cfg F (RFof t) σ xs vs ev) hc , hm

  tailE : ∀ {tv a σ τ σ′} → OutP tv σ τ → P₀.TailEnter a σ σ′ → Σ St (λ τ′ → Q₀.TailEnter a τ τ′ × EntryP a σ′ τ′)
  tailE {tv} {a0} {σ} {τ} {σ′} (hm , hr) (bm , ok , hl , s0 , mi , ps) =
    copies a0 σ′ ,
    ((λ a → trans (bm a) (hm a)) , copies-ok a0 σ′ ok ,
     (λ n i v → trans (copies-nf a0 σ′ n (allNF n i)) (trans (hl n i v) (hr n i v))) ,
     trans (cong (mod2 (bits (regW P₀.sp0R))) (copies-nf a0 σ′ sp0Name sp0NF)) (trans s0 (cong (mod2 P₀.spW) (hr (regName (pSp P)) spAll spNV))) ,
     modes-nf σ′ (copies a0 σ′) (copies-at a0 σ′) mi ,
     subst (λ v → pStack P (mod2 P₀.spW v) ≡ True) (hr (regName (pSp P)) spAll spNV) ps) ,
    entry-copies a0 σ′ ok mi

  -- -------------------------------------------------------------------------
  -- What propagation's proof of a function asks of its code, of no world
  -- (its records are made again in each: Calls.checks).

  module Typing (pq : PropCfg) (FO : FloatsOK cfg F) (pm : pcMachine pq ≡ lcMachine cfg) where
    open Rels cfg pq F RF₀ using (NoRet; FlagW)
    open PropValues cfg pq F RF₀ FO pm using (Input)

    record TypedW (e : Expr) : Set where
      constructor typedW
      field
        tw-w     : W
        tw-ty    : e ∶ tw-w
        tw-input : Input e
    open TypedW public

    record AssignW (asg : List String) (r : Reg) (e : Expr) : Set where
      field
        aw-ty    : e ∶ regW r
        aw-input : Input e
        aw-nf    : Fresh (regName r) → ⊥
        aw-nr    : NoRet (regName r)
        aw-asg   : pcVirtual pq (regName r) ≡ True → elem (regName r) asg ≡ True
        aw-w     : FlagW (regName r) r
    open AssignW public

    ResW : List Res → Set
    ResW rs = ∀ r → NM.In r rs → ∀ n → elem n (pcOverlaps pq (regName (resVar r))) ≡ True → (pcVirtual pq n ≡ False) × (Fresh n → ⊥)

    ArgsW : List Reg → Set
    ArgsW gs = ∀ r → NM.In r gs → Fresh (regName r) → ⊥

    -- A call's results: each read from a register the call changes, set
    -- in a variable over no mode the model fixes at calls.
    ResAW : Conv → List Res → Set
    ResAW c rs = (∀ x → NM.In x rs → elem (regName (resReg x)) (changedOf pq c rs) ≡ True)
               × (∀ x → NM.In x rs → ∀ nv → NM.In nv (pcModesAtCalls pq) → elem (HT.fst nv) (pcOverlaps pq (regName (resVar x))) ≡ False)

    StmtW : List String → Stmt → Set
    StmtW asg (Assign r e)       = AssignW asg r e
    StmtW asg (Store a e)        = TypedW a × TypedW e
    StmtW asg (Call t c args rs) = TypedW t × ((∀ e → NM.In e (map argVal args) → TypedW e) × (ResW rs × (ArgsW (map argReg args) × ResAW c rs)))
    StmtW asg _                  = ⊤

    TermW : Term → Set
    TermW t = ∀ e → NM.In e (termExprs t) → TypedW e

    -- The checks of a function's code that are not computed (typing, and
    -- that no name propagation makes is the program's).
    record FnTy (bs : List Block) : Set where
      field
        ft-nodup : NoDupK bStart bs
        ft-stmts : ∀ b → In b bs → ∀ s → NM.In s (bStmts b) → StmtW (assigned pq bs) s
        ft-term  : ∀ b → In b bs → TermW (bTerm b)
    open FnTy public

  -- -------------------------------------------------------------------------
  -- What propagation's proof of a function assumes of calls (Stmts'
  -- CallOK), from calls that keep the relations at depth k: for the model
  -- pq (propagation's, or with its modes real).

  module Calls (pq : PropCfg) (FO : FloatsOK cfg F) (pm : pcMachine pq ≡ lcMachine cfg) (LKq : Links cfg pq)
    -- (the function at t)
    (t : ℕ)
    (FK0 : Copy.FreshOK cfg pq F (RFof t) (P₀.callsAt 0 t))
    (n-reg : ∀ n r → pcRegAt pq n ≡ HM.Just r → regName r ≡ n)
    (n-rnf : ∀ n r → pcRegAt pq n ≡ HM.Just r → Fresh n → ⊥)
    (n-rnr : ∀ n r → pcRegAt pq n ≡ HM.Just r → Rels.NoRet cfg pq F (RFof t) n)
    -- the convention's clobbers, as the model has them
    (clobEq  : ∀ c → pcClobbers pq c ≡ lcClobbers cfg c)
    (clobNF  : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → Fresh m → ⊥)
    -- a virtual name a clobbered register overlaps, the call wholly clobbers
    (virtClob : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → pcVirtual pq m ≡ True → P₀.clobB c m ≡ True)
    -- the stack pointers: registers the model does not make virtual
    (spNVq  : pcVirtual pq (regName (pSp P)) ≡ False)
    (sp0NVq : pcVirtual pq sp0Name ≡ False)
    -- what a call gives a callee (Sem's call rule): a signature's
    -- parameters, registers the model does not make virtual, not
    -- propagation's names
    (sigsNV : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → (pcVirtual pq (regName p) ≡ False) × (Fresh (regName p) → ⊥))
    -- a mode the model sets at calls: one the convention fixes
    (modesAt : ∀ n v r → NM.In (n HT., v) (pcModesAtCalls pq) → pcRegAt pq n ≡ HM.Just r → In (r HT., mod2 (bits (regW r)) v) (pModes P))
    -- its kept flags are propagation's, its registers the same
    (kept : ∀ k → keptFlag pq k ≡ True → keptFlag pc k ≡ True)
    (rat  : ∀ k → pcRegAt pq k ≡ pcRegAt pc k)
    (k : ℕ) (CS : CallsSim k t) (CC : CallsCut k t) where
    open ProgKeep cfg F RFof P E progP using () renaming (keep-done to keepP)
    open ProgKeep cfg F RFof P E progQ using () renaming (keep-done to keepQ)
    open ProgOk cfg F RFof P E progP using () renaming (done-ok to okP; done-modes to modesP)
    open ProgOk cfg F RFof P E progQ using () renaming (done-ok to okQ)

    Wd Wd′ : World
    Wd  = P₀.callsAt k t
    Wd′ = Q₀.callsAt k t

    -- Of no world: what FreshOK says.
    FK : Copy.FreshOK cfg pq F (RFof t) Wd′
    FK = record
      { fresh-virtual = Copy.fresh-virtual FK0
      ; fresh-own     = Copy.fresh-own FK0
      ; flag-inj      = Copy.flag-inj FK0
      ; flag-was      = Copy.flag-was FK0
      ; flag-ret      = Copy.flag-ret FK0
      ; touched-flag  = Copy.touched-flag FK0
      ; touched-fresh = Copy.touched-fresh FK0
      ; kept-name     = Copy.kept-name FK0
      ; fresh-fit     = Copy.fresh-fit FK0
      ; reg-fit       = Copy.reg-fit FK0 }

    module Rq = Rels cfg pq F (RFof t)
    module S = Stmts cfg pq F (RFof t) Wd Wd′ FK FO pm (Splits.splits-ok cfg pq F (RFof t) LKq n-reg n-rnf n-rnr (Copy.reg-fit FK)) LKq
    module T = PT.Theorem cfg pq F (RFof t) Wd Wd′ FK FO pm LKq n-reg n-rnf n-rnr
    open Typing pq FO pm

    -- What a call may change: what its convention clobbers, or its results.
    ov-eq : ∀ x m → NM.In m (pcOverlaps pq x) → m ∈N lcOverlaps cfg x
    ov-eq x m i = subst (λ (l : List Name) → elem m l ≡ True) (l-overlaps LKq x) (in-elem m (pcOverlaps pq x) i)

    chg-in : ∀ c (rs : List Res) x → NM.In x (callChanges pq c rs) → NM.In x (pcClobbers pq c) ⊎ NM.In x (HP.map (λ r → regName (resVar r)) rs)
    chg-in c rs x i = in-++-inv (pcClobbers pq c) (HP.map (λ r → regName (resVar r)) rs) i

    -- a name a clobbered register overlaps: wholly clobbered (a virtual
    -- one), or real, the callers' alike
    cin-b : ∀ c x m σ₁ σ₂ → S.RealSame σ₁ σ₂ → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → (b : Bool) → pcVirtual pq m ≡ b
          → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    cin-b c x m σ₁ σ₂ rsame xi ov True  e = inj₁ (virtClob c x m xi ov e)
    cin-b c x m σ₁ σ₂ rsame xi ov False e = inj₂ (rsame m e (clobNF c x m xi ov))

    clob-in : ∀ c x m σ₁ σ₂ → S.RealSame σ₁ σ₂ → NM.In x (pcClobbers pq c) → m ∈N lcOverlaps cfg x → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    clob-in c x m σ₁ σ₂ rsame i ov =
      cin-b c x m σ₁ σ₂ rsame (subst (λ (l : List Name) → elem x l ≡ True) (clobEq c) (in-elem x (pcClobbers pq c) i)) ov (pcVirtual pq m) refl

    res-same : ∀ (rs : List Res) m x σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → NM.In m (pcOverlaps pq x)
             → Σ Res (λ r → NM.In r rs × x ≡ regName (resVar r)) → regs σ₁ m ≡ regs σ₂ m
    res-same rs m .(regName (resVar r)) σ₁ σ₂ RO rsame om (r , ir , refl) =
      rsame m (proj₁ (RO r ir m (in-elem m _ om))) (proj₂ (RO r ir m (in-elem m _ om)))

    chg-or2 : ∀ c rs m σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → (x : Name) → NM.In m (pcOverlaps pq x)
            → NM.In x (pcClobbers pq c) ⊎ NM.In x (HP.map (λ r → regName (resVar r)) rs) → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    chg-or2 c rs m σ₁ σ₂ RO rsame x om (inj₁ ic) = clob-in c x m σ₁ σ₂ rsame ic (ov-eq x m om)
    chg-or2 c rs m σ₁ σ₂ RO rsame x om (inj₂ ir) = inj₂ (res-same rs m x σ₁ σ₂ RO rsame om (in-map-inv (λ r → regName (resVar r)) x rs ir))

    chg-or1 : ∀ c rs m σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → Σ Name (λ x → NM.In x (callChanges pq c rs) × NM.In m (pcOverlaps pq x))
            → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    chg-or1 c rs m σ₁ σ₂ RO rsame (x , ix , om) = chg-or2 c rs m σ₁ σ₂ RO rsame x om (chg-in c rs x ix)

    chg-or : ∀ c rs m σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → elem m (changedOf pq c rs) ≡ True
           → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    chg-or c rs m σ₁ σ₂ RO rsame h = chg-or1 c rs m σ₁ σ₂ RO rsame (in-concatMap (pcOverlaps pq) (callChanges pq c rs) (elem-in m _ h))

    -- What a clobbered register's write reaches, a call may change.
    mutual
      anyOv-wit : ∀ m xs → P₀.anyOv m xs ≡ True → Σ Name (λ x → NM.In x xs × m ∈N lcOverlaps cfg x)
      anyOv-wit m []       ()
      anyOv-wit m (x ∷ xs) h = aw2 m x xs (memberN m (lcOverlaps cfg x)) refl h

      aw2 : ∀ m x xs (b : Bool) → memberN m (lcOverlaps cfg x) ≡ b → (b || P₀.anyOv m xs) ≡ True
          → Σ Name (λ y → NM.In y (x ∷ xs) × m ∈N lcOverlaps cfg y)
      aw2 m x xs True  e h = x , NM.in-here , e
      aw2 m x xs False e h = proj₁ (anyOv-wit m xs h) , NM.in-there (proj₁ (proj₂ (anyOv-wit m xs h))) , proj₂ (proj₂ (anyOv-wit m xs h))

    touch-chg2 : ∀ c rs m → Σ Name (λ x → NM.In x (lcClobbers cfg c) × m ∈N lcOverlaps cfg x) → elem m (changedOf pq c rs) ≡ True
    touch-chg2 c rs m (x , ix , o) =
      in-elem m _ (in-cm-intro (pcOverlaps pq) x (callChanges pq c rs)
        (in-++ˡ x (pcClobbers pq c) (HP.map (λ r → regName (resVar r)) rs) (subst (λ (l : List Name) → NM.In x l) (sym (clobEq c)) ix))
        (elem-in m (pcOverlaps pq x) (subst (λ (l : List Name) → elem m l ≡ True) (sym (l-overlaps LKq x)) o)))

    touch-chg : ∀ c rs m → P₀.touchB c m ≡ True → elem m (changedOf pq c rs) ≡ True
    touch-chg c rs m h = touch-chg2 c rs m (anyOv-wit m (lcClobbers cfg c) h)

    not-touch : ∀ c rs m → (b : Bool) → P₀.touchB c m ≡ b → elem m (changedOf pq c rs) ≡ False → P₀.touchB c m ≡ False
    not-touch c rs m True  e h = magic (T≢F′ (trans (sym (touch-chg c rs m e)) h))
    not-touch c rs m False e h = e

    -- No name propagation makes: a call changes none.
    fresh-res : ∀ (rs : List Res) n x → S.ResOK rs → Fresh n → NM.In n (pcOverlaps pq x) → Σ Res (λ r → NM.In r rs × x ≡ regName (resVar r)) → ⊥
    fresh-res rs n .(regName (resVar r)) RO fr om (r , ir , refl) = proj₂ (RO r ir n (in-elem n _ om)) fr

    fresh-or2 : ∀ c rs n → S.ResOK rs → Fresh n → (x : Name) → NM.In n (pcOverlaps pq x)
              → NM.In x (pcClobbers pq c) ⊎ NM.In x (HP.map (λ r → regName (resVar r)) rs) → ⊥
    fresh-or2 c rs n RO fr x om (inj₁ ic) =
      clobNF c x n (subst (λ (l : List Name) → elem x l ≡ True) (clobEq c) (in-elem x (pcClobbers pq c) ic)) (ov-eq x n om) fr
    fresh-or2 c rs n RO fr x om (inj₂ ir) = fresh-res rs n x RO fr om (in-map-inv (λ r → regName (resVar r)) x rs ir)

    fresh-or : ∀ c rs n → S.ResOK rs → Fresh n → Σ Name (λ x → NM.In x (callChanges pq c rs) × NM.In n (pcOverlaps pq x)) → ⊥
    fresh-or c rs n RO fr (x , ix , om) = fresh-or2 c rs n RO fr x om (chg-in c rs x ix)

    fresh-b : ∀ c rs n → S.ResOK rs → Fresh n → (b : Bool) → elem n (changedOf pq c rs) ≡ b → elem n (changedOf pq c rs) ≡ False
    fresh-b c rs n RO fr True  e = magic (fresh-or c rs n RO fr (in-concatMap (pcOverlaps pq) (callChanges pq c rs) (elem-in n _ e)))
    fresh-b c rs n RO fr False e = e

    -- At a call: what the call depends on, alike.
    call-p : ∀ {σ₁ σ₂ gs avs} → S.ArgsNF gs → SameMem σ₁ σ₂ → S.RealSame σ₁ σ₂ → OkAt t (regs σ₂) → CallP t σ₁ gs avs σ₂ gs avs
    call-p AN sm rsame ok₂ =
      agree (cong (mod2 P₀.spW) (rsame (regName (pSp P)) spNVq spNF)) (cong (mod2 P₀.spW) (rsame sp0Name sp0NVq sp0NF)) sm ,
      ok₂ , AN , refl , refl

    gives-of : ∀ {tv gs avs c rs σ₁ σ₂ σ₁′ e} → S.ResOK rs → S.RealSame σ₁ σ₂ → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ₂ σ₂′ e × Dep t c σ₁ σ₂ σ₁′ σ₂′)
             → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ₂ σ₂′ e × S.Gives c rs σ₁′ σ₂′)
    gives-of {c = c} {rs} {σ₁} {σ₂} RO rsame (σ₂′ , d , D) = σ₂′ , d , S.gives (d-mem D) (λ m h → d-regs D m (chg-or c rs m σ₁ σ₂ RO rsame h))

    -- A constant, evaluated.
    cnst-ev : ∀ σ w v → Rq.ev σ (cnst w v) ≡ just (mod2 (bits w) v)
    cnst-ev σ w v = cong just (trans (cong (mod2 (bits w)) (mod2I-okW w v)) (mod2-mod2 (bits w) v))

    mode-at : ∀ n v r {tv gs avs c σ σ′ e} → NM.In (n HT., v) (pcModesAtCalls pq) → pcRegAt pq n ≡ HM.Just r
            → elem n (pcClobbers pq c) ≡ True → done Wd tv gs avs c σ σ′ e → Rq.ev σ′ (RegE r) ≡ Rq.ev σ′ (cnst (regW r) v)
    mode-at n v r {c = c} {σ′ = σ′} i eq cl d =
      trans (cong just (modesP k d r _ (modesAt n v r i eq)
                          (subst (λ z → P₀.clobB c z ≡ True) (sym (n-reg n r eq))
                                 (or-l {elem n (lcClobbers cfg c)} {P₀.partOfAny n (lcClobbers cfg c)} (subst (λ (l : List Name) → elem n l ≡ True) (clobEq c) cl)))))
            (sym (cnst-ev σ′ (regW r) v))

    callOK : S.CallOK
    callOK = record
      { c-ok₁   = λ d _ → okP k d
      ; c-ok₂   = λ d _ → okQ k d
      ; c-keep₁ = λ {tv} {gs} {avs} {c} rs n d h → keepP k n d (not-touch c rs n (P₀.touchB c n) refl h)
      ; c-keep₂ = λ {tv} {gs} {avs} {c} rs n d h → keepQ k n d (not-touch c rs n (P₀.touchB c n) refl h)
      ; c-step  = λ rs RO AN sm rsame ok₂ d → gives-of RO rsame (CS (call-p AN sm rsame ok₂) d)
      ; c-cut   = λ AN sm rsame ok₂ k′ → CC (call-p AN sm rsame ok₂) k′
      ; c-reg   = n-reg
      ; c-rnf   = n-rnf
      ; c-rnr   = n-rnr
      ; c-mode  = mode-at
      ; c-fresh = λ c rs n RO fr → fresh-b c rs n RO fr (elem n (changedOf pq c rs)) refl
      ; c-sigs  = sigsNV }

    -- ---------------------------------------------------------------------
    -- The code's checks, in this world.

    typed-at : ∀ {e} → TypedW e → S.Typed e
    typed-at t = record { t-w = tw-w t ; t-ty = tw-ty t ; t-input = tw-input t }

    stmt-at : ∀ asg s → StmtW asg s → S.StmtIn asg s
    stmt-at asg (Assign r e) a = record { a-ty = aw-ty a ; a-input = aw-input a ; a-nf = aw-nf a ; a-nr = aw-nr a ; a-asg = aw-asg a ; a-w = aw-w a }
    stmt-at asg (Store a e) (ta , te) = typed-at ta , typed-at te
    stmt-at asg (Call t c args rs) (tt′ , ta , ro , an , ra) =
      typed-at tt′ , (λ e i → typed-at (ta e i)) , ro , an , record { ra-ch = proj₁ ra ; ra-modes = proj₂ ra }
    stmt-at asg Ret           h = tt
    stmt-at asg (Goto _)      h = tt
    stmt-at asg (IfGoto _ _)  h = tt
    stmt-at asg (Switch _ _)  h = tt
    stmt-at asg (Intrinsic _) h = tt
    stmt-at asg (Comment _)   h = tt
    stmt-at asg (Todo _ _)    h = tt

    checks : ∀ entry seeds bs → widthsOK pq bs ≡ True → modesOK pq (assigned pq bs) entry bs seeds ≡ True
           → all (cleanOut pq (assigned pq bs)) (propagateAll pq entry seeds bs) ≡ True → FnTy bs → T.Fn.Checks callOK entry seeds bs
    checks entry seeds bs w m c ft = record
      { ch-widths = w ; ch-modes = m ; ch-clean = c ; ch-nodup = ft-nodup ft
      ; ch-stmts = λ b i s j → stmt-at (assigned pq bs) s (ft-stmts ft b i s j)
      ; ch-term = λ b i e j → typed-at (ft-term ft b i e j) }

    -- ---------------------------------------------------------------------
    -- At a function's entry: what propagation's proof starts from.

    keeps-at : ∀ {σ τ} asg → EntryP t σ τ → Rq.Keeps asg emptyNM σ τ
    keeps-at asg (ok₁ , ok₂ , hm , hr , I , mi) = record
      { r-mem = hm ; r-ok₁ = ok₁ ; r-ok₂ = ok₂
      ; r-real = λ n _ nf → hr n nf
      ; r-unas = λ n v _ → hr n (λ fr → T≢F′ (trans (sym v) (Copy.fresh-virtual FK0 n fr)))
      ; r-bind = λ k b ()
      ; r-flag = λ k q kf rq _ → inj₁ (I k q (kept k kf) (trans (sym (rat k)) rq)) }

    inv-at : ∀ {σ τ} → EntryP t σ τ → ∀ k q → keptFlag pq k ≡ True → pcRegAt pq k ≡ HM.Just q → InVar σ τ k q
    inv-at (_ , _ , _ , _ , I , _) k q kf rq = I k q (kept k kf) (trans (sym (rat k)) rq)

    bind-eq : ∀ {k b σ τ} n v r → pcRegAt pq n ≡ HM.Just r → NM.In (n HT., v) (pcModesAtCalls pq) → P₀.ModesIn σ
            → (k HT., b) ≡ (regName r HT., MkBind r (cnst (regW r) v)) → Rq.BindOK k b σ τ
    bind-eq {σ = σ} {τ} n v r eq i mi refl = record
      { b-key = refl
      ; b-nf  = λ fr → n-rnf n r eq (subst Fresh (n-reg n r eq) fr)
      ; b-nr  = subst (Rq.NoRet) (sym (n-reg n r eq)) (n-rnr n r eq)
      ; b-ty  = cnst-t (regW r) v
      ; b-w   = λ q _ rq → cong regW (hjust-inj (trans (sym (trans (cong (pcRegAt pq) (n-reg n r eq)) eq)) rq))
      ; b-val = trans (cnst-ev (Rq.hyb σ τ) (regW r) v) (sym (cong just (mi r _ (modesAt n v r i eq))))
      ; b-fit = Copy.reg-fit FK0 n r eq }

    bind-from : ∀ {k b σ τ} n v (m : HM.Maybe Reg) → pcRegAt pq n ≡ m → NM.In (n HT., v) (pcModesAtCalls pq) → P₀.ModesIn σ
              → NM.In (k HT., b) (HP.maybe [] (λ r → (regName r HT., MkBind r (cnst (regW r) v)) ∷ []) m) → Rq.BindOK k b σ τ
    bind-from n v HM.Nothing  eq i mi ()
    bind-from n v (HM.Just r) eq i mi j = bind-eq n v r eq i mi (one-in j)

    bind-nv : ∀ {k b σ τ} → P₀.ModesIn σ → Σ (String HT.× Integer) (λ nv → NM.In nv (pcModesAtCalls pq)
                × NM.In (k HT., b) (HP.maybe [] (λ r → (regName r HT., MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) (pcRegAt pq (HT.fst nv))))
            → Rq.BindOK k b σ τ
    bind-nv mi ((n HT., v) , i , j) = bind-from n v (pcRegAt pq n) refl i mi j

    modes-at : ∀ {σ τ} → EntryP t σ τ → ∀ k b → NM.Has k b (modesAtCalls pq) → Rq.BindOK k b σ τ
    modes-at (_ , _ , _ , _ , _ , mi) k b h =
      bind-nv mi (in-concatMap (λ nv → HP.maybe [] (λ r → (regName r HT., MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) (pcRegAt pq (HT.fst nv)))
                               (pcModesAtCalls pq) (in-fromList (k HT., b) _ h))

    -- ---------------------------------------------------------------------
    -- How propagation's proof ends, as linking relates ends.

    cons-inv : ∀ (m : Maybe ℕ) (ms : Maybe (List ℕ)) vs → (m >>= λ v → ms >>= λ ws → just (v ∷ ws)) ≡ just vs
             → Σ ℕ (λ v → Σ (List ℕ) (λ ws → (m ≡ just v) × ((ms ≡ just ws) × (vs ≡ v ∷ ws))))
    cons-inv (just v) (just ws) .(v ∷ ws) refl = v , ws , refl , refl , refl
    cons-inv nothing  ms        vs ()
    cons-inv (just v) nothing   vs ()

    RetVals : St → St → (Expr → Expr) → List Arg → Set
    RetVals σ₁ σ₂ g xs = ∀ a → NM.In a xs → ∀ {v} → Rq.ev σ₁ (argVal a) ≡ just v → Rq.ev σ₂ (g (argVal a)) ≡ just v

    mutual
      ret-vals : ∀ σ₁ σ₂ (g : Expr → Expr) (xs : List Arg) → RetVals σ₁ σ₂ g xs
               → ∀ vs → evalR σ₁ (map argVal xs) ≡ just vs → evalR σ₂ (map argVal (map (λ a → MkArg (argReg a) (g (argVal a))) xs)) ≡ just vs
      ret-vals σ₁ σ₂ g []       hv vs e = e
      ret-vals σ₁ σ₂ g (x ∷ xs) hv vs e = ret-vals2 σ₁ σ₂ g x xs hv vs (cons-inv _ _ vs e)

      ret-vals2 : ∀ σ₁ σ₂ (g : Expr → Expr) x (xs : List Arg) → RetVals σ₁ σ₂ g (x ∷ xs) → ∀ vs
                → Σ ℕ (λ v → Σ (List ℕ) (λ ws → (Rq.ev σ₁ (argVal x) ≡ just v) × ((evalR σ₁ (map argVal xs) ≡ just ws) × (vs ≡ v ∷ ws))))
                → evalR σ₂ (map argVal (map (λ a → MkArg (argReg a) (g (argVal a))) (x ∷ xs))) ≡ just vs
      ret-vals2 σ₁ σ₂ g x xs hv .(v ∷ ws) (v , ws , e1 , e2 , refl) =
        cong₂ (λ p q → p >>= λ v′ → q >>= λ ws′ → just (v′ ∷ ws′)) (hv x NM.in-here e1)
              (ret-vals σ₁ σ₂ g xs (λ a i → hv a (NM.in-there i)) ws e2)

    ret-regs-eq : ∀ (g : Expr → Expr) (xs : List Arg) → map argReg xs ≡ map argReg (map (λ a → MkArg (argReg a) (g (argVal a))) xs)
    ret-regs-eq g []       = refl
    ret-regs-eq g (x ∷ xs) = cong (argReg x ∷_) (ret-regs-eq g xs)

    -- (rs: the function's returns, real registers not propagation's; pv:
    -- a register no interface lacks is real)
    fin-of : ∀ entry seeds bs rs → (∀ n → elem n rs ≡ True → (pcVirtual pq n ≡ False) × NF n)
           → (∀ n → pVirtual P n ≡ False → pcVirtual pq n ≡ False)
           → ∀ {fin fin′} → T.Fn.PMatch callOK entry seeds bs fin fin′ → FinR t rs fin fin′
    fin-of entry seeds bs rs rn pv (T.Fn.pRet {xs} {ys} {σ₁} {σ₂} K I (g , refl , hv)) =
      fr-ret (ret-regs-eq g xs , ret-vals σ₁ σ₂ g xs hv , (λ n h → inj₂ (Rq.r-real K n (proj₁ (rn n h)) (proj₂ (rn n h)))) , Rq.r-mem K)
    fin-of entry seeds bs rs rn pv (T.Fn.pEnd K I) = fr-end
    fin-of entry seeds bs rs rn pv (T.Fn.pOut K I) = fr-out (Rq.r-mem K , (λ n i v → Rq.r-real K n (pv n v) (allNF n i)))
    fin-of entry seeds bs rs rn pv T.Fn.pCut = fr-cut

    -- Where its checks hold: the function propagated, its end related.
    sim-fin : ∀ {entry seeds bs rs fin τ e} → (∀ n → elem n rs ≡ True → (pcVirtual pq n ≡ False) × NF n)
            → (∀ n → pVirtual P n ≡ False → pcVirtual pq n ≡ False)
            → Σ Final (λ fin₂ → Graph.Runs cfg F (RFof t) Wd′ (propagateAll pq entry seeds bs) entry τ e fin₂ × T.Fn.PMatch callOK entry seeds bs fin fin₂)
            → Σ Final (λ fin₂ → Graph.Runs cfg F (RFof t) Wd′ (propagateAll pq entry seeds bs) entry τ e fin₂ × FinR t rs fin fin₂)
    sim-fin {entry} {seeds} {bs} {rs} rn pv (f , r , m) = f , r , fin-of entry seeds bs rs rn pv m

    sim-all : ∀ entry seeds bs rs → widthsOK pq bs ≡ True → modesOK pq (assigned pq bs) entry bs seeds ≡ True
            → all (cleanOut pq (assigned pq bs)) (propagateAll pq entry seeds bs) ≡ True → FnTy bs
            → (∀ n → elem n rs ≡ True → (pcVirtual pq n ≡ False) × NF n) → (∀ n → pVirtual P n ≡ False → pcVirtual pq n ≡ False)
            → ∀ {σ τ e fin} → EntryP t σ τ → Graph.Runs cfg F (RFof t) Wd bs entry σ e fin
            → Σ Final (λ fin₂ → Graph.Runs cfg F (RFof t) Wd′ (propagateAll pq entry seeds bs) entry τ e fin₂ × FinR t rs fin fin₂)
    sim-all entry seeds bs rs w m c ft rn pv R r =
      sim-fin {entry} {seeds} {bs} {rs} rn pv
        (T.Fn.propagate-all-sim callOK entry seeds bs (checks entry seeds bs w m c ft) (modes-at R) (keeps-at (assigned pq bs) R) (inv-at R) r)

  -- -------------------------------------------------------------------------
  -- Where neither model's checks hold: the function as it was, run from
  -- states alike but at propagation's names.

  module Same (k t : ℕ) (CS : CallsSim k t) (CC : CallsCut k t) where
    module SP = SameP cfg F (RFof t) (P₀.callsAt k t) (Q₀.callsAt k t) NF
    open SP using (Sm; same-ok; s-regs; s-mem; s-ok₁; s-ok₂; FinSm; fsRet; fsEnd; fsOut; fsCut; SameWorld; runs-world; evs-same)
    open ReadsOf cfg NF using (ReadsOK; TermP)

    call-sm : ∀ {σ τ gs avs} → (∀ r → In r gs → NF (regName r)) → Sm σ τ → CallP t σ gs avs τ gs avs
    call-sm pr q =
      agree (cong (mod2 P₀.spW) (s-regs q _ spNF)) (cong (mod2 P₀.spW) (s-regs q sp0Name sp0NF)) (s-mem q) ,
      s-ok₂ q , (λ r i → pr r (n→m i)) , refl , refl

    sm-of : ∀ {tv gs avs c σ τ σ′ ev} → Sm σ τ → Σ St (λ τ′ → done (Q₀.callsAt k t) tv gs avs c τ τ′ ev × Dep t c σ τ σ′ τ′)
          → Σ St (λ τ′ → done (Q₀.callsAt k t) tv gs avs c τ τ′ ev × Sm σ′ τ′)
    sm-of q (τ′ , d , D) = τ′ , d , same-ok (λ n nf → d-regs D n (inj₂ (s-regs q n nf))) (d-mem D) (d-ok₁ D) (d-ok₂ D)

    world : SameWorld
    world = record { w-step = λ pr q d → sm-of q (CS (call-sm pr q) d) ; w-cut = λ pr q k′ → CC (call-sm pr q) k′ }

    all-R : ∀ σ es → SP.S.evalAll σ es ≡ evalR σ es
    all-R σ []       = refl
    all-R σ (e ∷ es) = cong (λ q → SP.S.evalS σ e >>= λ v → q >>= λ vs → just (v ∷ vs)) (all-R σ es)

    fin-same : ∀ rs → (∀ n → elem n rs ≡ True → NF n) → ∀ {fin fin′} → FinSm fin fin′ → FinR t rs fin fin′
    fin-same rs rn (fsRet {xs} {σ} {τ} q np) =
      fr-ret (refl , (λ vs ev → trans (sym (all-R τ (map argVal xs))) (trans (sym (evs-same q (map argVal xs) np)) (trans (all-R σ (map argVal xs)) ev))) ,
              (λ n h → inj₂ (s-regs q n (rn n h))) , s-mem q)
    fin-same rs rn (fsEnd q) = fr-end
    fin-same rs rn (fsOut q) = fr-out (s-mem q , (λ n i v → s-regs q n (allNF n i)))
    fin-same rs rn fsCut     = fr-cut

    same-fin : ∀ bs entry rs {τ e fin} → (∀ n → elem n rs ≡ True → NF n)
             → Σ Final (λ f → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) bs entry τ e f × FinSm fin f)
             → Σ Final (λ f → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) bs entry τ e f × FinR t rs fin f)
    same-fin bs entry rs rn (f , r , m) = f , r , fin-same rs rn m

    sim-same : ∀ entry bs rs → (∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → (∀ s → In s (bStmts b) → ReadsOK s) × TermP (bTerm b))
             → (∀ n → elem n rs ≡ True → NF n)
             → ∀ {σ τ e fin} → EntryP t σ τ → Graph.Runs cfg F (RFof t) (P₀.callsAt k t) bs entry σ e fin
             → Σ Final (λ fin₂ → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) bs entry τ e fin₂ × FinR t rs fin fin₂)
    sim-same entry bs rs rk rn (ok₁ , ok₂ , hm , hr , _ , _) r =
      same-fin bs entry rs rn (runs-world world bs rk (same-ok hr hm ok₁ ok₂) r)

  -- -------------------------------------------------------------------------
  -- Each function: propagateModes's three ways, as linking's theorem of a
  -- function (FunSim). The laws of the model, for propagation's
  -- configuration (and so for it with its modes real).

  &&-T₁ : ∀ (a b : Bool) → (a && b) ≡ True → a ≡ True
  &&-T₁ True b h = refl

  and3 : ∀ (a b c : Bool) → ((a && b) && c) ≡ True → (a && c) ≡ True
  and3 True  True  True  _ = refl
  and3 True  True  False ()
  and3 True  False c     ()
  and3 False b     c     ()

  module Fun (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg) (LK : Links cfg pc) (LK′ : Links cfg (modesReal pc))
    -- (of each function's file)
    (FK0 : ∀ t → Copy.FreshOK cfg pc F (RFof t) (P₀.callsAt 0 t)) (FK0′ : ∀ t → Copy.FreshOK cfg (modesReal pc) F (RFof t) (P₀.callsAt 0 t))
    (n-reg : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n)
    (n-rnf : ∀ n r → pcRegAt pc n ≡ HM.Just r → Fresh n → ⊥)
    (n-rnr : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.NoRet cfg pc F RF₀ n)
    (clobEq  : ∀ c → pcClobbers pc c ≡ lcClobbers cfg c)
    (clobNF  : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → Fresh m → ⊥)
    (virtClob : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → pcVirtual pc m ≡ True → P₀.clobB c m ≡ True)
    (spNVq  : pcVirtual pc (regName (pSp P)) ≡ False)
    (sp0NVq : pcVirtual pc sp0Name ≡ False)
    (sigsNV : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → (pcVirtual pc (regName p) ≡ False) × NF (regName p))
    (modesAt : ∀ n v r → NM.In (n HT., v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r → In (r HT., mod2 (bits (regW r)) v) (pModes P))
    -- a register some interface has is real
    (pvirt : ∀ n → pVirtual P n ≡ False → pcVirtual pc n ≡ False) where

    pc′ : PropCfg
    pc′ = modesReal pc

    virt′ : ∀ n → pcVirtual pc n ≡ False → pcVirtual pc′ n ≡ False
    virt′ n h = cong (λ b → b && not (elem n (pcModes pc))) h

    virtT′ : ∀ n → pcVirtual pc′ n ≡ True → pcVirtual pc n ≡ True
    virtT′ n h = &&-T₁ (pcVirtual pc n) (not (elem n (pcModes pc))) h

    kept′ : ∀ k → keptFlag pc′ k ≡ True → keptFlag pc k ≡ True
    kept′ k h = and3 (pcVirtual pc k) (not (elem k (pcModes pc))) (notElem k (pcModes pc)) h

    -- (Calls' functions applied, not Calls: an application of it would
    -- copy every module it applies.)
    sim₁ = λ k t (CS : CallsSim k t) (CC : CallsCut k t) →
      Calls.sim-all pc FO pm LK t (FK0 t) n-reg n-rnf n-rnr clobEq clobNF virtClob spNVq sp0NVq sigsNV modesAt
                    (λ k′ h → h) (λ k′ → refl) k CS CC
    sim₂ = λ k t (CS : CallsSim k t) (CC : CallsCut k t) →
      Calls.sim-all pc′ FO pm LK′ t (FK0′ t) n-reg n-rnf n-rnr clobEq clobNF (λ c x m xi o v → virtClob c x m xi o (virtT′ m v)) (virt′ _ spNVq) (virt′ _ sp0NVq)
                    (λ tv ps p e i → virt′ (regName p) (proj₁ (sigsNV tv ps p e i)) , proj₂ (sigsNV tv ps p e i)) modesAt
                    kept′ (λ k′ → refl) k CS CC

    -- What a function asks of its code: typing, for both models, and that
    -- it reads no name propagation makes.
    record FnOK (bs : List Block) : Set where
      field
        fo-ty₁  : Typing.FnTy pc FO pm bs
        fo-ty₂  : Typing.FnTy pc′ FO pm bs
        fo-read : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → (∀ s → In s (bStmts b) → ReadsOf.ReadsOK cfg NF s) × ReadsOf.TermP cfg NF (bTerm b)
    open FnOK public

    RetsOK : List Name → Set
    RetsOK rs = ∀ n → elem n rs ≡ True → (pcVirtual pc n ≡ False) × NF n

    Sim : ℕ → ℕ → AddrMap PEnv → List Block → Integer → List Name → Set
    Sim k t seeds bs entry rs = ∀ {σ τ e fin} → EntryP t σ τ → Graph.Runs cfg F (RFof t) (P₀.callsAt k t) bs entry σ e fin
      → Σ Final (λ fin₂ → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) (propagateModes pc entry seeds bs) entry τ e fin₂ × FinR t rs fin fin₂)

    Checked : PropCfg → Integer → AddrMap PEnv → List Block → Bool
    Checked q entry seeds bs = widthsOK q bs && modesOK q (assigned q bs) entry bs seeds && all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs)

    moved : ∀ k t {entry τ e rs fin} {xs ys : List Block} → xs ≡ ys
          → Σ Final (λ f → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) xs entry τ e f × FinR t rs fin f)
          → Σ Final (λ f → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) ys entry τ e f × FinR t rs fin f)
    moved k t refl x = x

    w-of : ∀ q entry seeds bs → Checked q entry seeds bs ≡ True → widthsOK q bs ≡ True
    w-of q entry seeds bs h = HT.fst (&&-T {widthsOK q bs} {modesOK q (assigned q bs) entry bs seeds && all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs)} h)

    mc-of : ∀ q entry seeds bs → Checked q entry seeds bs ≡ True
          → (modesOK q (assigned q bs) entry bs seeds && all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs)) ≡ True
    mc-of q entry seeds bs h = HT.snd (&&-T {widthsOK q bs} {modesOK q (assigned q bs) entry bs seeds && all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs)} h)

    m-of : ∀ q entry seeds bs → Checked q entry seeds bs ≡ True → modesOK q (assigned q bs) entry bs seeds ≡ True
    m-of q entry seeds bs h = HT.fst (&&-T {modesOK q (assigned q bs) entry bs seeds} {all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs)} (mc-of q entry seeds bs h))

    c-of : ∀ q entry seeds bs → Checked q entry seeds bs ≡ True → all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs) ≡ True
    c-of q entry seeds bs h = HT.snd (&&-T {modesOK q (assigned q bs) entry bs seeds} {all (cleanOut q (assigned q bs)) (propagateAll q entry seeds bs)} (mc-of q entry seeds bs h))

    -- Neither model's checks: the function as it was.
    case₂ : ∀ k t (CS : CallsSim k t) (CC : CallsCut k t) entry seeds bs rs → FnOK bs → RetsOK rs → Checked pc entry seeds bs ≡ False
          → (b : Bool) → Checked pc′ entry seeds bs ≡ b → Sim k t seeds bs entry rs
    case₂ k t CS CC entry seeds bs rs fo rn h₁ True  h₂ R r =
      moved k t (sym (trans (if-F h₁) (if-T h₂)))
        (sim₂ k t CS CC entry seeds bs rs (w-of pc′ entry seeds bs h₂) (m-of pc′ entry seeds bs h₂) (c-of pc′ entry seeds bs h₂)
                    (fo-ty₂ fo) (λ n h → virt′ n (proj₁ (rn n h)) , proj₂ (rn n h)) (λ n v → virt′ n (pvirt n v)) R r)
    case₂ k t CS CC entry seeds bs rs fo rn h₁ False h₂ R r =
      moved k t (sym (trans (if-F h₁) (if-F h₂))) (Same.sim-same k t CS CC entry bs rs (fo-read fo) (λ n h → proj₂ (rn n h)) R r)

    case₁ : ∀ k t (CS : CallsSim k t) (CC : CallsCut k t) entry seeds bs rs → FnOK bs → RetsOK rs
          → (b : Bool) → Checked pc entry seeds bs ≡ b → Sim k t seeds bs entry rs
    case₁ k t CS CC entry seeds bs rs fo rn True  h R r =
      moved k t (sym (if-T h))
        (sim₁ k t CS CC entry seeds bs rs (w-of pc entry seeds bs h) (m-of pc entry seeds bs h) (c-of pc entry seeds bs h)
                    (fo-ty₁ fo) rn pvirt R r)
    case₁ k t CS CC entry seeds bs rs fo rn False h R r = case₂ k t CS CC entry seeds bs rs fo rn h (Checked pc′ entry seeds bs) refl R r

    -- A function and its propagated output (the seeds the pass gave it).
    fun-at : ∀ {k t f g seeds τ e fin} → fEntry g ≡ fEntry f → fBlocks g ≡ propagateModes pc (fEntry f) seeds (fBlocks f)
           → Σ Final (λ f′ → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) (propagateModes pc (fEntry f) seeds (fBlocks f)) (fEntry f) τ e f′ × FinR t (fRets f) fin f′)
           → Σ Final (λ f′ → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) (fBlocks g) (fEntry g) τ e f′ × FinR t (fRets f) fin f′)
    fun-at {k} {t} {f} {g} {τ = τ} {e} {fin} he hb x =
      subst₂ (λ bs a → Σ Final (λ f′ → Graph.Runs cfg F (RFof t) (Q₀.callsAt k t) bs a τ e f′ × FinR t (fRets f) fin f′)) (sym hb) (sym he) x

    fun-sim : ∀ t f g seeds → fEntry g ≡ fEntry f → fBlocks g ≡ propagateModes pc (fEntry f) seeds (fBlocks f)
            → FnOK (fBlocks f) → RetsOK (fRets f) → FunSim t f g
    fun-sim t f g seeds he hb fo rn k CS CC R r =
      fun-at {k} {t} {f} {g} {seeds} he hb (case₁ k t CS CC (fEntry f) seeds (fBlocks f) (fRets f) fo rn (Checked pc (fEntry f) seeds (fBlocks f)) refl R r)

    -- -----------------------------------------------------------------------
    -- The whole program: each function propagated, from the seeds the pass
    -- gives it, keeps the meaning of the program (Link.Theorem's prog-sim).

    propF : (Func → AddrMap PEnv) → Func → Func
    propF seedsOf f = MkFunc (fEntry f) (propagateModes pc (fEntry f) (seedsOf f) (fBlocks f)) (fRets f)

    module Whole (seedsOf : Func → AddrMap PEnv) (prog-eq : progQ ≡ map (propF seedsOf) progP)
      -- each function's code checked, its returns real registers
      (fnOK : ∀ tv f → lookupM (+ tv) P₀.byEntry ≡ HM.Just f → FnOK (fBlocks f) × RetsOK (fRets f))
      -- a tail call returns at least what its caller returns (checked)
      (tailSub : ∀ {n tv f σ e a σ1} → lookupM (+ tv) P₀.byEntry ≡ HM.Just f
               → Graph.Runs cfg F (RFof tv) (P₀.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
               → ∀ m → elem m (fRets f) ≡ True → elem m (P₀.bodyRets a) ≡ True) where
      open Mapped (propF seedsOf) (λ f → refl) prog-eq

      funs : ∀ tv f → lookupM (+ tv) P₀.byEntry ≡ HM.Just f → Found tv f
      funs tv f e = found (propF seedsOf f) (found-at tv f e)
                          (fun-sim tv f (propF seedsOf f) (seedsOf f) refl refl (proj₁ (fnOK tv f e)) (proj₂ (fnOK tv f e))) refl

      tailR : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) P₀.byEntry ≡ HM.Just f
            → Graph.Runs cfg F (RFof tv) (P₀.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
            → RetP a (P₀.bodyRets a) σe τe → RetP tv (fRets f) σe τe
      tailR {n} h r (hr , hm) = (λ m i → hr m (tailSub {n} h r m i)) , hm

      open Theorem funs outside-map
        (λ {k} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} → enterR {k} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi})
        (λ {k} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′} → leaveR {k} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe} {τe} {σ′})
        (λ {k} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σ′} {ev} → extR {k} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σ′} {ev})
        extTail
        (λ {tv} {rs} {xs} {xs′} {σ} {τ} {vs} → retR {tv} {rs} {xs} {xs′} {σ} {τ} {vs})
        (λ {tv} {a} {σ} {τ} {σ′} → tailE {tv} {a} {σ} {τ} {σ′})
        (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public

      -- one pass of the pipeline (Sem.Compose): its callers' states can
      -- be, their arguments machine registers
      asPass : ∀ (G : Good) (B : Back) → (∀ c n → B c n ≡ True → P₀.clobB c n ≡ True) → (∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs → OkAt k (regs σ) × ArgsNF args) → Pass G B _ _ _ _
      asPass G B hB g = record { p-call = CallP ; p-after = AfterP ; p-keeps = callKeeps
                          ; p-end = λ {k} {c} {σ} {σ′} {τ′} → endP {B} hB {k} {c} {σ} {σ′} {τ′}
                          ; p-refl = λ k σ (args : List Reg) (avs : List ℕ) h → callP-refl k σ args avs (proj₁ (g k σ args avs h)) (proj₂ (g k σ args avs h)) }
