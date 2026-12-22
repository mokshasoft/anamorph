-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Propagation, linked (plan 0.16, section 3, the whole program, item 4):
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
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Link
open import Anamorph.Flow.Sem.CallDep using (module CallDep)
open import Anamorph.Flow.Sem.CallSpecs using (or-l)
open import Anamorph.Flow.Sem.Ret using (SameLen; writes-or; retR-len)
open import Anamorph.Flow.Prop using (PropCfg; pcRegAt; keptFlag)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Prop.Entry using (module EntryCopies)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
import Anamorph.Prim.Names.NameMaps as NM
open import Anamorph.Flow.Live using (lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (World)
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

module PropLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func) (pc : PropCfg)
  -- what a call depends on (CallDep's laws of the model), of the input
  (okMix : ∀ (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
         → RegFile.Ok RF ρ₁ → RegFile.Ok RF ρ₂ → RegFile.Ok RF (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → Prog.clobB cfg F RF P E progP c n ≡ Prog.clobB cfg F RF P E progP c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RF P E progP) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
              → (elem n (fRets f) || Prog.clobB cfg F RF P E progP c n) ≡ (elem m (fRets f) || Prog.clobB cfg F RF P E progP c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB cfg F RF P E progP c (regName r) ≡ True)
  -- the kept flags, listed; FreshOK's laws of propagation's names (Entry)
  (flags    : List String)
  (flagsAll : ∀ k → keptFlag pc k ≡ True → In k flags)
  (freshOwn : ∀ n m → Rels.Fresh cfg pc F RF m → n ∈N lcOverlaps cfg m → n ≡ m)
  (flagInj  : ∀ a b → keptFlag pc a ≡ True → Anamorph.Flow.Prop.flagVar a ≡ Anamorph.Flow.Prop.flagVar b → a ≡ b)
  -- the interface's names, and the machine's: not propagation's
  (spNF   : Rels.Fresh cfg pc F RF (regName (pSp P)) → ⊥)
  (linkNF : ∀ l → pLink P ≡ HM.Just l → Rels.Fresh cfg pc F RF (regName l) → ⊥)
  (modesNF : ∀ r v → In (r HT., v) (pModes P) → Rels.Fresh cfg pc F RF (regName r) → ⊥)
  (allNF  : ∀ n → n ∈N lcAll cfg → Rels.Fresh cfg pc F RF n → ⊥)
  -- the stack pointer is a machine register some interface has
  (spAll : regName (pSp P) ∈N lcAll cfg)
  (spNV  : pVirtual P (regName (pSp P)) ≡ False) where
  open RegFile RF
  open ProgRet cfg F RF using (evalR; retSt; coveredB)
  open Rels cfg pc F RF using (Fresh; InVar; not-shaped)
  open CallDep cfg F RF P E progP okMix clobClosed retsClosed modesClob
    using (Agree; agree; Dep; d-mem; d-regs; enter-agree; leave-dep; extDone-dep; ext-dep; mix)
  open LeaveSame cfg F RF P E progP using (leave-same)
  open EntryCopies cfg pc F RF flags flagsAll freshOwn flagInj using (copies; copies-ok; copies-nf; copies-inv)
  module P₀ = Prog cfg F RF P E progP
  module Q₀ = Prog cfg F RF P E progQ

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

  CallP : St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallP σ args avs τ args′ avs′ = Agree σ τ × (Ok (regs τ) × (ArgsNF args × ((args ≡ args′) × (avs ≡ avs′))))

  EntryP : St → St → Set
  EntryP σ τ = Ok (regs σ) × (Ok (regs τ) × (SameMem σ τ × ((∀ n → NF n → regs σ n ≡ regs τ n) × (InvP σ τ × P₀.ModesIn σ))))

  OutP : St → St → Set
  OutP σ τ = SameMem σ τ × (∀ n → n ∈N lcAll cfg → pVirtual P n ≡ False → regs σ n ≡ regs τ n)

  RetP : List Name → St → St → Set
  RetP rs σ τ = (∀ n → elem n rs ≡ True → regs σ n ≡ regs τ n) × SameMem σ τ

  RetFP : List Name → List Arg → St → List Arg → St → Set
  RetFP rs xs σ xs′ τ =
    (map argReg xs ≡ map argReg xs′)
    × ((∀ vs → evalR σ (map argVal xs) ≡ just vs → evalR τ (map argVal xs′) ≡ just vs)
    × ((∀ n → elem n rs ≡ True → coveredB (map argReg xs) n ≡ True ⊎ regs σ n ≡ regs τ n)
    × SameMem σ τ))

  AfterP : Conv → St → St → St → St → Set
  AfterP c σ τ σ′ τ′ = Dep c σ τ σ′ τ′

  open Link cfg F RF P E progP progQ CallP EntryP OutP RetP RetFP AfterP public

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

  copies-at : ∀ σ n → NF n → regs (copies σ) n ≡ regs σ n
  copies-at σ n nf = copies-nf σ n nf

  enter-copies : ∀ {tv τ args avs c σi} → ArgsNF args → P₀.Enter tv τ args avs c σi → Q₀.Enter tv τ args avs c (copies σi)
  enter-copies {tv} {τ} {args} {avs} {c} {σi} an (eb , ok , ai , rs , r0 , li , mi) =
    eb , copies-ok σi ok , args-nf args avs σi (copies σi) an (copies-at σi) ai ,
    reads-nf (pSp P) _ σi (copies σi) spNF (copies-at σi) rs , reads-nf P₀.sp0R _ σi (copies σi) sp0NF (copies-at σi) r0 ,
    link-nf tv (pLink P) σi (copies σi) refl (copies-at σi) li , modes-nf σi (copies σi) (copies-at σi) mi

  entry-copies : ∀ σ → Ok (regs σ) → P₀.ModesIn σ → EntryP σ (copies σ)
  entry-copies σ ok mi = ok , copies-ok σ ok , (λ a → refl) , (λ n nf → sym (copies-nf σ n nf)) , copies-inv σ ok , mi

  -- -------------------------------------------------------------------------
  -- The call rule keeps the relations.

  enterR : ∀ {tv args avs args′ avs′ c σ τ σi} → CallP σ args avs τ args′ avs′ → P₀.Enter tv σ args avs c σi
         → Σ St (λ τi → Q₀.Enter tv τ args′ avs′ c τi × EntryP σi τi)
  enterR {tv} {args} {avs} {c = c} {σ} {τ} {σi} (A , ok₂ , an , refl , refl) Ei =
    copies σi ,
    enter-copies {tv} {τ} {args} {avs} {c} {σi} an (enter-agree {tv} {args} {avs} {c} {σ} {τ} {σi} A Ei) ,
    entry-copies σi (proj₁ (proj₂ Ei)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ Ei))))))

  leaveR : ∀ {tv f args avs args′ avs′ c σ τ σe τe σ′} → lookupM (+ tv) P₀.byEntry ≡ HM.Just f
         → CallP σ args avs τ args′ avs′ → RetP (fRets f) σe τe → P₀.Leave c (fRets f) σ σe σ′
         → Σ St (λ τ′ → Q₀.Leave c (fRets f) τ τe τ′ × AfterP c σ τ σ′ τ′)
  leaveR {tv} {f} {c = c} {σ} {τ} {σe} {τe} {σ′} h (A , ok₂ , _ , refl , refl) (hr , hm) L =
    mix (λ m → elem m (fRets f) || P₀.clobB c m) σ′ τ ,
    leave-dep {tv} {f} {c} {σ} {τ} {τe} {σ′} h A ok₂ (leave-same {c} {fRets f} {σ} {σ} {σe} {τe} {σ′} (λ n → refl) hr hm L)

  ext-fin : ∀ {tv args avs c σ τ σ′ ev} → lookupM (+ tv) Q₀.byEntry ≡ HM.Nothing
          → Σ St (λ τ′ → P₀.ExtDone tv args avs c τ τ′ ev × Dep c σ τ σ′ τ′)
          → Σ St (λ τ′ → Q₀.ExtDone tv args avs c τ τ′ ev × Dep c σ τ σ′ τ′)
  ext-fin hq (τ′ , (_ , X , e) , D) = τ′ , (hq , X , e) , D

  extR : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallP σ args avs τ args′ avs′ → P₀.ExtDone tv args avs c σ σ′ ev
       → lookupM (+ tv) Q₀.byEntry ≡ HM.Nothing → Σ St (λ τ′ → Q₀.ExtDone tv args′ avs′ c τ τ′ ev × AfterP c σ τ σ′ τ′)
  extR {tv} {args} {avs} {c = c} {σ} {τ} {σ′} {ev} (A , ok₂ , _ , refl , refl) d hq =
    ext-fin {tv} {args} {avs} {c} {σ} {τ} {σ′} {ev} hq (extDone-dep {tv} {args} {avs} {c} {σ} {τ} {σ′} {ev} A ok₂ d)

  entry-agree : ∀ {σ τ} → EntryP σ τ → Agree σ τ
  entry-agree (_ , _ , hm , hr , _ , _) = agree (cong (mod2 P₀.spW) (hr _ spNF)) (cong (mod2 P₀.spW) (hr sp0Name sp0NF)) hm

  mix-T : ∀ (S : Name → Bool) σ₁ σ₂ n → S n ≡ True → regs σ₁ n ≡ regs (mix S σ₁ σ₂) n
  mix-T S σ₁ σ₂ n h = sym (cong (λ b → DB.if b then regs σ₁ n else regs σ₂ n) h)

  extTail : ∀ {tv σ τ σe} → EntryP σ τ → P₀.ExtLeave (Std []) (ext E tv [] (mod2 P₀.spW (P₀.spOf σ)) (bytes σ)) σ σe
          → Σ St (λ τe → Q₀.ExtLeave (Std []) (ext E tv [] (mod2 Q₀.spW (Q₀.spOf τ)) (bytes τ)) τ τe × RetP (lcClobbers cfg (Std [])) σe τe)
  extTail {tv} {σ} {τ} {σe} R X =
    mix (P₀.clobB (Std [])) σe τ ,
    proj₁ (ext-dep {Std []} {tv} {[]} {mod2 P₀.spW (P₀.spOf σ)} {mod2 P₀.spW (P₀.spOf τ)} {bytes σ} {bytes τ} {σ} {τ} {σe}
                   (cong (mod2 P₀.spW) (proj₁ (proj₂ (proj₂ (proj₂ R))) _ spNF)) (proj₁ (proj₂ (proj₂ R))) (entry-agree R) (proj₁ (proj₂ R)) X) ,
    (λ n h → mix-T (P₀.clobB (Std [])) σe τ n (or-l {elem n (lcClobbers cfg (Std []))} {P₀.partOfAny n (lcClobbers cfg (Std []))} h)) ,
    (λ a → refl)

  ret-regs : ∀ (rs : List Name) (gs gs′ : List Reg) (vs : List ℕ) {σ τ : St} → gs ≡ gs′ → SameLen gs vs
           → (∀ n → elem n rs ≡ True → coveredB gs n ≡ True ⊎ regs σ n ≡ regs τ n)
           → ∀ n → elem n rs ≡ True → regs (retSt gs vs σ) n ≡ regs (retSt gs′ vs τ) n
  ret-regs rs gs .gs vs {σ} {τ} refl l hc n h = writes-or cfg F RF gs vs (regs σ) (regs τ) n l (hc n h)

  retR : ∀ {rs xs xs′ σ τ vs} → RetFP rs xs σ xs′ τ → evalR σ (map argVal xs) ≡ just vs
       → Σ (List ℕ) (λ vs′ → evalR τ (map argVal xs′) ≡ just vs′ × RetP rs (retSt (map argReg xs) vs σ) (retSt (map argReg xs′) vs′ τ))
  retR {rs} {xs} {xs′} {σ} {τ} {vs} (hg , hv , hc , hm) ev =
    vs , hv vs ev , ret-regs rs (map argReg xs) (map argReg xs′) vs {σ} {τ} hg (retR-len cfg F RF σ xs vs ev) hc , hm

  tailE : ∀ {σ τ σ′} → OutP σ τ → P₀.TailEnter σ σ′ → Σ St (λ τ′ → Q₀.TailEnter τ τ′ × EntryP σ′ τ′)
  tailE {σ} {τ} {σ′} (hm , hr) (bm , ok , hl , s0 , mi) =
    copies σ′ ,
    ((λ a → trans (bm a) (hm a)) , copies-ok σ′ ok ,
     (λ n i v → trans (copies-nf σ′ n (allNF n i)) (trans (hl n i v) (hr n i v))) ,
     trans (cong (mod2 (bits (regW P₀.sp0R))) (copies-nf σ′ sp0Name sp0NF)) (trans s0 (cong (mod2 P₀.spW) (hr (regName (pSp P)) spAll spNV))) ,
     modes-nf σ′ (copies σ′) (copies-at σ′) mi) ,
    entry-copies σ′ ok mi

  -- -------------------------------------------------------------------------
  -- What propagation's proof of a function assumes of calls (Stmts'
  -- CallOK), from calls that keep the relations at depth k: for the model
  -- pq (propagation's, or with its modes real).

  module Calls (pq : PropCfg) (FO : FloatsOK cfg F) (pm : pcMachine pq ≡ lcMachine cfg) (LKq : Links cfg pq)
    (FK0 : Copy.FreshOK cfg pq F RF (P₀.callsAt 0))
    (n-reg : ∀ n r → pcRegAt pq n ≡ HM.Just r → regName r ≡ n)
    (n-rnf : ∀ n r → pcRegAt pq n ≡ HM.Just r → Fresh n → ⊥)
    (n-rnr : ∀ n r → pcRegAt pq n ≡ HM.Just r → Rels.NoRet cfg pq F RF n)
    -- the convention's clobbers, as the model has them
    (clobEq  : ∀ c → pcClobbers pq c ≡ lcClobbers cfg c)
    (selfOv  : ∀ n → n ∈N lcOverlaps cfg n)
    (listed  : ∀ c n → P₀.clobB c n ≡ True → elem n (lcClobbers cfg c) ≡ True)
    (clobNF  : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → Fresh m → ⊥)
    (retsClobP : ∀ tv f c → lookupM (+ tv) P₀.byEntry ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True → P₀.clobB c n ≡ True)
    (retsClobQ : ∀ tv f c → lookupM (+ tv) Q₀.byEntry ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True → Q₀.clobB c n ≡ True)
    -- the stack pointers: registers the model does not make virtual
    (spNVq  : pcVirtual pq (regName (pSp P)) ≡ False)
    (sp0NVq : pcVirtual pq sp0Name ≡ False)
    -- a mode the model sets at calls: one the convention fixes
    (modesAt : ∀ n v r → NM.In (n HT., v) (pcModesAtCalls pq) → pcRegAt pq n ≡ HM.Just r → In (r HT., mod2 (bits (regW r)) v) (pModes P))
    (k : ℕ) (CS : CallsSim k) (CC : CallsCut k) where
    open ProgKeep cfg F RF P E progP retsClobP using () renaming (keep-done to keepP)
    open ProgKeep cfg F RF P E progQ retsClobQ using () renaming (keep-done to keepQ)
    open ProgOk cfg F RF P E progP using () renaming (done-ok to okP; done-modes to modesP)
    open ProgOk cfg F RF P E progQ using () renaming (done-ok to okQ)

    Wd Wd′ : World
    Wd  = P₀.callsAt k
    Wd′ = Q₀.callsAt k

    -- Of no world: what FreshOK says.
    FK : Copy.FreshOK cfg pq F RF Wd′
    FK = record
      { fresh-virtual = Copy.fresh-virtual FK0
      ; fresh-own     = Copy.fresh-own FK0
      ; flag-inj      = Copy.flag-inj FK0
      ; flag-was      = Copy.flag-was FK0
      ; flag-ret      = Copy.flag-ret FK0
      ; touched-flag  = Copy.touched-flag FK0
      ; touched-fresh = Copy.touched-fresh FK0
      ; kept-name     = Copy.kept-name FK0 }

    module Rq = Rels cfg pq F RF
    module S = Stmts cfg pq F RF Wd Wd′ FK FO pm (Splits.splits-ok cfg pq F RF LKq n-reg n-rnf n-rnr) LKq

    -- What a call may change: what its convention clobbers, or its results.
    ov-eq : ∀ x m → NM.In m (pcOverlaps pq x) → m ∈N lcOverlaps cfg x
    ov-eq x m i = subst (λ (l : List Name) → elem m l ≡ True) (l-overlaps LKq x) (in-elem m (pcOverlaps pq x) i)

    chg-in : ∀ c (rs : List Res) x → NM.In x (callChanges pq c rs) → NM.In x (pcClobbers pq c) ⊎ NM.In x (HP.map (λ r → regName (resVar r)) rs)
    chg-in c rs x i = in-++-inv (pcClobbers pq c) (HP.map (λ r → regName (resVar r)) rs) i

    clob-in : ∀ c x m → NM.In x (pcClobbers pq c) → m ∈N lcOverlaps cfg x → P₀.clobB c m ≡ True
    clob-in c x m i ov =
      trans (sym (clobClosed c x m ov)) (or-l {elem x (lcClobbers cfg c)} {P₀.partOfAny x (lcClobbers cfg c)}
        (subst (λ (l : List Name) → elem x l ≡ True) (clobEq c) (in-elem x (pcClobbers pq c) i)))

    res-same : ∀ (rs : List Res) m x σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → NM.In m (pcOverlaps pq x)
             → Σ Res (λ r → NM.In r rs × x ≡ regName (resVar r)) → regs σ₁ m ≡ regs σ₂ m
    res-same rs m .(regName (resVar r)) σ₁ σ₂ RO rsame om (r , ir , refl) =
      rsame m (proj₁ (RO r ir m (in-elem m _ om))) (proj₂ (RO r ir m (in-elem m _ om)))

    chg-or2 : ∀ c rs m σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → (x : Name) → NM.In m (pcOverlaps pq x)
            → NM.In x (pcClobbers pq c) ⊎ NM.In x (HP.map (λ r → regName (resVar r)) rs) → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    chg-or2 c rs m σ₁ σ₂ RO rsame x om (inj₁ ic) = inj₁ (clob-in c x m ic (ov-eq x m om))
    chg-or2 c rs m σ₁ σ₂ RO rsame x om (inj₂ ir) = inj₂ (res-same rs m x σ₁ σ₂ RO rsame om (in-map-inv (λ r → regName (resVar r)) x rs ir))

    chg-or1 : ∀ c rs m σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → Σ Name (λ x → NM.In x (callChanges pq c rs) × NM.In m (pcOverlaps pq x))
            → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    chg-or1 c rs m σ₁ σ₂ RO rsame (x , ix , om) = chg-or2 c rs m σ₁ σ₂ RO rsame x om (chg-in c rs x ix)

    chg-or : ∀ c rs m σ₁ σ₂ → S.ResOK rs → S.RealSame σ₁ σ₂ → elem m (changedOf pq c rs) ≡ True
           → P₀.clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
    chg-or c rs m σ₁ σ₂ RO rsame h = chg-or1 c rs m σ₁ σ₂ RO rsame (in-concatMap (pcOverlaps pq) (callChanges pq c rs) (elem-in m _ h))

    -- What the convention clobbers, a call may change.
    clob-chg : ∀ c rs m → P₀.clobB c m ≡ True → elem m (changedOf pq c rs) ≡ True
    clob-chg c rs m h =
      in-elem m _ (in-cm-intro (pcOverlaps pq) m (callChanges pq c rs)
        (in-++ˡ m (pcClobbers pq c) (HP.map (λ r → regName (resVar r)) rs)
          (elem-in m (pcClobbers pq c) (subst (λ (l : List Name) → elem m l ≡ True) (sym (clobEq c)) (listed c m h))))
        (elem-in m (pcOverlaps pq m) (subst (λ (l : List Name) → elem m l ≡ True) (sym (l-overlaps LKq m)) (selfOv m))))

    not-clob : ∀ c rs m → (b : Bool) → P₀.clobB c m ≡ b → elem m (changedOf pq c rs) ≡ False → P₀.clobB c m ≡ False
    not-clob c rs m True  e h = magic (T≢F′ (trans (sym (clob-chg c rs m e)) h))
    not-clob c rs m False e h = e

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
    call-p : ∀ {σ₁ σ₂ gs avs} → S.ArgsNF gs → SameMem σ₁ σ₂ → S.RealSame σ₁ σ₂ → Ok (regs σ₂) → CallP σ₁ gs avs σ₂ gs avs
    call-p AN sm rsame ok₂ =
      agree (cong (mod2 P₀.spW) (rsame (regName (pSp P)) spNVq spNF)) (cong (mod2 P₀.spW) (rsame sp0Name sp0NVq sp0NF)) sm ,
      ok₂ , AN , refl , refl

    gives-of : ∀ {tv gs avs c rs σ₁ σ₂ σ₁′ e} → S.ResOK rs → S.RealSame σ₁ σ₂ → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ₂ σ₂′ e × Dep c σ₁ σ₂ σ₁′ σ₂′)
             → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ₂ σ₂′ e × S.Gives c rs σ₁′ σ₂′)
    gives-of {c = c} {rs} {σ₁} {σ₂} RO rsame (σ₂′ , d , D) = σ₂′ , d , S.gives (d-mem D) (λ m h → d-regs D m (chg-or c rs m σ₁ σ₂ RO rsame h))

    -- A constant, evaluated.
    cnst-ev : ∀ σ w v → Rq.ev σ (cnst w v) ≡ just (mod2 (bits w) v)
    cnst-ev σ w v = cong just (trans (cong (mod2 (bits w)) (mod2I-okW w v)) (mod2-mod2 (bits w) v))

    mode-at : ∀ n v r {tv gs avs c σ σ′ e} → NM.In (n HT., v) (pcModesAtCalls pq) → pcRegAt pq n ≡ HM.Just r
            → done Wd tv gs avs c σ σ′ e → Rq.ev σ′ (RegE r) ≡ Rq.ev σ′ (cnst (regW r) v)
    mode-at n v r {σ′ = σ′} i eq d = trans (cong just (modesP k d r _ (modesAt n v r i eq))) (sym (cnst-ev σ′ (regW r) v))

    callOK : S.CallOK
    callOK = record
      { c-ok₁   = λ d _ → okP k d
      ; c-ok₂   = λ d _ → okQ k d
      ; c-keep₁ = λ {tv} {gs} {avs} {c} rs n d h → keepP k n d (not-clob c rs n (P₀.clobB c n) refl h)
      ; c-keep₂ = λ {tv} {gs} {avs} {c} rs n d h → keepQ k n d (not-clob c rs n (P₀.clobB c n) refl h)
      ; c-step  = λ rs RO AN sm rsame ok₂ d → gives-of RO rsame (CS (call-p AN sm rsame ok₂) d)
      ; c-cut   = λ AN sm rsame ok₂ k′ → CC (call-p AN sm rsame ok₂) k′
      ; c-reg   = n-reg
      ; c-rnf   = n-rnf
      ; c-rnr   = n-rnr
      ; c-mode  = mode-at
      ; c-fresh = λ c rs n RO fr → fresh-b c rs n RO fr (elem n (changedOf pq c rs)) refl }
