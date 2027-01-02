-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- separate, for the whole program:
-- its input runs on the machine's register file, whose views
-- overlap, its output on the variables', each name its own (Sem.Link's
-- Link2). Separation's world premise (SepWorld) is proved of the
-- program's calls at each depth from linking's: a call is given its
-- arguments, the stack pointer, sp0 and memory, so the callee in the
-- variables starts from the machine callee's very state; what a call gives
-- back is put together name by name (the variables' register file mixes
-- freely). At a return separation's relation, with the return's registers
-- written in both (Sep.Assign), gives each returned register alike; at a
-- jump out of the function every holder is in both, so the two states are
-- the same: a register file's state holds a register's bits and no more.
module Anamorph.Flow.Sep.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; Word)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ; zero; suc; _<ᵇ_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
import           Data.Bool.Base as DB
import           Data.Empty as DE
open import Haskell.Prim using (magic)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.Word using (mod2; slice)
open import Anamorph.Word.Bits using (bitAt)
open import Anamorph.Flow.Target using (byAddr; lcAll; lcClobbers; lcOverlaps; lcSigs; LiveCfg)
open import Anamorph.Flow.Sem using (World; done; St; st; regs; bytes; Floats; RegFile; module RegFile; Name; storeAt; mach)
open import Anamorph.Flow.Sem.Laws using (storeAt-same)
open import Anamorph.Flow.Sem.Ends using (Back; Good; same-end; SameMem)
open import Anamorph.Flow.Sem.Compose using (EndKept; Pass)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Prog.Laws using (module ProgOk; module ProgWrites; putSlots-cong)
open import Anamorph.Flow.Sem.Link using (module Link2)
open import Anamorph.Flow.Sem.Worlds using (module ProgKeep)
open import Anamorph.Flow.Sem.CallSpecs using (or-l)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons; retR-len; eval-world; runs-ret)
open import Anamorph.Flow.Sep using (SepCfg; scClobbers; View; vParts; viewsOf; Held; Holder; InPart; InWhole; InBoth; heldAt; isWhole; isPart; wrote; wroteBy; setAll; partNames; lookupWhole; lookupPart; separate; rewriteB; insAt; atEntry; start; scEntry; scSigs)
open import Anamorph.Flow.Sep.Held using (held-ins-same; held-ins-other; set-or; set-in)
open import Anamorph.Flow.Sep.Step using (in-mapH; in-mapH-inv)
open import Anamorph.Flow.Sep.Assign using (module Assigns)
open import Anamorph.Flow.Sep.Read using (module Reads)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Eval using (module Meaning)
open import Relation.Nullary using (¬_)
open import Data.Product.Base using (∃-syntax)
open import Anamorph.Prim.Names using (insertNM; emptyNM; unionNM; lookupM; memberN)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; T≢F)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Graph using (module RetOKs; module Separate)
open import Anamorph.Flow.Sep.End using (module Ends)
open import Anamorph.Flow.Live.PartOf using (eqI-sound)
open import Anamorph.Prim using (eqI)
open import Anamorph.Flow.Prop.Seeds using (rev-in′; in-map′)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Haskell.Law.Eq.Def using (eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger)
open import Haskell.Data.Maybe using (fromMaybe)

import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT

-- ---------------------------------------------------------------------------
-- The register files alone: a world with no calls

world⊥ : World
world⊥ = record { done = λ _ _ _ _ _ _ _ → ⊥ ; cut = λ _ _ _ _ _ _ → ⊥ }

bare : ∀ {sc cp} {F : Floats cp} {cfgO cfgF RFo RFf} → SepModel sc F cfgO cfgF RFo RFf → lcSigs cfgO ≡ scSigs sc → lcSigs cfgF ≡ scSigs sc → SepWorld sc F
bare {cfgO = cO} {cF} {rO} {rF} M so sf = record
  { cfgO = cO ; cfgF = cF ; RFo = rO ; RFf = rF ; model = M ; Wo = world⊥ ; Wf = world⊥
  ; c-okO = λ () ; c-okF = λ () ; callNames = [] ; call-nv = λ _ ()
  ; c-step = λ _ _ () ; c-cut = λ _ _ () ; c-keepF = λ () ; c-keepO = λ ()
  ; c-keepO-part = λ () ; c-keepO-bits = λ () ; sigsO = so ; sigsF = sf }

-- ---------------------------------------------------------------------------
-- The relations: of the two register files, whatever function

module SepLink {cp : ℕ} (F : Floats cp) (P : Proto) (E : Env cp) (progP progQ : List Func)
               (cfgO cfgF : LiveCfg) (RFo : ℕ → RegFile cfgO) (RFf : ℕ → RegFile cfgF) where
  module PO = Prog cfgO F RFo P E progP
  module PF = Prog cfgF F RFf P E progQ
  module PWF = ProgWrites cfgF F RFf P E progQ
  module PWO = ProgWrites cfgO F RFo P E progP

  -- (of the files of the function at k)
  OkO : ℕ → (Name → ℤ) → Set
  OkO k = RegFile.Ok (RFo k)

  OkF : ℕ → (Name → ℤ) → Set
  OkF k = RegFile.Ok (RFf k)

  -- what every call reads as it is: the stack pointer and sp0
  callNs : List String
  callNs = regName (pSp P) ∷ sp0Name ∷ []

  -- the same state, in the two register files
  Same : ℕ → St → St → Set
  Same k σ τ = (∀ n → regs σ n ≡ regs τ n) × (SameMem σ τ × (OkO k (regs σ) × OkF k (regs τ)))

  -- a call: memory, the stack pointer and sp0 alike, the same arguments
  CallR : ℕ → St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallR k σ args avs τ args′ avs′ =
    SameMem σ τ × ((∀ n → In n callNs → regs σ n ≡ regs τ n) × ((args ≡ args′) × ((avs ≡ avs′) × OkF k (regs τ))))

  -- what a callee gives back: what it returns alike, and memory
  RetR : ℕ → List Name → St → St → Set
  RetR _ rs σ τ = (∀ n → elem n rs ≡ True → regs σ n ≡ regs τ n) × SameMem σ τ

  -- a return: the same values, and what it gives back alike
  RetFR : ℕ → List Name → List Arg → St → List Arg → St → Set
  RetFR k rs xs σ xs′ τ = ∀ {vs} → PO.evalR σ (map argVal xs) ≡ just vs
    → (PF.evalR τ (map argVal xs′) ≡ just vs) × RetR k rs (PO.retSt k (map argReg xs) vs σ) (PF.retSt k (map argReg xs′) vs τ)

  -- after a call: memory alike, and what the variables' call clobbers
  AfterR : ℕ → Conv → St → St → St → St → Set
  AfterR _ c σ τ σ′ τ′ = SameMem σ′ τ′ × (∀ m → PF.clobB c m ≡ True → regs σ′ m ≡ regs τ′ m)

  open Link2 cfgO F RFo cfgF RFf P E progP progQ CallR Same Same RetR RetFR AfterR public

  -- as the passes compose (Sem.Compose)
  callR-refl : ∀ k σ args avs → OkF k (regs σ) → CallR k σ args avs σ args avs
  callR-refl k σ args avs o = (λ a → refl) , (λ n i → refl) , refl , refl , o

  endR : ∀ {B} → (∀ c n → B c n ≡ True → PF.clobB c n ≡ True) → EndKept B AfterR
  endR hB {c = c} a = same-end (proj₁ a) (λ n h → proj₂ a n (hB c n h))

  -- -------------------------------------------------------------------------
  -- The register files' premises

  module Linked
    -- a state of the machine's register file is one of the variables'
    (okOF   : ∀ k ρ → OkO k ρ → OkF k ρ)
    -- the variables' register file: any names from one state, the rest
    -- from another
    (okMixF : ∀ k (S : Name → Bool) ρ₁ ρ₂ → OkF k ρ₁ → OkF k ρ₂ → OkF k (λ m → DB.if S m then ρ₁ m else ρ₂ m))
    -- the registers a jump hands on: the variables' are the machine's
    (allSub : ∀ n → n ∈N lcAll cfgF → n ∈N lcAll cfgO)
    -- what a call clobbers: what the convention lists, in both (the
    -- machine's also the parts of what it lists)
    (clobOF : ∀ c → lcClobbers cfgO c ≡ lcClobbers cfgF c)
    (listedF : ∀ c n → PF.clobB c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
    -- the variables' file: a call's writes reach what they write alone, each
    -- a register that fits; each name among its parts
    (touchF : ∀ c n → PF.touchB c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
    (clobFitF : ∀ k c m → In m (lcClobbers cfgF c) → RegFile.Fits (RFf k) (PF.clobReg m))
    (selfPartF : SelfPart cfgF) where
    open ProgOk cfgO F RFo P E progP using () renaming (done-ok to done-okO)
    open ProgOk cfgF F RFf P E progQ using () renaming (done-ok to done-okF)
    open ProgKeep cfgO F RFo P E progP using () renaming (keep-done to keepO; done-regs to regsO)
    open ProgKeep cfgF F RFf P E progQ using () renaming (keep-done to keepF)

    tf : ∀ {b : Bool} → b ≡ True → b ≡ False → ⊥
    tf refl ()

    -- -----------------------------------------------------------------------
    -- Calls: the callee starts from the very state; what it gives back is
    -- put together name by name

    -- what the convention lists, the variables' call clobbers; and what
    -- that clobbers, the machine's
    kTl : ∀ c m → elem m (lcClobbers cfgF c) ≡ True → PF.clobB c m ≡ True
    kTl c m h = or-l {elem m (lcClobbers cfgF c)} {PF.partOfAny m (lcClobbers cfgF c)} h

    -- wholly clobbered in the variables': listed, so in the machine's
    clF : ∀ c n → PF.clobB c n ≡ True → PO.clobB c n ≡ True
    clF c n h = or-l {elem n (lcClobbers cfgO c)} {PO.partOfAny n (lcClobbers cfgO c)}
                  (subst (λ (l : List Name) → elem n l ≡ True) (sym (clobOF c)) (listedF c n h))

    fo : ∀ c m → PF.clobB c m ≡ True → PO.clobB c m ≡ True
    fo c m h = or-l {elem m (lcClobbers cfgO c)} {PO.partOfAny m (lcClobbers cfgO c)}
                 (subst (λ (l : List Name) → elem m l ≡ True) (sym (clobOF c)) (listedF c m h))

    mix : (Name → Bool) → (Name → ℤ) → (Name → ℤ) → Name → ℤ
    mix S ρ₁ ρ₂ m = DB.if S m then ρ₁ m else ρ₂ m

    mix-T : ∀ S ρ₁ ρ₂ m → S m ≡ True → mix S ρ₁ ρ₂ m ≡ ρ₁ m
    mix-T S ρ₁ ρ₂ m h = cong (λ b → DB.if b then ρ₁ m else ρ₂ m) h

    mix-F : ∀ S ρ₁ ρ₂ m → S m ≡ False → mix S ρ₁ ρ₂ m ≡ ρ₂ m
    mix-F S ρ₁ ρ₂ m h = cong (λ b → DB.if b then ρ₁ m else ρ₂ m) h

    or-r′ : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
    or-r′ True  h = refl
    or-r′ False h = h

    inE : ∀ m xs → In m xs → elem m xs ≡ True
    inE m (x ∷ xs) in-here      = or-l {m == m} {elem m xs} (eqS-refl m)
    inE m (x ∷ xs) (in-there i) = or-r′ (m == x) (inE m xs i)

    -- The variables' state after a call: the variables' clobbered
    -- registers written with the machine caller's values after it. It is
    -- the machine's where the call clobbers, else the caller's (`τw-eq`).
    fv : St → Name → ℕ
    fv σ′ m = mod2 (bits (regW (PF.clobReg m))) (regs σ′ m)

    τw : ℕ → Conv → St → St → St
    τw k c σ′ τ = st (PF.clobWrites k c (fv σ′) (regs τ)) (bytes σ′)

    τw-ok : ∀ k c σ′ τ → OkF k (regs τ) → OkF k (regs (τw k c σ′ τ))
    τw-ok k c σ′ τ ok = PWF.wb-ok k (fv σ′) (lcClobbers cfgF c) (regs τ) ok

    τw-T : ∀ k c σ′ τ n → OkF k (mix (PF.clobB c) (regs σ′) (regs τ)) → PF.clobB c n ≡ True
         → regs (τw k c σ′ τ) n ≡ mix (PF.clobB c) (regs σ′) (regs τ) n
    τw-T k c σ′ τ n ok₀ e =
      trans (PWF.wb-covers k (fv σ′) (lcClobbers cfgF c) (regs τ) (mix (PF.clobB c) (regs σ′) (regs τ)) n (PWF.clob-covers selfPartF c n e))
            (PWF.wb-self k (fv σ′) (lcClobbers cfgF c) (mix (PF.clobB c) (regs σ′) (regs τ)) ok₀
               (λ m i → clobFitF k c m i ,
                        cong (mod2 (bits (regW (PF.clobReg m)))) (mix-T (PF.clobB c) (regs σ′) (regs τ) m (kTl c m (inE m (lcClobbers cfgF c) i)))) n)

    τw-F2 : ∀ k c σ′ τ n → PF.clobB c n ≡ False → (b : Bool) → PF.touchB c n ≡ b
          → regs (τw k c σ′ τ) n ≡ mix (PF.clobB c) (regs σ′) (regs τ) n
    τw-F2 k c σ′ τ n e True  t = magic (tf (kTl c n (touchF c n t)) e)
    τw-F2 k c σ′ τ n e False t =
      trans (PWF.wb-frame k (fv σ′) (lcClobbers cfgF c) (regs τ) n t) (sym (mix-F (PF.clobB c) (regs σ′) (regs τ) n e))

    τw-b : ∀ k c σ′ τ n → OkF k (mix (PF.clobB c) (regs σ′) (regs τ)) → (b : Bool) → PF.clobB c n ≡ b
         → regs (τw k c σ′ τ) n ≡ mix (PF.clobB c) (regs σ′) (regs τ) n
    τw-b k c σ′ τ n ok₀ True  e = τw-T k c σ′ τ n ok₀ e
    τw-b k c σ′ τ n ok₀ False e = τw-F2 k c σ′ τ n e (PF.touchB c n) refl

    τw-eq : ∀ k c σ′ τ → OkF k (mix (PF.clobB c) (regs σ′) (regs τ)) → ∀ n → regs (τw k c σ′ τ) n ≡ mix (PF.clobB c) (regs σ′) (regs τ) n
    τw-eq k c σ′ τ ok₀ n = τw-b k c σ′ τ n ok₀ (PF.clobB c n) refl

    -- where the variables' call clobbers, the machine caller's
    τw-cl : ∀ k c σ′ τ → OkF k (mix (PF.clobB c) (regs σ′) (regs τ)) → ∀ m → PF.clobB c m ≡ True → regs σ′ m ≡ regs (τw k c σ′ τ) m
    τw-cl k c σ′ τ ok₀ m h = sym (trans (τw-eq k c σ′ τ ok₀ m) (mix-T (PF.clobB c) (regs σ′) (regs τ) m h))

    -- the caller's stack, by the stack pointer
    above-FO : ∀ {b b′} a → b ≡ b′ → PF.Above b′ a → PO.Above b a
    above-FO {b} {b′} a hb h =
      subst (λ x → DB.if pDown P then mod2 PO.spW x ℕ.≤ a else a ℕ.< mod2 PO.spW x) (sym hb) h

    base-eq : ∀ {σ τ} args avs → regs σ (regName (pSp P)) ≡ regs τ (regName (pSp P)) → regs σ sp0Name ≡ regs τ sp0Name
            → PO.callerBase σ args avs ≡ PF.callerBase τ args avs
    base-eq args avs h1 h2 = cong₂ (λ x y → HM.maybe x (λ d → y ℤ.+ s64 d) (depthOf args avs)) h1 h2

    entry-eq : ∀ {σ τ} args avs c → regs σ (regName (pSp P)) ≡ regs τ (regName (pSp P)) → regs σ sp0Name ≡ regs τ sp0Name
             → PO.entrySp σ args avs c ≡ PF.entrySp τ args avs c
    entry-eq {σ} {τ} args avs c h1 h2 =
      cong (λ b → mod2 PO.spW (DB.if pDown P then b ℤ.- + pPush P c else b ℤ.+ + pPush P c)) (base-eq {σ} {τ} args avs h1 h2)

    store-b : ∀ (b : Bool) w {e e′} v {μ μ′ : ℕ → ℤ} → e ≡ e′ → (∀ a → μ a ≡ μ′ a)
            → ∀ a → (DB.if b then storeAt cp w e v μ else μ) a ≡ (DB.if b then storeAt cp w e′ v μ′ else μ′) a
    store-b True  w {e} v refl hm a = storeAt-same cp _ _ hm w e v a
    store-b False w v refl hm a = hm a

    mem-eq : ∀ tv args avs c {σ τ} → SameMem σ τ → regs σ (regName (pSp P)) ≡ regs τ (regName (pSp P)) → regs σ sp0Name ≡ regs τ sp0Name
           → ∀ a → PO.enterMem tv σ args avs c a ≡ PF.enterMem tv τ args avs c a
    mem-eq tv args avs c {σ} {τ} hm h1 h2 a =
      putSlots-cong cp PO.spW args avs (entry-eq {σ} {τ} args avs c h1 h2) (store-b (0 <ᵇ pPush P c) (ℕ.suc cp ℕ.* pPush P c) (raOf E tv) (cong (PO.raAt c) (entry-eq {σ} {τ} args avs c h1 h2)) hm) a

    args-eq : ∀ gs vs σ → PO.ArgsIn gs vs σ → PF.ArgsIn gs vs σ
    args-eq (g ∷ gs) (v ∷ vs) σ (a , r) = a , args-eq gs vs σ r
    args-eq (g ∷ gs) []       σ _ = tt
    args-eq []       _        σ _ = tt

    enterR : ∀ {k tv args avs args′ avs′ c σ τ σi} → CallR k σ args avs τ args′ avs′ → PO.Enter tv σ args avs c σi
           → Σ St (λ τi → PF.Enter tv τ args′ avs′ c τi × Same tv σi τi)
    enterR {k} {tv} {args} {avs} {c = c} {σ} {τ} {σi} (hm , ns , refl , refl , _) (eb , ok , ai , rs , r0 , li , mi , ps) =
      σi , ((λ a → trans (eb a) (mem-eq tv args avs c {σ} {τ} hm (ns _ in-here) (ns _ (in-there in-here)) a)) , okOF tv _ ok , args-eq args avs σi ai ,
            subst (λ e → PF.ReadsAs (pSp P) e σi) (entry-eq {σ} {τ} args avs c (ns _ in-here) (ns _ (in-there in-here))) rs ,
            subst (λ e → PF.ReadsAs PF.sp0R e σi) (entry-eq {σ} {τ} args avs c (ns _ in-here) (ns _ (in-there in-here))) r0 , li , mi ,
            subst (λ e → pStack P e ≡ True) (entry-eq {σ} {τ} args avs c (ns _ in-here) (ns _ (in-there in-here))) ps) ,
      (λ _ → refl) , (λ _ → refl) , ok , okOF tv _ ok

    -- what an external call sets: where the variables' call clobbers, the
    -- machine's sets it too
    sets-by : ∀ c {σ′ τ′} r v → (b : Bool) → PF.clobB c (regName r) ≡ b → (PF.clobB c (regName r) ≡ True → regs σ′ (regName r) ≡ regs τ′ (regName r))
            → DB.if PO.clobB c (regName r) then PO.ReadsAs r v σ′ else ⊤ → DB.if PF.clobB c (regName r) then PF.ReadsAs r v τ′ else ⊤
    sets-by c {σ′} {τ′} r v True e hc s =
      subst (λ b → DB.if b then PF.ReadsAs r v τ′ else ⊤) (sym e)
        (trans (cong (mod2 (bits (regW r))) (sym (hc e))) (subst (λ b → DB.if b then PO.ReadsAs r v σ′ else ⊤) (fo c _ e) s))
    sets-by c {σ′} {τ′} r v False e hc s = subst (λ b → DB.if b then PF.ReadsAs r v τ′ else ⊤) (sym e) tt

    sets : ∀ c {σ′ τ′} xs → (∀ m → PF.clobB c m ≡ True → regs σ′ m ≡ regs τ′ m) → PO.SetsIn c xs σ′ → PF.SetsIn c xs τ′
    sets c []                  hc _       = tt
    sets c {σ′} {τ′} ((r HT., v) ∷ rest) hc (s , ss) =
      sets-by c {σ′} {τ′} r v (PF.clobB c (regName r)) refl (hc (regName r)) s , sets c {σ′} {τ′} rest hc ss

    -- the variables' state after an external call: what it clobbers, the
    -- machine's; the rest, the caller's
    ext-mix : ∀ k c tv xs {s s′ μ μ′ b b′ σ τ σ′} → s ≡ s′ → (∀ a → μ a ≡ μ′ a) → b ≡ b′ → OkF k (regs τ)
            → PO.ExtLeave k c (ext E tv xs s μ) b σ σ′ → PF.ExtLeave k c (ext E tv xs s′ μ′) b′ τ (τw k c σ′ τ)
    ext-mix k c tv xs {s} {μ = μ} {μ′} {b} {b′} {σ} {τ} {σ′} refl hμ hb okτ (m , ok , si , _ , mi , hy) =
      (λ a h → trans (m a (above-FO {b} {b′} a hb h)) (proj₂ (ext-cong E tv xs s μ μ′ hμ) a)) ,
      τw-ok k c σ′ τ okτ ,
      sets c (HT.fst (ext E tv xs s μ′)) (τw-cl k c σ′ τ (okMixF k (PF.clobB c) (regs σ′) (regs τ) (okOF k _ ok) okτ))
           (subst (λ ys → PO.SetsIn c ys σ′) (proj₁ (ext-cong E tv xs s μ μ′ hμ)) si) ,
      (fv σ′ , λ n → refl) ,
      (λ r v i cl → trans (cong (mod2 (bits (regW r))) (sym (τw-cl k c σ′ τ (okMixF k (PF.clobB c) (regs σ′) (regs τ) (okOF k _ ok) okτ) (regName r) cl))) (mi r v i (clF c (regName r) cl))) , hy

    extR : ∀ {k tv args avs args′ avs′ c σ τ σ′ ev} → CallR k σ args avs τ args′ avs′
         → PO.ExtDone k tv args avs c σ σ′ ev → lookupM (+ tv) PF.byEntry ≡ HM.Nothing
         → Σ St (λ τ′ → PF.ExtDone k tv args′ avs′ c τ τ′ ev × AfterR k c σ τ σ′ τ′)
    extR {k} {tv} {args} {avs} {c = c} {σ} {τ} {σ′} (hm , ns , refl , refl , okτ) (hn , X , ev) hq =
      τw k c σ′ τ ,
      (hq , ext-mix k c tv (realArgs args avs) {μ = PO.enterMem tv σ args avs c} {PF.enterMem tv τ args avs c} {PO.callerBase σ args avs} {PF.callerBase τ args avs} {σ} {τ} {σ′}
                    (entry-eq {σ} {τ} args avs c (ns _ in-here) (ns _ (in-there in-here)))
                    (mem-eq tv args avs c {σ} {τ} hm (ns _ in-here) (ns _ (in-there in-here)))
                    (base-eq {σ} {τ} args avs (ns _ in-here) (ns _ (in-there in-here))) okτ X , ev) ,
      (λ a → refl) , τw-cl k c σ′ τ (okMixF k (PF.clobB c) (regs σ′) (regs τ) (okOF k _ (proj₁ (proj₂ X))) okτ)

    extTail : ∀ {tv σ τ σe} → Same tv σ τ → PO.ExtLeave tv (Std []) (ext E tv [] (mod2 PO.spW (PO.spOf σ)) (bytes σ)) (PO.spOf σ) σ σe
            → Σ St (λ τe → PF.ExtLeave tv (Std []) (ext E tv [] (mod2 PF.spW (PF.spOf τ)) (bytes τ)) (PF.spOf τ) τ τe × RetR tv (lcClobbers cfgO (Std [])) σe τe)
    extTail {tv} {σ} {τ} {σe} (hr , hm , okσ , okτ) X =
      τw tv (Std []) σe τ ,
      ext-mix tv (Std []) tv [] {μ = bytes σ} {bytes τ} {PO.spOf σ} {PF.spOf τ} {σ} {τ} {σe} (cong (mod2 PO.spW) (hr (regName (pSp P)))) hm (hr (regName (pSp P))) okτ X ,
      (λ n h → τw-cl tv (Std []) σe τ (okMixF tv (PF.clobB (Std [])) (regs σe) (regs τ) (okOF tv _ (proj₁ (proj₂ X))) okτ) n
                 (kTl (Std []) n (subst (λ (l : List Name) → elem n l ≡ True) (clobOF (Std [])) h))) ,
      (λ a → refl)

    -- the variables' state a callee leaves: the same, the machine caller's
    -- after the call where the call clobbers (what it returns among it:
    -- the callee's, the same where the returns are related); else the
    -- caller's. A state of the caller's file.
    leaveR : ∀ {k tv f args avs args′ avs′ c σ τ σe τe σ′} → lookupM (+ tv) PO.byEntry ≡ HM.Just f
           → CallR k σ args avs τ args′ avs′ → RetR tv (fRets f) σe τe → PO.Leave k c (fRets f) (PO.callerBase σ args avs) σ σe σ′
           → Σ St (λ τ′ → PF.Leave k c (fRets f) (PF.callerBase τ args′ avs′) τ τe τ′ × AfterR k c σ τ σ′ τ′)
    leaveR {k} {tv} {f} {args} {avs} {c = c} {σ} {τ} {σe} {τe} {σ′} h (hm , ns , refl , refl , okτ) (hr , hme) (m , ok , (R , rt) , mi , hy) =
      τw k c σ′ τ ,
      ((λ a q → trans (m a (above-FO {PO.callerBase σ args avs} {PF.callerBase τ args avs} a (base-eq {σ} {τ} args avs (ns _ in-here) (ns _ (in-there in-here))) q)) (hme a)) ,
       τw-ok k c σ′ τ okτ ,
       ((fv σ′ , λ n → refl) ,
        (λ n e cl → trans (sym (τw-cl k c σ′ τ (okMixF k (PF.clobB c) (regs σ′) (regs τ) (okOF k _ ok) okτ) n cl)) (trans (rt n e (clF c n cl)) (hr n e)))) ,
       (λ r v i cl → trans (cong (mod2 (bits (regW r))) (sym (τw-cl k c σ′ τ (okMixF k (PF.clobB c) (regs σ′) (regs τ) (okOF k _ ok) okτ) (regName r) cl))) (mi r v i (clF c (regName r) cl))) , hy) ,
      (λ a → refl) , τw-cl k c σ′ τ (okMixF k (PF.clobB c) (regs σ′) (regs τ) (okOF k _ ok) okτ)

    tailE : ∀ {tv a σ τ σ′} → Same tv σ τ → PO.TailEnter a σ σ′ → Σ St (λ τ′ → PF.TailEnter a τ τ′ × Same a σ′ τ′)
    tailE {tv} {a0} {σ} {τ} {σ′} (hr , hm , _ , _) (mb , ok , rg , r0 , mi , ps) =
      σ′ , ((λ a → trans (mb a) (hm a)) , okOF a0 _ ok , (λ n h v → trans (rg n (allSub n h) v) (hr n)) ,
            subst (λ x → PF.ReadsAs PF.sp0R (mod2 PO.spW x) σ′) (hr (regName (pSp P))) r0 , mi ,
            subst (λ x → pStack P (mod2 PO.spW x) ≡ True) (hr (regName (pSp P))) ps) ,
      (λ _ → refl) , (λ _ → refl) , ok , okOF a0 _ ok

    retR : ∀ {tv rs xs xs′ σ τ vs} → RetFR tv rs xs σ xs′ τ → PO.evalR σ (map argVal xs) ≡ just vs
         → Σ (List ℕ) (λ vs′ → PF.evalR τ (map argVal xs′) ≡ just vs′ × RetR tv rs (PO.retSt tv (map argReg xs) vs σ) (PF.retSt tv (map argReg xs′) vs′ τ))
    retR {vs = vs} R ev = vs , proj₁ (R ev) , proj₂ (R ev)

    -- What separation's theorem is for one function, of the program: given
    -- its blocks' premises and that a return gives every register the
    -- function returns.
    RetsIn : Func → Set
    RetsIn f = ∀ b → In b (fBlocks f) → ∀ xs → bTerm b ≡ TRet xs → ∀ n → elem n (fRets f) ≡ True → In n (map (λ x → regName (argReg x)) xs)

    -- -----------------------------------------------------------------------
    -- One function: its separation's configuration and the model's laws for
    -- its views

    module PerFun (tv : ℕ) (sc : SepCfg) (M : SepModel sc F cfgO cfgF (RFo tv) (RFf tv))
      (clobS : ∀ c → scClobbers sc c ≡ lcClobbers cfgF c)
      (sigsO : lcSigs cfgO ≡ scSigs sc) (sigsF : lcSigs cfgF ≡ scSigs sc)
      -- what the machine's call writes reaches: a name no view lists, only
      -- by its own write; a view's part, by its own or its whole's; a
      -- view's whole, by its own or a part's
      (touchNV : ∀ c n → NonView sc n → PO.touchB c n ≡ True → K sc c n ≡ True)
      (touchPart : ∀ c {u o p} → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → PO.touchB c (regName p) ≡ True
                 → K sc c (wn u) ≡ True ⊎ K sc c (regName p) ≡ True)
      (touchWhole : ∀ c {u} m → u ∈V viewsOf sc → In m (lcClobbers cfgO c) → wn u ∈N lcOverlaps cfgO m
                  → (m ≡ wn u) ⊎ Σ ℕ (λ o → Σ Reg (λ p → In (+ o HT., p) (vParts u) × regName p ≡ m)))
      -- a part's write leaves its whole's other bits
      (partBits : ∀ ρ {u o p} v i → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → (i ℕ.< o ⊎ o ℕ.+ bits (regW p) ℕ.≤ i)
                → bitAt (mod2 (WW u) (RegFile.write (RFo tv) (PO.clobReg (regName p)) v ρ (wn u))) i ≡ bitAt (mod2 (WW u) (ρ (wn u))) i)
      -- a state holds a view's registers' bits and no more
      (rangeOp : ∀ ρ {u o p} → OkO tv ρ → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → ρ (regName p) ≡ + mod2 (bits (regW p)) (ρ (regName p)))
      (rangeOw : ∀ ρ {u} → OkO tv ρ → u ∈V viewsOf sc → ρ (wn u) ≡ + mod2 (WW u) (ρ (wn u)))
      (rangeFp : ∀ ρ {u o p} → OkF tv ρ → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → ρ (regName p) ≡ + mod2 (bits (regW p)) (ρ (regName p)))
      (rangeFw : ∀ ρ {u} → OkF tv ρ → u ∈V viewsOf sc → ρ (wn u) ≡ + mod2 (WW u) (ρ (wn u)))
      -- the stack pointer and sp0 are no view's
      (spNV : NonView sc (regName (pSp P))) (sp0NV : NonView sc sp0Name) where
      open SepModel M
      open Rels sc F M using (VS; SRel; r-mem; r-oth; r-part; r-whole; r-rest; r-okO; r-okF; NoPart; whole-eq)
      open Reads sc F M using (WOK)
      open RetOKs sc F M using (RetOK; RetApart)

      kT : ∀ c m → K sc c m ≡ True → PF.clobB c m ≡ True
      kT c m h = kTl c m (subst (λ (l : List Name) → elem m l ≡ True) (clobS c) h)

      -- alike where the variables' call clobbers: alike where separation asks
      gives : ∀ {c σ′ τ′} → SameMem σ′ τ′ → (∀ m → PF.clobB c m ≡ True → regs σ′ m ≡ regs τ′ m) → SepGives sc c σ′ τ′
      gives {c} hm hc =
        sep-gives hm (λ m _ k → hc m (kT c m k)) (λ {u} {o} {p} _ _ k → cong (mod2 (bits (regW p))) (hc (regName p) (kT c _ k)))
                  (λ {u} _ k → cong (mod2 (WW u)) (hc (wn u) (kT c _ k)))

      call-nv : ∀ n → In n callNs → NonView sc n
      call-nv _ in-here = spNV
      call-nv _ (in-there in-here) = sp0NV

      -- not clobbered by the convention: not reached by the variables' call
      kF-by : ∀ c m (b : Bool) → PF.touchB c m ≡ b → K sc c m ≡ False → PF.touchB c m ≡ False
      kF-by c m True  e h = magic (tf (subst (λ (l : List Name) → elem m l ≡ True) (sym (clobS c)) (touchF c m e)) h)
      kF-by c m False e h = e

      kF : ∀ c m → K sc c m ≡ False → PF.touchB c m ≡ False
      kF c m = kF-by c m (PF.touchB c m) refl

      -- nor, of a register no view names, by the machine's
      kO-by : ∀ c m (b : Bool) → PO.touchB c m ≡ b → NonView sc m → K sc c m ≡ False → PO.touchB c m ≡ False
      kO-by c m True  e nv h = magic (tf (touchNV c m nv e) h)
      kO-by c m False e nv h = e

      kO : ∀ c m → NonView sc m → K sc c m ≡ False → PO.touchB c m ≡ False
      kO c m = kO-by c m (PO.touchB c m) refl

      -- nor a part neither it nor its whole clobbers
      kOp-or : ∀ c {u p} → K sc c (wn u) ≡ False → K sc c (regName p) ≡ False → K sc c (wn u) ≡ True ⊎ K sc c (regName p) ≡ True → ⊥
      kOp-or c kw kp (inj₁ e) = tf e kw
      kOp-or c kw kp (inj₂ e) = tf e kp

      kOp-by : ∀ c {u o p} (b : Bool) → PO.touchB c (regName p) ≡ b → u ∈V VS → In (+ o HT., p) (vParts u)
             → K sc c (wn u) ≡ False → K sc c (regName p) ≡ False → PO.touchB c (regName p) ≡ False
      kOp-by c {u} {o} {p} True  e iu t kw kp = magic (kOp-or c {u} {p} kw kp (touchPart c iu t e))
      kOp-by c False e iu t kw kp = e

      -- a whole it does not clobber: its bits outside the parts it does,
      -- each write of the call leaves (a part's its other bits, the rest
      -- do not reach it)
      K-of : ∀ c m → In m (lcClobbers cfgO c) → K sc c m ≡ True
      K-of c m i = subst (λ (l : List Name) → elem m l ≡ True) (trans (clobOF c) (sym (clobS c))) (inE m (lcClobbers cfgO c) i)

      mutual
        bits-w : ∀ c {u} i → u ∈V VS → K sc c (wn u) ≡ False
               → (∀ {o p} → In (+ o HT., p) (vParts u) → K sc c (regName p) ≡ True → i ℕ.< o ⊎ o ℕ.+ bits (regW p) ℕ.≤ i)
               → ∀ f ms ρ → (∀ m → In m ms → In m (lcClobbers cfgO c))
               → bitAt (mod2 (WW u) (PO.writesBy tv f ms ρ (wn u))) i ≡ bitAt (mod2 (WW u) (ρ (wn u))) i
        bits-w c i iu kw H f []       ρ sub = refl
        bits-w c {u} i iu kw H f (m ∷ ms) ρ sub = bw-b c {u} i iu kw H f m ms ρ sub (memberN (wn u) (lcOverlaps cfgO m)) refl

        bw-b : ∀ c {u} i → u ∈V VS → K sc c (wn u) ≡ False
             → (∀ {o p} → In (+ o HT., p) (vParts u) → K sc c (regName p) ≡ True → i ℕ.< o ⊎ o ℕ.+ bits (regW p) ℕ.≤ i)
             → ∀ f m ms ρ → (∀ x → In x (m ∷ ms) → In x (lcClobbers cfgO c)) → (b : Bool) → memberN (wn u) (lcOverlaps cfgO m) ≡ b
             → bitAt (mod2 (WW u) (PO.writesBy tv f (m ∷ ms) ρ (wn u))) i ≡ bitAt (mod2 (WW u) (ρ (wn u))) i
        bw-b c {u} i iu kw H f m ms ρ sub False e =
          trans (cong (λ z → bitAt (mod2 (WW u) z) i) (RegFile.frame (RFo tv) (PO.clobReg m) (f m) (PO.writesBy tv f ms ρ) (wn u) e))
                (bits-w c i iu kw H f ms ρ (λ x j → sub x (in-there j)))
        bw-b c {u} i iu kw H f m ms ρ sub True e =
          bw-w c {u} i iu kw H f m ms ρ sub (touchWhole c m iu (sub m in-here) e)

        bw-w : ∀ c {u} i → u ∈V VS → K sc c (wn u) ≡ False
             → (∀ {o p} → In (+ o HT., p) (vParts u) → K sc c (regName p) ≡ True → i ℕ.< o ⊎ o ℕ.+ bits (regW p) ℕ.≤ i)
             → ∀ f m ms ρ → (∀ x → In x (m ∷ ms) → In x (lcClobbers cfgO c))
             → (m ≡ wn u) ⊎ Σ ℕ (λ o → Σ Reg (λ p → In (+ o HT., p) (vParts u) × regName p ≡ m))
             → bitAt (mod2 (WW u) (PO.writesBy tv f (m ∷ ms) ρ (wn u))) i ≡ bitAt (mod2 (WW u) (ρ (wn u))) i
        bw-w c {u} i iu kw H f m ms ρ sub (inj₁ refl) = magic (tf (K-of c (wn u) (sub (wn u) in-here)) kw)
        bw-w c {u} i iu kw H f .(regName p) ms ρ sub (inj₂ (o , p , t , refl)) =
          trans (partBits (PO.writesBy tv f ms ρ) (f (regName p)) i iu t (H t (K-of c (regName p) (sub (regName p) in-here))))
                (bits-w c i iu kw H f ms ρ (λ x j → sub x (in-there j)))

      keep-bits : ∀ {c σ σ′} → PO.CallRegs tv c σ σ′ → ∀ {u} → u ∈V VS → K sc c (wn u) ≡ False → ∀ i
                → (∀ {o p} → In (+ o HT., p) (vParts u) → K sc c (regName p) ≡ True → i ℕ.< o ⊎ o ℕ.+ bits (regW p) ℕ.≤ i)
                → bitAt (mod2 (WW u) (regs σ′ (wn u))) i ≡ bitAt (mod2 (WW u) (regs σ (wn u))) i
      keep-bits {c} {σ} {σ′} (f , eq) {u} iu kw i H =
        trans (cong (λ z → bitAt (mod2 (WW u) z) i) (eq (wn u))) (bits-w c i iu kw H f (lcClobbers cfgO c) (regs σ) (λ x j → j))

      -- -----------------------------------------------------------------------
      -- Separation's world, of the program's calls at depth n

      module AtDepth (n : ℕ) (cs : CallsSim n tv) (cc : CallsCut n tv) where

        sees-call : ∀ {c σ τ gs avs} → Sees sc callNs c σ τ → OkF tv (regs τ) → CallR tv σ gs avs τ gs avs
        sees-call (m , ns , _) o = m , ns , refl , refl , o

        after-gives : ∀ {c σ τ σ′} {X : St → Set} → Σ St (λ τ′ → X τ′ × AfterR tv c σ τ σ′ τ′) → Σ St (λ τ′ → X τ′ × SepGives sc c σ′ τ′)
        after-gives (τ′ , d , (hm , hc)) = τ′ , d , gives hm hc

        SW : SepWorld sc F
        SW = record
          { cfgO = cfgO ; cfgF = cfgF ; RFo = RFo tv ; RFf = RFf tv ; model = M ; Wo = PO.callsAt n tv ; Wf = PF.callsAt n tv
          ; c-okO = λ d _ → done-okO n d ; c-okF = λ d _ → done-okF n d
          ; callNames = callNs ; call-nv = call-nv
          ; c-step = λ {t} {gs} {avs} {c} {σ} {τ} {σ′} {e} s o d →
              after-gives {c} {σ} {τ} {σ′} {λ τ′ → done (PF.callsAt n tv) t gs avs c τ τ′ e} (cs (sees-call s o) d)
          ; c-cut = λ s o k → cc (sees-call s o) k
          ; c-keepF = λ {t} {gs} {avs} {c} d m h → keepF n m d (kF c m h)
          ; c-keepO = λ {t} {gs} {avs} {c} d m nv h → keepO n m d (kO c m nv h)
          ; c-keepO-part = λ {t} {gs} {avs} {c} d {u} {o} {p} iu t kw kp →
              cong (mod2 (bits (regW p))) (keepO n (regName p) d (kOp-by c (PO.touchB c (regName p)) refl iu t kw kp))
          ; c-keepO-bits = λ {t} {gs} {avs} {c} {σ} {σ′} d {u} iu kw i H →
              keep-bits {c} {σ} {σ′} (regsO n d) iu kw i H
          ; sigsO = sigsO ; sigsF = sigsF }

      -- -----------------------------------------------------------------------
      -- A return: its registers written in both register files, each
      -- separation's assignment (Sep.Assign), in the world with no calls

      open Assigns sc F (bare M sigsO sigsF) using (asg-rel)

      -- the holders after a return's writes
      hw : List Reg → List ℕ → Held → Held
      hw (g ∷ gs) (v ∷ vs) h = wrote VS (hw gs vs h) (regName g)
      hw (g ∷ gs) []       h = h
      hw []       _        h = h

      -- values of their registers' widths
      Fits : List Reg → List ℕ → Set
      Fits (g ∷ gs) (v ∷ vs) = (v ℕ.< 2 ℕ.^ bits (regW g)) × Fits gs vs
      Fits (g ∷ gs) []       = ⊤
      Fits []       _        = ⊤

      rets-rel : ∀ gs vs {h σ τ} → SRel h σ τ → Fits gs vs → (∀ g → In g gs → WOK g) → (∀ g → In g gs → RegFile.Fits (RFo tv) g)
               → SRel (hw gs vs h) (PO.retSt tv gs vs σ) (PF.retSt tv gs vs τ)
      rets-rel (g ∷ gs) (v ∷ vs) R (lt , fs) wk gf = asg-rel (rets-rel gs vs R fs (λ g′ i → wk g′ (in-there i)) (λ g′ i → gf g′ (in-there i))) g v lt (wk g in-here) (gf g in-here)
      rets-rel (g ∷ gs) []       R _ _ _ = R
      rets-rel []       _        R _ _ _ = R

      bind-cons′ : ∀ (m : Maybe ℕ) (ms : Maybe (List ℕ)) vs → (m >>= λ v → ms >>= λ ws → just (v ∷ ws)) ≡ just vs
                 → Σ ℕ (λ v → Σ (List ℕ) (λ ws → (vs ≡ v ∷ ws) × ((m ≡ just v) × (ms ≡ just ws))))
      bind-cons′ (just v) (just ws) .(v ∷ ws) refl = v , ws , refl , refl , refl
      bind-cons′ (just v) nothing   vs ()
      bind-cons′ nothing  ms        vs ()

      fits-by : ∀ σ x (xs : List Arg) vs → (argVal x ∶ regW (argReg x))
              → (∀ ws → PO.evalR σ (map argVal xs) ≡ just ws → Fits (map argReg xs) ws)
              → Σ ℕ (λ v → Σ (List ℕ) (λ ws → (vs ≡ v ∷ ws) × ((Meaning.eval (mach F σ) (argVal x) ≡ just v) × (PO.evalR σ (map argVal xs) ≡ just ws))))
              → Fits (argReg x ∷ map argReg xs) vs
      fits-by σ x xs .(v ∷ ws) ty ih (v , ws , refl , e1 , e2) = range (mach F σ) ty e1 , ih ws e2

      vfits : ∀ σ (xs : List Arg) vs → (∀ x → In x xs → (argVal x ∶ regW (argReg x))) → PO.evalR σ (map argVal xs) ≡ just vs
           → Fits (map argReg xs) vs
      vfits σ []       .[] ty refl = tt
      vfits σ (x ∷ xs) vs  ty ev =
        fits-by σ x xs vs (ty x in-here) (λ ws e → vfits σ xs ws (λ y i → ty y (in-there i)) e)
          (bind-cons′ (Meaning.eval (mach F σ) (argVal x)) (PO.evalR σ (map argVal xs)) vs ev)

      -- a name other than another
      ne-by : ∀ (a b : String) → ¬ (b ≡ a) → (c : Bool) → (a == b) ≡ c → (a == b) ≡ False
      ne-by a b ne True  e = DE.⊥-elim (ne (sym (eqS a b e)))
      ne-by a b ne False e = e

      -- a part not held by its whole stays so, but where its whole is written
      pk-in2 : ∀ {u o p v m} → u ∈V VS → In (+ o HT., p) (vParts u) → v ∈V VS → wn v ≡ m → ¬ (m ≡ wn u)
             → ∀ {x} p′ → In (x HT., p′) (vParts v) → regName p′ ≡ regName p → ∃[ o′ ] (x ≡ + o′) → DE.⊥
      pk-in2 iu t iv ev nw p′ t′ e (o′ , refl) = nw (trans (sym ev) (cong wn (proj₁ (part-uniq iv iu t′ t e))))

      pk-in : ∀ {u o p v m} → u ∈V VS → In (+ o HT., p) (vParts u) → v ∈V VS → wn v ≡ m → ¬ (m ≡ wn u)
            → ∃[ op ] (In op (vParts v) × regName (HT.snd op) ≡ regName p) → DE.⊥
      pk-in iu t iv ev nw ((x HT., p′) , t′ , e) = pk-in2 iu t iv ev nw p′ t′ e (off-nat sc iv t′)

      pk-set : ∀ {u o p v} h m → u ∈V VS → In (+ o HT., p) (vParts u) → v ∈V VS → wn v ≡ m → ¬ (m ≡ wn u)
             → (m ≡ regName p ⊎ isWhole (heldAt h (regName p)) ≡ False)
             → (heldAt (setAll InWhole (partNames v) h) (regName p) ≡ InWhole × In (regName p) (partNames v))
               ⊎ heldAt (setAll InWhole (partNames v) h) (regName p) ≡ heldAt h (regName p)
             → isWhole (heldAt (setAll InWhole (partNames v) h) (regName p)) ≡ False
      pk-set {v = v} h m iu t iv ev nw q (inj₁ (_ , i)) = DE.⊥-elim (pk-in iu t iv ev nw (in-mapH-inv (λ op → regName (HT.snd op)) (vParts v) i))
      pk-set h m iu t iv ev nw (inj₂ nw′) (inj₂ e) = trans (cong isWhole e) nw′
      pk-set h m iu t iv ev nw (inj₁ mp′) (inj₂ e) = DE.⊥-elim (part-whole iu iv t (trans (sym mp′) (sym ev)))

      pk-ins : ∀ {p} h m → (b : Bool) → (regName p == m) ≡ b → (m ≡ regName p ⊎ isWhole (heldAt h (regName p)) ≡ False)
             → isWhole (heldAt (insertNM m InPart h) (regName p)) ≡ False
      pk-ins {p} h m True  e _ =
        cong isWhole (subst (λ z → heldAt (insertNM m InPart h) z ≡ InPart) (sym (eqS (regName p) m e)) (held-ins-same m InPart h))
      pk-ins {p} h m False e (inj₂ nw′) = trans (cong isWhole (held-ins-other (regName p) m InPart h e)) nw′
      pk-ins {p} h m False e (inj₁ mp′) = magic (T≢F (eqS-refl (regName p)) (subst (λ z → (regName p == z) ≡ False) mp′ e))

      pk-by : ∀ {u o p} h m → u ∈V VS → In (+ o HT., p) (vParts u) → ¬ (m ≡ wn u) → (m ≡ regName p ⊎ isWhole (heldAt h (regName p)) ≡ False)
            → ∀ mw → lookupWhole VS m ≡ mw → ∀ mp → lookupPart VS m ≡ mp → isWhole (heldAt (wroteBy mw mp m h) (regName p)) ≡ False
      pk-by {p = p} h m iu t nw q (HM.Just v) ew mp ep =
        pk-set h m iu t (proj₁ (lookupWhole-in VS m ew)) (proj₂ (lookupWhole-in VS m ew)) nw q (set-or InWhole (partNames v) h (regName p))
      pk-by {p = p} h m iu t nw q HM.Nothing ew (HM.Just _) ep = pk-ins {p} h m (regName p == m) refl q
      pk-by h m iu t nw (inj₂ nw′) HM.Nothing ew HM.Nothing ep = nw′
      pk-by h m iu t nw (inj₁ mp′) HM.Nothing ew HM.Nothing ep = magic (lookupPart-some VS iu t (subst (λ z → lookupPart VS z ≡ HM.Nothing) mp′ ep))

      pk : ∀ {u o p} h m → u ∈V VS → In (+ o HT., p) (vParts u) → ¬ (m ≡ wn u) → (m ≡ regName p ⊎ isWhole (heldAt h (regName p)) ≡ False)
         → isWhole (heldAt (wrote VS h m) (regName p)) ≡ False
      pk h m iu t nw q = pk-by h m iu t nw q _ refl _ refl

      -- a whole with no newer part stays so, but where a part is written
      wk-at : ∀ {u v o p} h m → u ∈V VS → v ∈V VS → wn v ≡ m → In (+ o HT., p) (vParts u) → (m ≡ wn u ⊎ NoPart h u)
            → (heldAt (setAll InWhole (partNames v) h) (regName p) ≡ InWhole × In (regName p) (partNames v))
              ⊎ heldAt (setAll InWhole (partNames v) h) (regName p) ≡ heldAt h (regName p)
            → isPart (heldAt (setAll InWhole (partNames v) h) (regName p)) ≡ False
      wk-at h m iu iv ev t q (inj₁ (e , _)) = cong isPart e
      wk-at h m iu iv ev t (inj₂ np) (inj₂ e) = trans (cong isPart e) (np t)
      wk-at {u} {v} {o} {p} h m iu iv ev t (inj₁ mu) (inj₂ e) =
        cong isPart (set-in InWhole (partNames v) h (regName p)
          (in-mapH (λ op → regName (HT.snd op)) (vParts v) (subst (λ z → In (+ o HT., p) (vParts z)) (sym (whole-uniq iv iu (trans ev mu))) t)))

      wk-by : ∀ {u} h m → u ∈V VS → (∀ {o p} → In (+ o HT., p) (vParts u) → ¬ (m ≡ regName p)) → (m ≡ wn u ⊎ NoPart h u)
            → ∀ mw → lookupWhole VS m ≡ mw → ∀ mp → lookupPart VS m ≡ mp → NoPart (wroteBy mw mp m h) u
      wk-by h m iu np q (HM.Just v) ew mp ep {o} {p} t =
        wk-at h m iu (proj₁ (lookupWhole-in VS m ew)) (proj₂ (lookupWhole-in VS m ew)) t q (set-or InWhole (partNames v) h (regName p))
      wk-by h m iu np (inj₂ nh) HM.Nothing ew (HM.Just _) ep {o} {p} t =
        trans (cong isPart (held-ins-other (regName p) m InPart h (ne-by (regName p) m (np t) (regName p == m) refl))) (nh t)
      wk-by h m iu np (inj₂ nh) HM.Nothing ew HM.Nothing ep t = nh t
      wk-by h m iu np (inj₁ mu) HM.Nothing ew mp ep t = magic (lookupWhole-some VS iu (subst (λ z → lookupWhole VS z ≡ HM.Nothing) mu ew))

      wk : ∀ {u} h m → u ∈V VS → (∀ {o p} → In (+ o HT., p) (vParts u) → ¬ (m ≡ regName p)) → (m ≡ wn u ⊎ NoPart h u)
         → NoPart (wrote VS h m) u
      wk h m iu np q = wk-by h m iu np q _ refl _ refl

      -- after a return's writes: a part returned is not held by its whole,
      -- where no whole of it is returned; a whole returned has no newer part,
      -- where no part of it is
      part-hw : ∀ {u o p} gs vs h → u ∈V VS → In (+ o HT., p) (vParts u) → SameLen gs vs → ∀ {gp} → In gp gs → regName gp ≡ regName p
              → (∀ g → In g gs → ¬ (regName g ≡ wn u)) → isWhole (heldAt (hw gs vs h) (regName p)) ≡ False
      part-hw (g ∷ gs) (v ∷ vs) h iu t (sl-cons l) in-here      e nw = pk (hw gs vs h) (regName g) iu t (nw g in-here) (inj₁ e)
      part-hw (g ∷ gs) (v ∷ vs) h iu t (sl-cons l) (in-there i) e nw =
        pk (hw gs vs h) (regName g) iu t (nw g in-here) (inj₂ (part-hw gs vs h iu t l i e (λ g′ j → nw g′ (in-there j))))

      whole-hw : ∀ {u} gs vs h → u ∈V VS → SameLen gs vs → ∀ {gw} → In gw gs → regName gw ≡ wn u
               → (∀ g → In g gs → ∀ {o p} → In (+ o HT., p) (vParts u) → ¬ (regName g ≡ regName p)) → NoPart (hw gs vs h) u
      whole-hw (g ∷ gs) (v ∷ vs) h iu (sl-cons l) in-here      e np = wk (hw gs vs h) (regName g) iu (np g in-here) (inj₁ e)
      whole-hw (g ∷ gs) (v ∷ vs) h iu (sl-cons l) (in-there i) e np =
        wk (hw gs vs h) (regName g) iu (np g in-here) (inj₂ (whole-hw gs vs h iu l i e (λ g′ j → np g′ (in-there j))))

      -- related, and every view's register in both, at its width: the same
      ret-part : ∀ {H σ′ τ′} → SRel H σ′ τ′ → ∀ {u x p} → u ∈V VS → In (x HT., p) (vParts u)
               → (∀ {o} → In (+ o HT., p) (vParts u) → isWhole (heldAt H (regName p)) ≡ False) → ∃[ o ] (x ≡ + o)
               → regs σ′ (regName p) ≡ regs τ′ (regName p)
      ret-part {H} {σ′} {τ′} Rf iu t pc (o , refl) =
        trans (rangeOp (regs σ′) (r-okO Rf) iu t) (trans (cong +_ (sym (r-part Rf iu t (pc t)))) (sym (rangeFp (regs τ′) (r-okF Rf) iu t)))

      ret-by : ∀ {H σ′ τ′} → SRel H σ′ τ′ → ∀ n
             → (∀ {u} → u ∈V VS → wn u ≡ n → NoPart H u)
             → (∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → regName p ≡ n → isWhole (heldAt H (regName p)) ≡ False)
             → ∀ mw → lookupWhole VS n ≡ mw → ∀ mp → lookupPart VS n ≡ mp → regs σ′ n ≡ regs τ′ n
      ret-by {H} {σ′} {τ′} Rf n wc pc (HM.Just u) ew mp ep =
        subst (λ z → regs σ′ z ≡ regs τ′ z) (proj₂ (lookupWhole-in VS n ew))
          (trans (rangeOw (regs σ′) (r-okO Rf) (proj₁ (lookupWhole-in VS n ew)))
            (trans (cong +_ (sym (whole-eq Rf (proj₁ (lookupWhole-in VS n ew)) (wc (proj₁ (lookupWhole-in VS n ew)) (proj₂ (lookupWhole-in VS n ew))))))
                   (sym (rangeFw (regs τ′) (r-okF Rf) (proj₁ (lookupWhole-in VS n ew))))))
      ret-by {H} {σ′} {τ′} Rf n wc pc HM.Nothing ew (HM.Just (u HT., (x HT., p))) ep =
        subst (λ z → regs σ′ z ≡ regs τ′ z) (proj₂ (proj₂ (lookupPart-in VS n ep)))
          (ret-part Rf (proj₁ (lookupPart-in VS n ep)) (proj₁ (proj₂ (lookupPart-in VS n ep)))
                    (λ t → pc (proj₁ (lookupPart-in VS n ep)) t (proj₂ (proj₂ (lookupPart-in VS n ep))))
                    (off-nat sc (proj₁ (lookupPart-in VS n ep)) (proj₁ (proj₂ (lookupPart-in VS n ep)))))
      ret-by Rf n wc pc HM.Nothing ew HM.Nothing ep = r-oth Rf n ew ep

      wok-by : ∀ (xs : List Arg) → (∀ x → In x xs → (argVal x ∶ regW (argReg x)) × WOK (argReg x)) → ∀ g → ∃[ x ] (In x xs × argReg x ≡ g) → WOK g
      wok-by xs tw .(argReg x) (x , ix , refl) = proj₂ (tw x ix)
      wok-of : ∀ (xs : List Arg) → (∀ x → In x xs → (argVal x ∶ regW (argReg x)) × WOK (argReg x)) → ∀ g → In g (map argReg xs) → WOK g
      wok-of xs tw g i = wok-by xs tw g (in-mapH-inv argReg xs i)

      cov-by : ∀ (xs : List Arg) n → ∃[ x ] (In x xs × regName (argReg x) ≡ n) → Σ Reg (λ g → In g (map argReg xs) × regName g ≡ n)
      cov-by xs n (x , ix , e) = argReg x , in-mapH argReg xs ix , e

      cov-at : ∀ (xs : List Arg) n → In n (map (λ x → regName (argReg x)) xs) → Σ Reg (λ g → In g (map argReg xs) × regName g ≡ n)
      cov-at xs n i = cov-by xs n (in-mapH-inv (λ x → regName (argReg x)) xs i)

      ret-n : ∀ gs vs h {σ′ τ′} → SRel (hw gs vs h) σ′ τ′ → RetApart gs → SameLen gs vs → ∀ n → Σ Reg (λ g → In g gs × regName g ≡ n)
            → regs σ′ n ≡ regs τ′ n
      ret-n gs vs h Rf ap sl n (g , ig , e) =
        ret-by Rf n (λ iu ew → whole-hw gs vs h iu sl ig (trans e (sym ew)) (λ g′ ig′ t eq → ap ig′ ig iu t eq (trans e (sym ew))))
                    (λ iu t ep → part-hw gs vs h iu t sl ig (trans e (sym ep)) (λ g′ ig′ eqw → ap ig ig′ iu t (trans e (sym ep)) eqw))
                    _ refl _ refl

      ret-fin2 : ∀ (rs : List Name) (xs : List Arg) {h σ′ τ′ vs} → SRel (hw (map argReg xs) vs h) σ′ τ′ → RetApart (map argReg xs)
               → (∀ n → elem n rs ≡ True → In n (map (λ x → regName (argReg x)) xs)) → SameLen (map argReg xs) vs → RetR tv rs σ′ τ′
      ret-fin2 rs xs {h} {vs = vs} Rf ap cov sl = (λ n hn → ret-n (map argReg xs) vs h Rf ap sl n (cov-at xs n (cov n hn))) , r-mem Rf

      -- A return: what the function returns, alike.
      ret-of : ∀ {rs xs xs′ σ τ h} → SRel h σ τ → RetOK (TRet xs)
             → (∀ {vs} → PO.evalR σ (map argVal xs) ≡ just vs → PF.evalR τ (map argVal xs′) ≡ just vs)
             → map argReg xs′ ≡ map argReg xs → (∀ n → elem n rs ≡ True → In n (map (λ x → regName (argReg x)) xs))
             → RetFR tv rs xs σ xs′ τ
      ret-of {rs} {xs} {xs′} {σ} {τ} {h} R (tw , ap , gf) evs hg cov {vs} ev =
        evs ev ,
        subst (λ gs → RetR tv rs (PO.retSt tv (map argReg xs) vs σ) (PF.retSt tv gs vs τ)) (sym hg)
          (ret-fin2 rs xs {h} (rets-rel (map argReg xs) vs R (vfits σ xs vs (λ x i → proj₁ (tw x i)) ev) (wok-of xs tw) gf) ap cov
                    (retR-len cfgO F (RFo tv) σ xs vs ev))

      -- -----------------------------------------------------------------------
      -- A jump out of the function hands on the same state (every holder in
      -- both)

      -- the same state: related with every holder in both
      sync-of-same : ∀ {σ τ} → Same tv σ τ → SRel emptyNM σ τ
      sync-of-same {σ} {τ} (hr , hm , okσ , okτ) = record
        { r-mem   = hm
        ; r-oth   = λ n _ _ → hr n
        ; r-part  = λ {v} {o} {p} iu t _ → cong (mod2 (bits (regW p))) (sym (hr (regName p)))
        ; r-whole = λ {v} {o} {p} iu t _ →
            trans (cong (λ z → slice o (bits (regW p)) (mod2 (WW v) z)) (sym (hr (wn v)))) (sym (view-read (regs σ) iu t okσ))
        ; r-rest  = λ {v} iu i _ _ → cong (λ z → bitAt (mod2 (WW v) z) i) (sym (hr (wn v)))
        ; r-okO   = okσ
        ; r-okF   = okτ }

      sync-same : ∀ {σ τ} → SRel emptyNM σ τ → Same tv σ τ
      sync-same R = (λ n → ret-by R n (λ iu ew t → refl) (λ iu t ep → refl) _ refl _ refl) , r-mem R , r-okO R , r-okF R

      -- An address no block is at: no key of a map of the blocks.
      ln-by : ∀ {A : Set} k j (w : A) m v (c : Bool) → (k == j) ≡ c → In (k HT., v) ((j HT., w) ∷ m)
            → (∀ {v′} → In (k HT., v′) m → lookupM k m ≡ HM.Nothing → ⊥) → (if c then HM.Just w else lookupM k m) ≡ HM.Nothing → ⊥
      ln-by k j w m v True  c i ih ()
      ln-by k .k w m .w False c in-here ih e = T≢F (eqReflexivity k) c
      ln-by k j w m v False c (in-there i) ih e = ih i e

      lookup-none-in : ∀ {A : Set} k (m : List (Integer HT.× A)) {v} → In (k HT., v) m → lookupM k m ≡ HM.Nothing → ⊥
      lookup-none-in k ((j HT., w) ∷ m) {v} i e = ln-by k j w m v (k == j) refl i (lookup-none-in k m) e

      block-none : ∀ {a b} bs → lookupM a (byAddr bs) ≡ HM.Nothing → In b bs → bStart b ≡ a → ⊥
      block-none {a} {b} bs lk ib refl =
        lookup-none-in (bStart b) (byAddr bs)
          (rev-in′ [] (map (λ y → (bStart y HT., y)) bs) (inj₁ (in-map′ (λ y → (bStart y HT., y)) b bs ib))) lk

      nj : ∀ {A : Set} {x : HM.Maybe A} {y : A} → x ≡ HM.Nothing → x ≡ HM.Just y → ⊥
      nj refl ()

      module SepFun (f : Func) (ee : scEntry sc ≡ fEntry f) (oks : ∀ b → In b (fBlocks f) → RetOKs.BlockOK sc F M b) (ri : RetsIn f)
                    (n : ℕ) (cs : CallsSim n tv) (cc : CallsCut n tv) where
        open AtDepth n cs cc using (SW)
        open Separate sc F SW (fBlocks f) using (separate-entry; SMatch; sRet; sEnd; sOut; sCut; Hin; ins; ins-key; look-none)
        module GO = Graph cfgO F (RFo tv) (PO.callsAt n tv)
        module GF = Graph cfgF F (RFf tv) (PF.callsAt n tv)
        open Ends sc F SW using (weaken)

        bs : List Block
        bs = fBlocks f

        ik-none : ∀ {a} → lookupM a (byAddr bs) ≡ HM.Nothing → Σ Block (λ b → In b bs × eqI (bStart b) a ≡ True) → ⊥
        ik-none {a} lk (b , ib , c) = block-none bs lk ib (eqI-sound (bStart b) a c)

        ins-none-by : ∀ {a} → lookupM a (byAddr bs) ≡ HM.Nothing → (m : HM.Maybe Held) → insAt ins a ≡ m → insAt ins a ≡ HM.Nothing
        ins-none-by lk HM.Nothing  e = e
        ins-none-by {a} lk (HM.Just h) e = magic (ik-none lk (ins-key a h e))

        ins-none : ∀ {a} → lookupM a (byAddr bs) ≡ HM.Nothing → insAt ins a ≡ HM.Nothing
        ins-none lk = ins-none-by lk _ refl

        ent-ne-by : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM (scEntry sc) (byAddr bs) ≡ HM.Just b
                  → (c : Bool) → eqI a (scEntry sc) ≡ c → eqI a (scEntry sc) ≡ False
        ent-ne-by {a} lk lb True  c = magic (nj (subst (λ z → lookupM z (byAddr bs) ≡ HM.Nothing) (eqI-sound a (scEntry sc) c) lk) lb)
        ent-ne-by lk lb False c = c

        -- at a jump out of the function, not to its entry: every holder in both
        out-same : ∀ {a σ τ b} → SRel (Hin a) σ τ → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM (scEntry sc) (byAddr bs) ≡ HM.Just b → Same tv σ τ
        out-same {a} {σ} {τ} R lk lb =
          sync-same (subst (λ c → SRel (if c then unionNM (atEntry sc VS) emptyNM else emptyNM) σ τ) (ent-ne-by lk lb (eqI a (scEntry sc)) refl)
                      (subst (λ m → SRel (fromMaybe (start sc VS a emptyNM) m) σ τ) (ins-none lk) R))

        mutual
          runs-out : ∀ {a σ e a′ σ′} → GO.Runs bs a σ e (fOut a′ σ′) → lookupM a′ (byAddr bs) ≡ HM.Nothing
          runs-out (GO.rOut lk) = lk
          runs-out (GO.rBlock lk x g th) = then-out th

          then-out : ∀ {nx σ e a′ σ′} → GO.Then bs nx σ e (fOut a′ σ′) → lookupM a′ (byAddr bs) ≡ HM.Nothing
          then-out (GO.tTo r) = runs-out r

        rets-cov : ∀ {xs} → Σ Block (λ b → In b bs × (bTerm b ≡ TRet xs)) → ∀ m → elem m (fRets f) ≡ True → In m (map (λ x → regName (argReg x)) xs)
        rets-cov {xs} (b , ib , eb) = ri b ib xs eb

        fin-of : ∀ {b σ e fin fin′} → lookupM (scEntry sc) (byAddr bs) ≡ HM.Just b → GO.Runs bs (scEntry sc) σ e fin → SMatch fin fin′
               → FinR tv (fRets f) fin fin′
        fin-of lb r (sRet {h} {xs} {ys} {σ′} {τ′} R rok evs hg) =
          fr-ret (ret-of {fRets f} R rok
                  (λ ev → trans (sym (eval-world cfgF F (RFf tv) (PF.callsAt n tv) τ′ (map argVal ys))) (evs (trans (eval-world cfgO F (RFo tv) (PO.callsAt n tv) σ′ (map argVal xs)) ev)))
                  hg (rets-cov (runs-ret cfgO F (RFo tv) (PO.callsAt n tv) r)))
        fin-of lb r (sEnd _) = fr-end
        fin-of lb r sCut     = fr-cut
        fin-of lb r (sOut R) = fr-out (out-same R (runs-out r) lb)

        sn-by : ∀ {a} (c : Bool) → null (viewsOf sc) ≡ c → lookupM a (byAddr bs) ≡ HM.Nothing
              → lookupM a (byAddr (if c then bs else map (rewriteB sc (viewsOf sc) ins) bs)) ≡ HM.Nothing
        sn-by True  _ lk = lk
        sn-by False _ lk = look-none bs oks lk

        sep-none : ∀ {a} → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr (separate sc bs)) ≡ HM.Nothing
        sep-none lk = sn-by (null (viewsOf sc)) refl lk

        -- the entry no block's: the run jumps out at once, or is cut
        none-sim : ∀ {σ τ e fin} → lookupM (fEntry f) (byAddr bs) ≡ HM.Nothing → Same tv σ τ → GO.Runs bs (fEntry f) σ e fin
                 → Σ Final (λ fin′ → GF.Runs (separate sc bs) (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
        none-sim lk S GO.rCut               = fCut , GF.rCut , fr-cut
        none-sim lk S (GO.rOut _)           = _ , GF.rOut (sep-none lk) , fr-out S
        none-sim lk S (GO.rStop lb _)       = magic (nj lk lb)
        none-sim lk S (GO.rStopIn lb _)     = magic (nj lk lb)
        none-sim lk S (GO.rBlock lb _ _ _)  = magic (nj lk lb)

        two : ∀ {b σ τ e fin} → lookupM (scEntry sc) (byAddr bs) ≡ HM.Just b → (r : GO.Runs bs (scEntry sc) σ e fin)
            → Σ Final (λ f′ → GF.Runs (separate sc bs) (scEntry sc) τ e f′ × SMatch fin f′)
            → Σ Final (λ f′ → GF.Runs (separate sc bs) (fEntry f) τ e f′ × FinR tv (fRets f) fin f′)
        two {τ = τ} {e} lb r (f′ , ro , m) = f′ , subst (λ z → GF.Runs (separate sc bs) z τ e f′) ee ro , fin-of lb r m

        by-lk : ∀ {σ τ e fin} (m : HM.Maybe Block) → lookupM (fEntry f) (byAddr bs) ≡ m → Same tv σ τ → GO.Runs bs (fEntry f) σ e fin
              → Σ Final (λ fin′ → GF.Runs (separate sc bs) (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
        by-lk HM.Nothing  lk S r = none-sim lk S r
        by-lk {σ} {τ} {e} {fin} (HM.Just b) lk S r =
          two (subst (λ z → lookupM z (byAddr bs) ≡ HM.Just b) (sym ee) lk) (subst (λ z → GO.Runs bs z σ e fin) (sym ee) r)
              (separate-entry oks (weaken (sync-of-same S) (λ iu t → inj₁ refl)) (subst (λ z → GO.Runs bs z σ e fin) (sym ee) r))

        fun-sim : ∀ {σ τ e fin} → Same tv σ τ → GO.Runs bs (fEntry f) σ e fin
                → Σ Final (λ fin′ → GF.Runs (separate sc bs) (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
        fun-sim S r = by-lk (lookupM (fEntry f) (byAddr bs)) refl S r

      -- separate's theorem, of one function, as linking asks it
      sep-fun : ∀ f → scEntry sc ≡ fEntry f → (∀ b → In b (fBlocks f) → RetOKs.BlockOK sc F M b) → RetsIn f
              → FunSim tv f (MkFunc (fEntry f) (separate sc (fBlocks f)) (fRets f))
      sep-fun f ee oks ri n cs cc S r = SepFun.fun-sim f ee oks ri n cs cc S r

    -- -----------------------------------------------------------------------
    -- The whole program: each function separated with its configuration

    -- What one function asks: its configuration at its entry, the model's
    -- laws for its views, its blocks' premises, its returns.
    record SepFn (tv : ℕ) (sc : SepCfg) (f : Func) : Set₁ where
      field
        sf-M       : SepModel sc F cfgO cfgF (RFo tv) (RFf tv)
        sf-entry   : scEntry sc ≡ fEntry f
        sf-clob    : ∀ c → scClobbers sc c ≡ lcClobbers cfgF c
        sf-sigsO   : lcSigs cfgO ≡ scSigs sc
        sf-sigsF   : lcSigs cfgF ≡ scSigs sc
        sf-touchNV : ∀ c n → NonView sc n → PO.touchB c n ≡ True → K sc c n ≡ True
        sf-touchPart : ∀ c {u o p} → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → PO.touchB c (regName p) ≡ True
                     → K sc c (wn u) ≡ True ⊎ K sc c (regName p) ≡ True
        sf-touchWhole : ∀ c {u} m → u ∈V viewsOf sc → In m (lcClobbers cfgO c) → wn u ∈N lcOverlaps cfgO m
                      → (m ≡ wn u) ⊎ Σ ℕ (λ o → Σ Reg (λ p → In (+ o HT., p) (vParts u) × regName p ≡ m))
        sf-partBits : ∀ ρ {u o p} v i → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → (i ℕ.< o ⊎ o ℕ.+ bits (regW p) ℕ.≤ i)
                    → bitAt (mod2 (WW u) (RegFile.write (RFo tv) (PO.clobReg (regName p)) v ρ (wn u))) i ≡ bitAt (mod2 (WW u) (ρ (wn u))) i
        sf-rangeOp : ∀ ρ {u o p} → OkO tv ρ → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → ρ (regName p) ≡ + mod2 (bits (regW p)) (ρ (regName p))
        sf-rangeOw : ∀ ρ {u} → OkO tv ρ → u ∈V viewsOf sc → ρ (wn u) ≡ + mod2 (WW u) (ρ (wn u))
        sf-rangeFp : ∀ ρ {u o p} → OkF tv ρ → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → ρ (regName p) ≡ + mod2 (bits (regW p)) (ρ (regName p))
        sf-rangeFw : ∀ ρ {u} → OkF tv ρ → u ∈V viewsOf sc → ρ (wn u) ≡ + mod2 (WW u) (ρ (wn u))
        sf-spNV    : NonView sc (regName (pSp P))
        sf-sp0NV   : NonView sc sp0Name
        sf-oks     : ∀ b → In b (fBlocks f) → RetOKs.BlockOK sc F sf-M b
        sf-rets    : RetsIn f

    sepF : (Func → SepCfg) → Func → Func
    sepF scOf f = MkFunc (fEntry f) (separate (scOf f) (fBlocks f)) (fRets f)

    module Whole (scOf : Func → SepCfg) (prog-eq : progQ ≡ map (sepF scOf) progP)
      (fnOK : ∀ tv f → lookupM (+ tv) PO.byEntry ≡ HM.Just f → SepFn tv (scOf f) f)
      -- a tail call returns at least what its caller returns (checked)
      (tailSub : ∀ {n tv f σ e a σ1} → lookupM (+ tv) PO.byEntry ≡ HM.Just f
               → Graph.Runs cfgO F (RFo tv) (PO.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
               → ∀ m → elem m (fRets f) ≡ True → elem m (PO.bodyRets a) ≡ True) where
      open Mapped (sepF scOf) (λ f → refl) prog-eq

      fun-of : ∀ tv f → SepFn tv (scOf f) f → FunSim tv f (sepF scOf f)
      fun-of tv f S =
        PerFun.sep-fun tv (scOf f) (SepFn.sf-M S) (SepFn.sf-clob S) (SepFn.sf-sigsO S) (SepFn.sf-sigsF S) (SepFn.sf-touchNV S) (SepFn.sf-touchPart S) (SepFn.sf-touchWhole S) (SepFn.sf-partBits S)
          (SepFn.sf-rangeOp S) (SepFn.sf-rangeOw S) (SepFn.sf-rangeFp S) (SepFn.sf-rangeFw S) (SepFn.sf-spNV S) (SepFn.sf-sp0NV S)
          f (SepFn.sf-entry S) (SepFn.sf-oks S) (SepFn.sf-rets S)

      funs : ∀ tv f → lookupM (+ tv) PO.byEntry ≡ HM.Just f → Found tv f
      funs tv f e = found (sepF scOf f) (found-at tv f e) (fun-of tv f (fnOK tv f e)) refl

      tailR : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PO.byEntry ≡ HM.Just f
            → Graph.Runs cfgO F (RFo tv) (PO.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
            → RetR a (PO.bodyRets a) σe τe → RetR tv (fRets f) σe τe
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
      -- be, in the variables' file
      asPass : ∀ (G : Good) (B : Back) → (∀ c n → B c n ≡ True → PF.clobB c n ≡ True) → (∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs → OkF k (regs σ)) → Pass G B PO.callsAt PF.callsAt
      asPass G B hB g = record { p-call = CallR ; p-after = AfterR ; p-keeps = callKeeps
                          ; p-end = λ {k} {c} {σ} {σ′} {τ′} → endR {B} hB {k} {c} {σ} {σ′} {τ′}
                          ; p-refl = λ k σ (args : List Reg) (avs : List ℕ) h → callR-refl k σ args avs (g k σ args avs h) }
